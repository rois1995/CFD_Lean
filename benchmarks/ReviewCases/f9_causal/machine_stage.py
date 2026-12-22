"""Recompute the signed local F9 budget of a recorded fixed-factor trial."""

from fractions import Fraction as Q
from hashlib import sha256
from functools import cache

from check_f9_installed import canonical, decoded
from check_f9_reconstruction_blend import bound, check_trial_prefix, gas_pressure, groups_at, state
from high_order_binary64_oracle import Box
from shadow import allowance, entropy, pairing
from binary64_periodic import Binary64, NODES, WEIGHTS, rusanov


def magnitude(box):
    return max(abs(box.lo), abs(box.hi))


def coordinates(cell, n, dimension):
    return (cell,) if dimension == 1 else (cell % n, cell // n)


def blend(factor, low, high):
    if factor == 0:
        return low
    if factor == 1:
        return high
    return tuple(l + float(factor)*(h-l) for l,h in zip(low,high,strict=True))


class MachineStage:
    def __init__(self, run, n, epsilon=1e-6):
        self.run = run
        self.n = n
        self.dimension = run["dimension"]
        step, = run["steps"]
        self.stage, = step["stages"]
        self.visit = self.stage["reconstruction_blend"]
        assert self.visit["dt_word"] == step["dt_word"]
        self.gamma = Q(decoded(self.visit["gamma_word"]))
        self.dt = Q(decoded(step["dt_word"]))
        self.means = list(map(state,self.stage["input_words"]))
        assert self.stage["input_words"] == run["initial_words"]
        assert self.stage["output_words"] == run["final_words"]
        assert run["mesh_sha256"] == sha256(canonical(run["mesh"])).hexdigest()
        assert self.stage["time_word"] == step["time_word"] and decoded(step["time_word"]) == 0
        assert run["t_final_word"] == step["next_time_word"] == step["dt_word"]
        self.volumes = [Q(decoded(w)) for w in run["mesh"]["volumes"]]
        weno = run["reconstruction"]=="weno-js5"
        normal = (Q(1,6),Q(2,3),Q(1,6)) if weno else (Q(1,2),)*2
        transverse = (Q(5,18),Q(4,9),Q(5,18)) if weno and self.dimension==2 else (Q(1),)
        self.weights = [b*a/self.dimension for b in transverse for a in normal]*self.dimension
        assert list(map(Q,self.visit["sample_weights"])) == self.weights and sum(self.weights)==1
        assert (len(self.means) == n**self.dimension and set(self.volumes)=={Q(n)**(-self.dimension)}
                and not self.visit["boundary"] and run["boundary_mode"] == "periodic")
        assert list(map(Q,run["reference_volumes"]))==self.volumes
        mesh = run["mesh"]
        assert mesh["dimension"]==self.dimension and not mesh["outside"]
        line = [Q(i,n) for i in range(n+1)] if self.dimension==1 else []
        assert list(map(decoded,mesh["line_faces"]))==line and list(map(Q,run["reference_line_faces"]))==line
        if self.dimension==1:
            assert mesh["vertices"] is None
        else:
            assert len(mesh["vertices"])==len(self.means)
        assert len(mesh["centres"])==len(self.means)
        for cell,centre in enumerate(mesh["centres"]):
            chart = coordinates(cell,n,self.dimension)
            x = Q(chart[0],n)
            y = Q(chart[1],n) if self.dimension==2 else Q(0)
            h = Q(1,n)
            assert tuple(map(decoded,centre)) == (x+h/2,y+h/2 if self.dimension==2 else 0)
            if self.dimension==2:
                polygon = [(x,y),(x+h,y),(x+h,y+h),(x,y+h)]
                assert [tuple(map(decoded,corner)) for corner in mesh["vertices"][cell]]==polygon
        assert len(mesh["inside"])==len(self.means)*self.dimension
        check_trial_prefix(self.visit)
        self.faces = {}
        self.keys = []
        self.rows = [[] for _ in self.means]
        self.final = {}
        for i, face in enumerate(self.visit["interior"]):
            o, v = face["owner"], face["neighbor"]
            key = o["cell"], ("columns","rows").index(o["axis"])
            assert key not in self.faces and face["face"] == i and o["upper"] and not v["upper"]
            cell,axis = key
            assert divmod(i,len(self.means)) == (axis,cell)
            shift = 1 if axis==0 else n
            successor = cell+shift if coordinates(cell,n,self.dimension)[axis]+1 < n else cell-(n-1)*shift
            assert v == {"cell":successor,"axis":o["axis"],"upper":False}
            indexed = run["mesh"]["inside"][i]
            assert indexed == {"owner":cell,"neighbour":successor,"area_words":face["area_words"]}
            area = tuple(map(Q,map(decoded,face["area_words"])))
            assert area == tuple(Q(k==axis)*Q(n)**(1-self.dimension) for k in (0,1))
            self.faces[key] = face
            self.rows[cell].append((key,1))
            self.rows[successor].append((key,-1))
            self.keys.append(key)
            self.final[key] = Q(face["factor"])
        assert len(self.keys) == self.dimension*len(self.means)
        self.endpoint = cache(self._endpoint)
        self.binary = Binary64([tuple(map(float,u)) for u in self.means],n,self.dimension,
                               run["reconstruction"],epsilon)
        self.binary_flux = {}
        self.binary64_checked = False

    def verify_binary64(self,cfl_max):
        for cell,mean in enumerate(self.means):
            for axis,column in enumerate(("column","row")[:self.dimension]):
                raw = self.stage[f"raw_{column}_samples"][cell]
                for actual,samples in zip(raw,self.binary.samples(cell,axis),strict=True):
                    for key,u in zip(("left_words","middle_words","right_words"),samples,strict=True):
                        observed = None if actual[key] is None else tuple(map(decoded,actual[key]))
                        assert observed == u,("independent-raw-reconstruction",cell,axis,key)
        cell_rates = [0.0]*len(self.means)
        scatter = [[0.0]*4 for _ in self.means]
        for key,face in self.faces.items():
            weights = WEIGHTS if self.dimension==2 and self.run["reconstruction"]=="weno-js5" else (1.,)
            assert weights == tuple(map(decoded,face["face_weight_words"]))
            area = tuple(map(decoded,face["area_words"]))
            h = 1/self.n
            axis = key[1]
            coords = coordinates(key[0],self.n,self.dimension)
            if self.dimension==1:
                sites = [((coords[0]+1)*h,0.)]
            else:
                x,y = coords
                nodes = NODES if len(weights)==3 else (0.,)
                sites = [((x+1)*h,(y+.5)*h+node*h) if axis==0 else ((x+.5)*h+node*h,(y+1)*h)
                         for node in nodes]
            endpoint_rates = []
            for name in ("low","high"):
                endpoint = face[name]
                if endpoint["status"] != "available":
                    assert name=="high" and self.final[key]==0 and endpoint["node_records"] is None
                    continue
                total = [0.0]*4
                rates = []
                for i,(weight,node) in enumerate(zip(weights,endpoint["node_records"],strict=True)):
                    ref = node["trace_ref"]
                    assert ref["node"]==i and ref["owner"]==face["owner"] and ref["neighbor"]==face["neighbor"]
                    assert tuple(map(decoded,node["site_word_pairs"]))==sites[i],("quadrature-site",key,name,i)
                    states = tuple(self.binary_trace(face[side],i,name) for side in ("owner","neighbor"))
                    actual = tuple(tuple(map(float,self.trace_state(face[side],i,name)))
                                   for side in ("owner","neighbor"))
                    assert states == actual
                    transfer,rate = rusanov(float(self.gamma),area,*states)
                    assert decoded(node["rate_word"]) == decoded(node["speed_ref"]["rate_word"]) == rate,(
                        "independent-node-rate",key,name,i)
                    rates.append(rate)
                    total = [u+weight*f for u,f in zip(total,transfer,strict=True)]
                assert tuple(map(decoded,endpoint["transfer_words"]))==tuple(total),("independent-integrated-endpoint",key,name)
                assert decoded(endpoint["rate_word"])==max(rates),("independent-integrated-rate",key,name)
                self.binary_flux[key,name] = (tuple(total),tuple(rates))
                endpoint_rates.append(max(rates))
            accepted_rate = max(endpoint_rates)
            stage_face = self.stage["interior"][face["face"]]
            assert decoded(face["accepted_rate_word"])==decoded(stage_face["rate_word"])==accepted_rate,(
                "independent-active-face-rate",key)
            cell_rates[face["owner"]["cell"]] += accepted_rate
            cell_rates[face["neighbor"]["cell"]] += accepted_rate
            low,_ = self.binary_flux[key,"low"]
            high,_ = self.binary_flux.get((key,"high"),(low,()))
            applied = blend(self.final[key],low,high)
            assert tuple(map(decoded,face["applied_transfer_words"]))==applied
            assert tuple(map(decoded,stage_face["transfer_words"]))==applied
            for side,sign in (("owner",1),("neighbor",-1)):
                cell = face[side]["cell"]
                scatter[cell] = [u+f if sign>0 else u-f for u,f in zip(scatter[cell],applied,strict=True)]
        expected = [rate/(2*float(v)) for rate,v in zip(cell_rates,self.volumes,strict=True)]
        assert list(map(decoded,self.stage["cell_rate_words"]))==expected,"independent-cell-rates"
        assert float(self.dt)*max(expected)<=cfl_max
        for i,flux in enumerate(scatter):
            state = tuple(float(u)-(float(self.dt)/float(self.volumes[i]))*f
                          for u,f in zip(self.means[i],flux,strict=True))
            assert state==tuple(map(decoded,self.stage["output_words"][i])),("independent-final-update",i)
        self.binary64_checked = True

    def binary_trace(self, side, node, endpoint):
        cell = side["cell"]
        if endpoint == "low":
            return self.binary.values[cell]
        axis = ("columns","rows").index(side["axis"])
        return self.binary.samples(cell,axis)[node][2 if side["upper"] else 0]

    def fixed_vector(self, trial):
        if trial["scope"] == "all-high":
            return dict.fromkeys(self.keys,Q(1))
        assert trial["face"]["location"] == "interior"
        index = trial["face"]["index"]
        return {key:self.final[key] if i<index else Q(trial["factor"]) if i==index else Q(0)
                for i,key in enumerate(self.keys)}

    def trace_state(self, side, node, endpoint):
        cell = side["cell"]
        if endpoint == "low":
            return self.means[cell]
        samples = self.stage["raw_column_samples" if side["axis"] == "columns" else "raw_row_samples"]
        return state(samples[cell][node]["right_words" if side["upper"] else "left_words"])

    def _endpoint(self, key, endpoint, precision):
        assert self.binary64_checked
        face = self.faces[key]
        branch = face[endpoint]
        assert branch["status"] == "available"
        weights = list(map(Q,map(decoded,face["face_weight_words"])))
        area = tuple(map(Q,map(decoded,face["area_words"])))
        charge = Box.point(0)
        transfer,rates = self.binary_flux[key,endpoint]
        for i,(w,record) in enumerate(zip(weights,branch["node_records"],strict=True)):
            ref = record["trace_ref"]
            assert (ref["owner"] == face["owner"] and ref["neighbor"] == face["neighbor"]
                    and ref["node"] == i and record["regime"] == "interior"
                    and record["speed_ref"]["source"] == "legacy"
                    and record["rate_word"] == record["speed_ref"]["rate_word"])
            l,r = (tuple(map(Q,self.binary_trace(ref[side],i,endpoint))) for side in ("owner","neighbor"))
            ul,ur = (pairing(area,u[1:3])/u[0] for u in (l,r))
            rate = Q(rates[i])
            # Collect rational coefficients before enclosing the two logarithms.
            el,er = (entropy(self.gamma,tuple(map(Box.point,u))) for u in (l,r))
            charge += w*((ul+rate)*el+(ur-rate)*er)/2
        return transfer,charge

    def residual(self, cell, factors, precision, receipt=None):
        old = self.means[cell]
        mean = tuple(map(Box.point,old))
        raw = list(map(state,groups_at(self.stage,cell)))
        assert len(raw) == len(self.weights)
        budget = allowance(self.gamma,mean,self.weights,[tuple(map(Box.point,q)) for q in raw])
        transfer = [0.0]*4
        signed = Box.point(0)
        absolute_charge = Q(0)
        exact_multiplier = Q(0)
        constant = all(sample == old for sample in raw)
        for key,sign in self.rows[cell]:
            factor = factors[key]
            low,a = self.endpoint(key,"low",precision)
            high,b = self.endpoint(key,"high",precision)
            flux = blend(factor,low,high)
            transfer = [u+v if sign>0 else u-v for u,v in zip(transfer,flux,strict=True)]
            q = (1-factor)*a+factor*b
            signed += q if sign>0 else -q
            absolute_charge += magnitude(q)
            if constant:
                face = self.faces[key]
                for endpoint, share in (("low",1-factor),("high",factor)):
                    if share == 0:
                        continue
                    area = tuple(map(Q,map(decoded,face["area_words"])))
                    weights = list(map(Q,map(decoded,face["face_weight_words"])))
                    for w,node in zip(weights,face[endpoint]["node_records"],strict=True):
                        ref = node["trace_ref"]
                        if any(self.trace_state(ref[s],ref["node"],endpoint) != old for s in ("owner","neighbor")):
                            constant = False
                        exact_multiplier += sign*share*w*pairing(area,old[1:3])/old[0]
        next_state = tuple(Q(float(u)-(float(self.dt)/float(self.volumes[cell]))*f)
                           for u,f in zip(old,transfer,strict=True))
        before,after = entropy(self.gamma,mean),entropy(self.gamma,tuple(map(Box.point,next_state)))
        scaled = self.dt/self.volumes[cell]
        scale = max(Q(1),magnitude(budget),magnitude(before),magnitude(after),scaled*absolute_charge)
        residual = Box.point(0) if constant and next_state == old and exact_multiplier == 0 else (
            after-before+scaled*signed-budget)
        if receipt is not None:
            assert receipt["cell"] == cell and Q(receipt["density"]) == next_state[0]
            assert Q(receipt["pressure"]) == gas_pressure(self.gamma,next_state)
            lo,hi = bound(receipt["budget_residual"])
            return residual,scale,lo <= residual.lo <= residual.hi <= hi
        return residual,scale,True
