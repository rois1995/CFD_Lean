"""Prespecified causal diagnostic on captured and independently replayed FE stages."""

from fractions import Fraction as Q
import hashlib

import high_order_binary64_oracle as outward
from check_f9_installed import decoded
from check_f9_reconstruction_blend import bound, check_trace, state
from multidimensional_shadow_oracle import Inconclusive

from generate import AMPLITUDES, DT, N, ORIGINS, THRESHOLD, canonical, geometry_masks, predicted_conserved, projected
from machine_stage import MachineStage, coordinates, magnitude
from real_stage import Stage

LADDER = (160,320,640,1024)


def material(left, right):
    return any(abs(a-b)>THRESHOLD*max(1,abs(a),abs(b))
               for a,b in zip(left,right,strict=True))


def applied_activity(face):
    return material(state(face["applied_transfer_words"]),state(face["low"]["transfer_words"]))


def eligible(trial, face, factor, face_mask, cell_mask, coords):
    if (trial["scope"] != "face" or trial["status"] != "violated"
            or trial["reason"] != "entropy-budget-exceeded" or Q(trial["factor"]) <= factor):
        return False
    row = trial["comparison"]["representative"]
    cell = row["cell"]
    return (coords in face_mask and cell in (face["owner"]["cell"],face["neighbor"]["cell"])
            and cell_mask(cell) and row["reason"] == trial["reason"]
            and bound(row["budget_residual"])[0] > 0)


def separated(machine, real, scale):
    return min(machine.lo,real.lo)>max(THRESHOLD*scale,magnitude(machine-real))


class Audit:
    def __init__(self, case, trace, control, amplitude, origin):
        run = trace["run"]
        assert check_trace(case,trace) == 1
        self.machine = MachineStage(run,N,case["scheme"].get("weno_epsilon",1e-6))
        m = self.machine
        if not m.visit["failure"]:
            m.verify_binary64(case["time"]["cfl_max"])
        self.method = run["reconstruction"]
        self.dimension = m.dimension
        assert run["speed"] == "legacy-endpoints" and run["integrator"] == "forward-euler" and m.dt == DT
        assert self.method == case["scheme"]["reconstruction"]
        assert m.stage["kind"] == "forward"
        self.raw_digest = hashlib.sha256(str((m.stage["raw_column_samples"],m.stage["raw_row_samples"])).encode()).hexdigest()
        self.endpoint_digest = hashlib.sha256(str([(face["low"],face["high"]) for face in m.faces.values()]).encode()).hexdigest()
        projection = projected(m.dimension,control,origin)
        for actual,exact in zip(m.means,projection,strict=True):
            assert actual == predicted_conserved(m.dimension,exact)
            assert all(abs(a-b)<=THRESHOLD*max(1,abs(a),abs(b)) for a,b in zip(actual,exact,strict=True))
        self.raw_path = (not m.visit["failure"] and m.visit["selection_reason"] in ("face-limited","all-high") and
                         m.visit["applied"] == "face-blended" and
                         all(m.stage[f"raw_{a}_samples"] == m.stage[f"{a}_samples"] for a in ("column","row")))
        self.high_activity = any(map(applied_activity,m.faces.values()))
        self.control, self.amplitude, self.origin = control, amplitude, origin
        _,self.face_mask,self.cell_mask = geometry_masks(m.dimension,self.method,origin)
        self.real = {}

    def coords(self,cell):
        return coordinates(cell,N,self.dimension)

    def transfer_reduced(self,key):
        face = self.machine.faces[key]
        return (Q(face["factor"])<1 and face["high"]["status"] == "available"
                and material(state(face["applied_transfer_words"]),state(face["high"]["transfer_words"])))

    def evaluate(self,cell,factors,positive,receipt=None):
        m = self.machine
        evidence = None
        for bits in LADDER:
            outward.SCALE = 2**bits
            if bits not in self.real:
                self.real[bits] = Stage(m.means,N,m.dimension,self.method,m.gamma,Q(float(1e-6)),m.dt)
            try:
                machine,ms,binds = m.residual(cell,factors,bits,receipt)
                real,rs = self.real[bits].residual(cell,factors)
            except (ArithmeticError,Inconclusive) as problem:
                evidence = {"status":"inconclusive","reason":str(problem),"precision_bits":bits}
                continue
            scale = max(ms,rs)
            status = "inconclusive"
            if binds:
                if positive is None:
                    status = "observed"
                elif positive and separated(machine,real,scale):
                    status = "proved"
                elif positive and min(machine.hi,real.hi)<=0:
                    status = "rival-sign"
                elif not positive and max(machine.hi,real.hi)<=0:
                    status = "proved"
                elif not positive and max(machine.lo,real.lo)>0:
                    status = "rival-sign"
            evidence = {"status":status,"precision_bits":bits,"machine":list(map(str,(machine.lo,machine.hi))),
                        "real":list(map(str,(real.lo,real.hi))),"native_enclosure_contains_machine":binds,
                        "scale_upper":str(scale),"discrepancy_upper":str(magnitude(machine-real))}
            if status != "inconclusive":
                break
        return evidence

    def incidence(self,key):
        face = self.machine.faces[key]
        return tuple(sorted(face[side]["cell"] for side in ("owner","neighbor")))

    def transfer_comparison(self,key):
        f = self.machine.faces[key]
        return {"face":key,"factor":f["factor"],"low":f["low"]["transfer_words"],
                "high":f["high"]["transfer_words"],"applied":f["applied_transfer_words"],
                "high_available":f["high"]["status"]=="available",
                "reduced_vs_high":self.transfer_reduced(key),
                "active_vs_low":applied_activity(f)}

    def accepted_budget(self,cell):
        m = self.machine
        accepted = m.visit["cells"][cell]
        assert accepted["cell"] == cell and bound(accepted["budget_residual"])[1]<=0
        status = "inconclusive"
        for bits in LADDER:
            outward.SCALE = 2**bits
            box,_,binds = m.residual(cell,m.final,bits,accepted)
            if binds and box.hi<=0:
                status = "proved"
                break
        return {"cell":cell,"status":status,"precision_bits":bits,
                "recomputed":list(map(str,(box.lo,box.hi))),"native":accepted["budget_residual"]}

    def witnesses(self):
        reduced = []
        m = self.machine
        if not (self.raw_path and self.high_activity):
            return reduced
        for trial in m.visit["trials"]:
            if trial["scope"] != "face" or trial["face"]["location"] != "interior":
                continue
            key = m.keys[trial["face"]["index"]]
            cell,axis = key
            face = m.faces[key]
            if not self.transfer_reduced(key) or not eligible(
                    trial,face,m.final[key],self.face_mask,
                    lambda j:self.coords(j) in self.cell_mask,(self.coords(cell),axis)):
                continue
            row = trial["comparison"]["representative"]
            factors = m.fixed_vector(trial)
            evidence = self.evaluate(row["cell"],factors,True,row)
            accepted = [self.accepted_budget(i) for i in self.incidence(key)]
            all_high = dict.fromkeys(m.keys,Q(1))
            rows = {str(i):self.evaluate(i,all_high,None) for i in self.incidence(key)}
            reduced.append({"cell":row["cell"],"receipt":trial,"transfer":self.transfer_comparison(key),
                            "fixed_factor_digest":vector_digest(m,factors),"trial":evidence,
                            "accepted_budgets":accepted,"all_high_at_incident_cells":rows})
        return reduced

    def uniform(self):
        m = self.machine
        return (self.raw_path and set(m.final.values())=={Q(1)}
                and m.run["initial_words"] == m.run["final_words"])

    def staged(self):
        m = self.machine
        return {"selection_reason":m.visit["selection_reason"],
                "fallback":m.visit["selection_reason"] if not self.raw_path else None,
                "fallback_detail":m.visit["failure"],
                "raw_samples":m.visit["raw_samples"],"sample_source":m.visit["applied"],
                "raw_word_digest":self.raw_digest,"endpoint_digest":self.endpoint_digest,
                "applied_vs_low_material":self.high_activity,
                "binary64_kernel_recomputed":m.binary64_checked,
                "reconstruction":m.run["reconstruction"],"limiter":m.run["limiter"],
                "unavailable_high_endpoints":sum(f["high"]["status"]!="available" for f in m.faces.values()),
                "material_reductions":sum(self.transfer_reduced(k) for k in m.keys),
                "all_high_trial":m.visit["trials"][0]["status"] if m.visit["trials"] else None}


def shift(cell):
    return (cell//N)*N+(cell%N+N//2)%N


def vector_digest(machine,factors):
    values = [f"{factors[key].numerator}/{factors[key].denominator}" for key in machine.keys]
    return hashlib.sha256(canonical(values)).hexdigest()


def proved_transition(row):
    return (row["trial"]["status"]=="proved" and row["transfer"]["reduced_vs_high"] and
            len(row["accepted_budgets"])==2 and all(r["status"]=="proved" for r in row["accepted_budgets"]))


def control_gate(rows):
    return len(rows)==2 and all(r["status"]=="proved" for r in rows)


def intervention(source, target, removed, witness):
    key,cell = witness["transfer"]["face"],witness["cell"]
    factors = source.machine.fixed_vector(witness["receipt"])
    assert vector_digest(source.machine,factors)==witness["fixed_factor_digest"]
    assert witness["fixed_factor_digest"]==witness["receipt"]["comparison"]["factors_sha256"]
    moved_key = (shift(key[0]),key[1])
    shifted_factors = {(shift(c),a):v for (c,a),v in factors.items()}
    old_cells = source.incidence(key)
    new_cells = target.incidence(moved_key)
    assert set(new_cells) == {shift(c) for c in old_cells}
    assert shift(cell) in new_cells
    fixed_shifted = target.evaluate(shift(cell),shifted_factors,True)
    removed_old = [removed.evaluate(c,factors,False) | {"cell":c} for c in old_cells]
    removed_new = [removed.evaluate(c,shifted_factors,False) | {"cell":c} for c in new_cells]
    shifted_old = [target.evaluate(c,factors,False) | {"cell":c} for c in old_cells]

    def reductions(audit,cells):
        return sorted({face for c in cells for face,_ in audit.machine.rows[c] if audit.transfer_reduced(face)})

    found = {"removed_old":reductions(removed,old_cells),"removed_shifted":reductions(removed,new_cells),
             "shifted_old":reductions(target,old_cells)}
    success = (proved_transition(witness) and fixed_shifted["status"]=="proved"
               and all(map(control_gate,(removed_old,removed_new,shifted_old))) and not any(found.values()))
    return {"actual":witness,"shifted_fixed_factor_digest":vector_digest(target.machine,shifted_factors),
            "shifted_fixed_vector":fixed_shifted,"removed_old_cells":removed_old,
            "removed_shifted_cells":removed_new,"moved_old_cells":shifted_old,
            "unwanted_material_reduction":found,"qualifies_at_fixed_factors":success}


def discriminate(initial,moved,removed,uniform):
    if not uniform.uniform():
        return {"status":"uniform-control-failed","qualifies":False}
    if not all(audit.raw_path for audit in (initial,moved,removed)):
        paths = {name:audit.machine.visit["selection_reason"] for name,audit in
                 (("initial",initial),("moved",moved),("removed",removed)) if not audit.raw_path}
        return {"status":"first-order-fallback","paths":paths,"qualifies":False}
    assert initial.control == moved.control
    assert initial.amplitude == moved.amplitude in (AMPLITUDES if initial.control=="pulse" else (Q(1),))
    assert (initial.origin,moved.origin) == ORIGINS
    trials = initial.witnesses()
    translated = moved.witnesses()
    old = [intervention(initial,moved,removed,w) for w in trials]
    new = [intervention(moved,initial,removed,w) for w in translated]
    passes = [[w["actual"]["fixed_factor_digest"],t["actual"]["fixed_factor_digest"]] for w in old for t in new
              if shift(w["actual"]["cell"]) == t["actual"]["cell"] and
              w["qualifies_at_fixed_factors"] and t["qualifies_at_fixed_factors"]]
    state = "proved" if passes else "no-local-signed-probe" if not (trials and translated) else "intervention-not-proved"
    return {"status":state,"initial_fixed_vectors":old,"moved_fixed_vectors":new,
            "matched_actual_prefixes":passes,"qualifies":bool(passes)}
