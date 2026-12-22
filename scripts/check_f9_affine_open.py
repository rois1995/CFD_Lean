"""Reproduce the two frozen oblique open-boundary controls from installed fv2d."""

from fractions import Fraction
from itertools import product
import json
from pathlib import Path

from check_f8_installed import fields, patch, word
from check_f9_boundary_routes import case_for
from check_f9_installed import ROOT, canonical, decoded, digest_path, invoke
from f9_affine_geometry import validate_geometry, variant_selectors


def open_case(regime, method, correction, profile, oblique):
    case = case_for(2, regime, correction, method)
    normal = Fraction(1,4) if regime == "subsonic" else Fraction(2)
    if oblique:
        velocity = [float(3*normal/5), float(4*normal/5)]
        mesh = case["mesh"]

        def position(p):
            x, y = map(Fraction,p)
            return [float(3*x/4-y), float(x+3*y/4)]

        for cell in mesh["cells"]:
            cell["vertices"] = [position(p) for p in cell["vertices"]]
            cell["volume"] *= 25/16
        for face in mesh["faces"]+mesh["boundaries"]:
            face["area"] = position(face["area"])
            if "center" in face:
                face["center"] = position(face["center"])
        case["time"]["dt"] *= 5/4
    else:
        velocity = [float(normal), 0.0]
        for face in case["mesh"]["faces"]+case["mesh"]["boundaries"]:
            face["area"] = list(map(lambda x: float(Fraction(x)),face["area"]))
    primitive = fields(1, 1, velocity)
    case["initial_condition"]["fields"] = primitive
    west, east, *_ = case["boundary_condition"]["patches"]
    assert west["name"] == "west" and east["name"] == "east"
    case["boundary_condition"]["patches"][0] = patch("west", "open", primitive)
    case["boundary_condition"]["patches"][1] = patch("east", "open", fields(None, 1, None))
    case["evidence"]["kind"] = profile
    return case


def contact_case(case, regime):
    gamma, p = Fraction(3,2), Fraction(1)
    w = Fraction(1,4) if regime == "subsonic" else Fraction(2)
    u, v = 3*w/4, w
    state_words = []
    for i in range(64):
        rho = 1+Fraction(i//8,64)
        energy = p/(gamma-1) + rho*(u*u+v*v)/2
        exact = [rho,rho*u,rho*v,energy]
        assert list(map(Fraction,map(float,exact))) == exact
        state_words.append([word(float(q)) for q in exact])
    case["initial_condition"] = {"words":state_words}
    coordinate = "((-x+3*y/4)/(25/16))"
    density = "71/64"
    for j in reversed(range(7)):
        density = f"if {coordinate} < ({j+1}/8) then ({64+j}/64) else ({density})"
    west, east, *_ = case["boundary_condition"]["patches"]
    assert west["name"] == "west" and east["name"] == "east"
    case["boundary_condition"]["patches"][0] = patch("west", "open", fields(density,1,[float(u),float(v)]))
    case["description"] = "Exact pressure-one oblique transverse contact with row-matched open inflow."
    return case


def cases_and_names():
    for axes in product(("subsonic","supersonic"),("muscl","weno-js5"),("check","epo","blend"),
                        ("f9-stage-v1","f9-stage-compact-v1")):
        name = "-".join(axes)
        yield axes, name


def stage_cases(target):
    annex = ROOT/"specifications/fixtures/f09"
    original = json.loads((annex/"affine-scope-controls-v5.sha.json").read_bytes())
    complement = json.loads((annex/"affine-open-contact-v6.sha.json").read_bytes())
    for axes, name in cases_and_names():
        for stem, data, hashes in (
            ("mapped-canonical",open_case(*axes,False),original),
            ("mapped-oblique",open_case(*axes,True),original),
            ("oblique-contact",contact_case(open_case(*axes,True),axes[0]),complement),
        ):
            leaf = f"{stem}-{name}.json"
            path = target/leaf
            path.write_bytes(canonical(data))
            assert digest_path(path) == hashes[leaf],leaf


def full_receipt(binary, target, case, run, *, expand=None, batch=None):
    if batch is not None:
        with (run/"f9-trace.json").open("rb") as stream:
            raw = stream.read(64*1024**2+2)
        assert len(raw) <= 64*1024**2+1
        trace = json.loads(raw)
        assert trace["kind"] == "f9-stage-compact-v1"
    else:
        trace = json.loads((run/"f9-trace.json").read_bytes())
    if trace["kind"] != "f9-stage-compact-v1":
        return trace,dict(trace,kind="f9-stage-v1")
    from check_f9_compact import checked_batch_steps, digest, projected_steps
    body = trace["run"]
    assert trace["trace_sha256"] == digest(body)
    if batch is not None:
        folder = target/(case.stem+"-batch")
        path = folder/"f9-expanded-batch.json"
        assert not path.exists()
        verdict = batch(folder)
        steps = checked_batch_steps(verdict,trace,case,binary,path)
        (folder/"f9-expanded-batch-status.json").write_bytes(canonical(verdict))
        full = dict(body,steps=steps)
        return trace, dict(trace,kind="f9-stage-v1",run=full,trace_sha256=digest(full))
    steps = []
    for index in range(len(body["steps"])):
        suffix = "-expanded" if index == 0 else f"-expanded-{index}"
        folder = target/(case.stem+suffix)
        if expand is None:
            verdict = invoke(binary,target,case,"--f9-verify",run,"--f9-expand-step",str(index),"--output",folder)
        else:
            verdict = expand(index,folder)
        assert verdict["status"] == "verified"
        expanded = json.loads((folder/"f9-expanded-step.json").read_bytes())
        assert (expanded["trace_sha256"],expanded["case_sha256"],expanded["executable_sha256"],
                expanded["step_index"],expanded["step_sha256"]) == (
                    trace["trace_sha256"],body["case_sha256"],body["executable_sha256"],
                    index,digest(expanded["step"]))
        steps.append(expanded["step"])
    full = dict(body,steps=steps)
    assert projected_steps(full) == body["steps"]
    return trace, dict(trace, kind="f9-stage-v1",run=full,trace_sha256=digest(full))


def replay_full_receipt(binary, target, case, run, profile, *, ordinary_status=None):
    if profile == "f9-stage-compact-v1":
        return full_receipt(binary,target,case,run,batch=lambda directory: invoke(
            binary,target,case,"--f9-verify",run,"--f9-expand-all-steps","--output",directory))
    trace_path = run/"f9-trace.json"
    if ordinary_status is not None:
        before = (digest_path(case), digest_path(trace_path))
    verdict = invoke(binary, target, case, "--f9-verify", run)
    assert verdict["status"] == "verified"
    native, full = full_receipt(binary, target, case, run)
    if ordinary_status is not None:
        assert before == (digest_path(case), digest_path(trace_path))
        ordinary_status.write_bytes(canonical(ordinary_replay_record(verdict, native, before[1])))
    return native, full


def ordinary_replay_record(verdict, native, trace_file_sha256):
    return {"verdict": verdict, "trace_file_sha256": trace_file_sha256,
            "trace_sha256": native["trace_sha256"],
            "case_sha256": native["run"]["case_sha256"],
            "executable_sha256": native["run"]["executable_sha256"]}


def batch_evidence(target,case,profile):
    if profile != "f9-stage-compact-v1":
        return {}
    folder = target/(case.stem+"-batch")
    status = json.loads((folder/"f9-expanded-batch-status.json").read_bytes())
    return {"batch_sha256":status["batch_sha256"],
            "batch_file_sha256":digest_path(folder/"f9-expanded-batch.json"),
            "batch_status_sha256":digest_path(folder/"f9-expanded-batch-status.json")}


def check_install(install, target):
    binary = install/"bin/fv2d"
    inputs = install/"share/cfdlean/f9"
    target.mkdir(parents=True,exist_ok=True)
    records = []
    for axes,name in cases_and_names():
        regime,method,correction,profile = axes
        original = inputs/f"mapped-oblique-{name}.json"
        run = target/original.stem
        status = 0 if correction=="check" else 2
        prior = invoke(binary,target,original,"--output",run,status=status)
        if status==0:
            assert prior["status"]=="complete"
            assert invoke(binary,target,original,"--f9-verify",run)["status"]=="verified"
        else:
            assert (prior["step"],prior["fe_label"],prior["incidence"])==(0,0,0)
            reason = "entropy-budget-exceeded" if correction=="epo" else "blend-low-order-entropy-budget-exceeded"
            assert prior["reason"]==reason
        case = inputs/f"oblique-contact-{name}.json"
        companion = inputs/f"mapped-canonical-{name}.json"
        run = target/case.stem
        assert invoke(binary,target,case,"--output",run)["status"]=="complete"
        assert invoke(binary,target,case,"--f9-verify",run)["status"]=="verified"
        native,full = full_receipt(binary,target,case,run)
        selected = variant_selectors("rectangular.uniform.oblique.ordered",
                                     json.loads(companion.read_bytes()),json.loads(case.read_bytes()),full,decoded)
        observed = sorted(key.rsplit(".",1)[0]+"."+profile for key in selected)
        required = {regime+"-inflow",regime+"-outflow","symmetry"}
        assert required <= {key.split("|",1)[1].split(".")[3] for key in observed}
        actual = native["run"]
        assert actual["case_sha256"]==digest_path(case) and actual["executable_sha256"]==digest_path(binary)
        records.append({"case":case.name,"companion":companion.name,"profile":profile,
                        "case_sha256":digest_path(case),"companion_sha256":digest_path(companion),
                        "executable_sha256":actual["executable_sha256"],"trace_sha256":native["trace_sha256"],
                        "selectors":observed})
    (target/"receipt.json").write_bytes(canonical(records))
