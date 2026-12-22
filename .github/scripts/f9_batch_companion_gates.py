"""Rebind F9 batch refusal and common-time evidence to the installed candidate."""

from fractions import Fraction
import json
from pathlib import Path
import sys

from check_f9_compact import checked_batch_steps
from check_f9_installed import decoded, digest_path


def read(path):
    return json.loads(path.read_bytes())


def replay_steps(install,case,trace_file,batch,replay_file):
    replay=read(replay_file)
    assert replay["status"]=="verified" and replay["level"]=="binary64-replay"
    assert Path(replay["batch"]).name==batch.name
    trace=read(trace_file)
    visits=checked_batch_steps(replay | {"batch":str(batch)},trace,case,install/"bin/fv2d",batch)
    return trace["run"],visits


def check(root, core, science, install):
    fixtures=root/"specifications/fixtures/f09/compact-batch"
    sys.path.insert(0,str(fixtures))
    try:
        from census import census
    finally:
        sys.path.pop(0)
    expected={(family,key) for family,key in census(root) if family in {"control","temporal"}}
    covered=set()
    report=read(core/"batch-controls/batch-controls.json")
    lean=root/"scripts/F9SpatialLimitSmoke.lean"
    limits=read(core/"batch-limit-controls.json")
    assert limits=={"source_sha256":digest_path(lean),"checked":["cap-step","cap-total","cap-envelope"]}
    for dimension,receipt in sorted(report.items()):
        binary="fv"+dimension
        assert receipt["executable_sha256"]==digest_path(install/"bin"/binary)
        for key in receipt["controls"].keys() | set(limits["checked"]):
            covered.add(("control",f"{dimension}.{key}.{binary}"))
    assert {item for item in covered if item[0]=="control"}=={item for item in expected if item[0]=="control"}

    parity=read(core/"batch-controls/provider-parity/batch-provider-parity.json")
    providers={"line":1,"plane":2,"bounded":1,"physical":2,"polygon":2,"copy-owner":2,"affine":2}
    assert parity.keys()=={f"{provider}/{steps}" for provider in providers for steps in (1,2)}
    for key,record in parity.items():
        provider,steps=key.split("/")
        assert record["steps"]==int(steps)
        assert record["executable_sha256"]==digest_path(install/"bin"/f"fv{providers[provider]}d")

    conditional=set()
    for method in ("muscl","weno-js5"):
        folder=science/f"f9-science-time-{method}-blend-reconstruction"
        assert (folder/"revision.txt").read_bytes()==(install/"revision.txt").read_bytes()
        result=read(folder/"run/time-result.json")
        assert result["scale"]["executable_sha256"]==digest_path(install/"bin/fv2d")
        pairs=result["pairs"]
        assert len(pairs) in (1,2) and pairs[-1]["passed"] and all(not row["passed"] for row in pairs[:-1])
        for steps in (32,64,128):
            key=("temporal",f"physical-time-far-field.{method}.ssprk3.{steps}.f9-stage-compact-v1")
            if steps==128 and len(pairs)==1:
                conditional.add(key)
                continue
            case=folder/"run"/f"dt-{8*steps}.json"
            target=case.with_suffix("")
            batch=target.with_name(target.name+"-batch")/"f9-expanded-batch.json"
            native,visits=replay_steps(install,case,target/"f9-trace.json",batch,target/"replay-status.json")
            oracle=read(target/"weak-oracle.json")
            assert len(visits)==steps
            assert native["case_sha256"]==digest_path(case)
            assert native["executable_sha256"]==result["scale"]["executable_sha256"]
            assert native["mesh_sha256"]==result["scale"]["mesh_sha256"]
            assert len(native["steps"])==steps and oracle["checked_fe_visits"]==3*steps
            assert Fraction(decoded(native["t_final_word"]))==Fraction(1,8)
            covered.add(key)
    assert covered | conditional==expected and not covered & conditional
    return {"verified":sorted(covered),"conditional":sorted(conditional)}


if __name__=="__main__":
    print(json.dumps(check(*map(Path,sys.argv[1:])),sort_keys=True))
