"""Rebind F9 batch refusal and common-time evidence to the installed candidate."""

from fractions import Fraction
import json
from pathlib import Path
import sys

from check_f9_installed import decoded, digest_path


def read(path):
    return json.loads(path.read_bytes())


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
            replay=read(target/"replay-status.json")
            native=read(target/"f9-trace.json")["run"]
            oracle=read(target/"weak-oracle.json")
            assert replay["status"]=="verified" and replay["level"]=="binary64-replay"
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
