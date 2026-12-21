"""Pure prospective checks and read-only reanalysis of an archived control."""

from copy import deepcopy
from fractions import Fraction as Q
import hashlib
from itertools import product
import json
from pathlib import Path
import sys
from types import SimpleNamespace

import high_order_binary64_oracle as outward
from check_f9_reconstruction_blend import check_trial_prefix
from high_order_binary64_oracle import Box, word_float
from criterion import applied_activity, discriminate, eligible, material, separated, shift, vector_digest
from generate import METHODS,N,ORIGINS,THRESHOLD,canonical,cell_shift,geometry_masks,ratios_file
from machine_stage import MachineStage
from real_stage import self_test as real_checks
from campaign import acceptance
from shadow import self_test as interval_checks


def must_refuse(check):
    try:
        check()
    except AssertionError:
        return
    raise AssertionError("alteration was accepted")


def check_geometry():
    rows = json.loads(Path(__file__).with_name("influence-manifest.json").read_bytes())
    assert canonical(rows)==canonical(ratios_file())
    counts = ((8,9),(10,11),(576,320),(960,512))
    for (d,method),pair in zip(product((1,2),METHODS),counts,strict=True):
        base, shifted = [geometry_masks(d,method,o) for o in ORIGINS]
        translate = lambda c:cell_shift(c,(N//2,)+(0,)*(d-1))
        assert tuple(map(len,base[1:])) == tuple(map(len,shifted[1:])) == pair
        assert {(translate(c),a) for c,a in base[1]} == set(shifted[1])
        assert {translate(c) for c in base[2]} == set(shifted[2])
        assert not (set(base[1]) & set(shifted[1])) and not (set(base[2]) & set(shifted[2]))
        assert all(base[0][c] == shifted[0][translate(c)] for c in base[0])
        for a,b in ((base,shifted),(shifted,base)):
            assert all(b[0][point]==0 for subset in a[2].values() for point in subset)
    assert shift(0) == N//2 and shift(N-1) == N//2-1 and shift(N+1) == N+N//2+1


def check_conditions():
    positive = {"upper":"1/4","lower":"1/8","precision_bits":160,"witness":"outward-interval",
                "identity_id":None}
    rep = {"cell":19,"reason":"entropy-budget-exceeded","budget_residual":positive}
    trial = {"scope":"face","status":"violated","reason":"entropy-budget-exceeded","factor":"1",
             "comparison":{"representative":rep}}
    face = {"owner":{"cell":19},"neighbor":{"cell":20}}
    assert eligible(trial,face,Q(1,2),{((19,),0)},lambda cell:cell==19,((19,),0))
    assert not eligible(trial,face,Q(1,2),{((19,),1)},lambda cell:cell==19,((19,),0))
    assert not eligible(trial,face,Q(1,2),{((19,),0)},lambda cell:cell==20,((19,),0))
    assert not eligible(trial,face,Q(1),{((19,),0)},lambda cell:cell==19,((19,),0))
    wrong = deepcopy(trial)
    wrong["comparison"]["representative"]["budget_residual"]["lower"] = "0"
    assert not eligible(wrong,face,Q(1,2),{((19,),0)},lambda cell:cell==19,((19,),0))
    assert material((Q(1),),(1-2*THRESHOLD,)) and not material((Q(1),),(1-THRESHOLD,))
    low,high = [word_float(1)], [word_float(2)]
    unused = {"applied_transfer_words":low,"low":{"transfer_words":low},"high":{"transfer_words":high}}
    assert not applied_activity(unused)
    assert applied_activity(unused | {"applied_transfer_words":high})
    point = Box.point
    assert separated(point(Q(1,4)),point(Q(1,4)),1)
    assert not separated(point(THRESHOLD),point(THRESHOLD),1)
    assert not separated(point(Q(1,4)),point(Q(1,32)),1)
    assert not separated(point(Q(1,4)),point(0),1)


def check_paired_gate():
    shift_keys = [(i,0) for i in (0,1,N//2,N//2+1)]
    factors = dict.fromkeys(shift_keys,Q(1))
    by_key = dict(zip(shift_keys,((0,1),(1,2),(N//2,N//2+1),(N//2+1,N//2+2)),strict=True))
    seed = SimpleNamespace(keys=shift_keys,fixed_vector=lambda _:factors,
                           rows={c:[] for pair in by_key.values() for c in pair})
    digest = vector_digest(seed,factors)

    def fake(origin,cell):
        row = {"cell":cell,"receipt":{"comparison":{"factors_sha256":digest}},"fixed_factor_digest":digest,
               "transfer":{"face":(cell,0),"reduced_vs_high":True},"trial":{"status":"proved"},
               "accepted_budgets":[{"status":"proved"}]*2}
        return SimpleNamespace(origin=origin,amplitude=Q(1),control="pulse",raw_path=True,machine=SimpleNamespace(keys=seed.keys,fixed_vector=seed.fixed_vector,rows=seed.rows,
                                                       visit={"selection_reason":"face-limited"}),
                               witnesses=lambda:[row],incidence=by_key.__getitem__,
                               evaluate=lambda c,factors,pos:{"status":"proved"},
                               transfer_reduced=lambda _:False),row

    initial,witness = fake(ORIGINS[0],0)
    moved,moved_witness = fake(ORIGINS[1],N//2)
    removed,_ = fake(ORIGINS[0],0)
    uniform = SimpleNamespace(uniform=lambda:True)
    check = lambda:discriminate(initial,moved,removed,uniform)
    assert check()["qualifies"]
    removed.evaluate = lambda c,factors,pos:{"status":"rival-sign" if c==1 else "proved"}
    assert not check()["qualifies"]
    removed.evaluate = lambda c,factors,pos:{"status":"proved"}
    initial.raw_path = False
    assert not check()["qualifies"]
    initial.raw_path = True
    witness["transfer"]["reduced_vs_high"] = False
    assert not check()["qualifies"]
    witness["transfer"]["reduced_vs_high"] = True
    moved_witness["cell"] = N//2+1
    assert not check()["qualifies"]
    moved_witness["cell"] = N//2
    witness["receipt"]["comparison"]["factors_sha256"] = "0"*64
    must_refuse(check)


def check_admission_summary():
    good={"audit_status":"checked","uniform_scientific_check":True,
          "negative_replay":{"exit":2,"reason":"f9-stage-ledger-mismatch"}}
    outcomes={name+"-uniform":deepcopy(good) for name in ("line-muscl","line-weno","plane-muscl","plane-weno")}
    gate={"one":{"qualifies":True}}
    assert acceptance(outcomes,gate)["qualified"]
    for field in ("uniform_scientific_check","negative_replay"):
        damaged=deepcopy(outcomes)
        del damaged["line-muscl-uniform"][field]
        assert not acceptance(damaged,gate)["qualified"]


def archive(path):
    trace=json.loads(path.read_bytes())
    stage = MachineStage(trace["run"],8)
    stage.verify_binary64(1)
    trial=stage.visit["trials"][0]
    row=trial["comparison"]["representative"]
    outward.SCALE=2**320
    terms,_,binds=stage.residual(row["cell"],stage.fixed_vector(trial),320,row)
    assert binds and (terms.hi<=0 if trial["status"]=="passed" else terms.lo>0)
    wrong=deepcopy(row)
    wrong["budget_residual"]["lower"]="-1"
    wrong["budget_residual"]["upper"]="-1"
    assert not stage.residual(row["cell"],stage.fixed_vector(trial),320,wrong)[-1]
    stale=deepcopy(stage.visit)
    stale["trials"][0]["comparison"]["factors_sha256"]="0"*64
    must_refuse(lambda:check_trial_prefix(stale))
    for index,probe in enumerate(stage.visit["trials"]):
        if probe["scope"] != "face":
            continue
        alternate = stage.fixed_vector(probe)
        key = stage.keys[-1]
        alternate[key] = Q(1)-alternate[key]
        changed = deepcopy(trace)
        target = changed["run"]["steps"][0]["stages"][0]["reconstruction_blend"]
        target["trials"][index]["comparison"]["factors_sha256"] = vector_digest(stage,alternate)
        changed["trace_sha256"] = hashlib.sha256(canonical(changed["run"])).hexdigest()
        must_refuse(lambda:check_trial_prefix(target))
        break
    for kind in ("cell","face","geometry","volume","site","weights","updated"):
        changed=deepcopy(trace["run"])
        visit=changed["steps"][0]["stages"][0]
        if kind=="cell":
            visit["cell_rate_words"][0]="0"
        elif kind=="face":
            visit["interior"][0]["rate_word"]="0"
            visit["reconstruction_blend"]["interior"][0]["accepted_rate_word"]="0"
        elif kind=="geometry":
            changed["mesh"]["centres"][0][0]="0"
            changed["mesh_sha256"]=hashlib.sha256(canonical(changed["mesh"])).hexdigest()
        elif kind=="volume":
            changed["reference_volumes"][0]="1/2"
        elif kind=="site":
            visit["reconstruction_blend"]["interior"][0]["high"]["node_records"][0]["site_word_pairs"][0]="0"
        elif kind=="weights":
            weights = visit["reconstruction_blend"]["sample_weights"]
            weights[0],weights[1] = "1/7",str(Q(weights[0])+Q(weights[1])-Q(1,7))
        else:
            visit["output_words"][0][0]="0"
            changed["final_words"][0][0]="0"
        must_refuse(lambda:MachineStage(changed,8).verify_binary64(1))
    print(path.parent.name,hashlib.sha256(path.read_bytes()).hexdigest())


if __name__ == "__main__":
    check_geometry()
    check_conditions()
    check_paired_gate()
    check_admission_summary()
    interval_checks()
    real_checks()
    for path in sys.argv[1:]:
        archive(Path(path))
    print("Causal masks, translated interventions, signed thresholds and negative mutations checked.")
