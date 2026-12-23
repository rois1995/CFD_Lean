"""Resolve the frozen F9 compact case recipes and check their native batch visits."""

from fractions import Fraction
from hashlib import sha256
from itertools import accumulate
import json

from check_f9_affine_open import batch_evidence, replay_full_receipt
from check_f9_blend_grading import grading, expected_widths
from check_f9_compact import KIND
from check_f9_installed import canonical, decoded, digest_path, invoke
from check_f9_periodic_first_order import name_for
from check_f9_schedule_routes import check_clocks
from check_f9_speed_routes import check_stage
from f9_affine_campaign import build, check_boundary_sites, noncontact_copy_owner, run_case
from f9_affine_geometry import validate_first_order_geometry
from f9_executed_keys import executed_keys
from f9_batch_plan import MUSCL_FAMILIES, PRODUCER_MUSCL_FAMILIES, REFUSAL_FAMILIES
from f9_nominal_campaign import cases, verify_case


def indexed(config, group):
    variant = config[1]
    keys = [key.split("|",1)[1] for key in group["selectors"]]
    return variant, keys


def decode_case(config, keys, install):
    if config[0]=="first-order.stage_case":
        geo,speed,method,schedule,regime = config[1:]
        path = install/"share/cfdlean/f9"/f"{name_for(geo,speed,method,schedule,regime)}.json"
        case = json.loads(path.read_bytes())
        case["evidence"] = {"kind":KIND}
        return case
    case, = cases(keys,install)
    return case[0]


def check_grading(case, run, label):
    n = case["mesh"]["cells"]
    widths = expected_widths(label,n)
    faces = list(accumulate(widths,initial=Fraction(0)))
    mesh = run["mesh"]
    observed = [Fraction(decoded(x)) for x in mesh["line_faces"]]
    centres = [Fraction(decoded(x)) for x,_ in mesh["centres"]]
    volumes = list(map(Fraction,run["reference_volumes"]))
    for expected,actual in ((faces,observed),(widths,volumes),
                            ([(a+b)/2 for a,b in zip(faces,faces[1:])],centres)):
        assert all(abs(a-b)<=Fraction(1,2**44) for a,b in zip(expected,actual,strict=True))
    assert all(r>l for l,r in zip(observed,observed[1:])) and min(volumes)>0


def apply_producer_grading(case, producer):
    variant = grading(producer)
    if producer == "widths-equal":
        n = case["mesh"]["cells"]
        variant["values"] = [1/n]*n
    case["mesh"]["grading"] = variant


def first_order(case, keys, install, target, variant=None, companion=None):
    binary = install/"bin"/f'fv{case["schema_version"]}d'
    path, run_dir = target/"case.json",target/"run"
    path.write_bytes(canonical(case))
    assert invoke(binary,target,path,"--output",run_dir)["status"]=="complete"
    native,full = replay_full_receipt(binary,target,path,run_dir,KIND)
    run = full["run"]
    keys_seen = executed_keys(case,full,decoded)
    if variant:
        provider = validate_first_order_geometry(variant,companion,case,run,decoded)
        prefix = "indexed-copy-owner" if case["boundary_condition"]["kind"]=="copy-owner" else "indexed"
        shape = "rectangle" if provider=="rectangular" else "sheared-quad"
        keys_seen = [".".join((parts[0],f"{prefix}-{provider}",shape,*parts[3:]))
                     for parts in (key.split(".") for key in keys_seen)]
    observed = {key.rsplit(".",1)[0]+"."+KIND for key in keys_seen}
    assert set(keys) <= observed, (keys,observed)
    check_clocks(case,run,check_exterior=False)
    for step in run["steps"]:
        for stage in step["stages"]:
            if stage["kind"]=="forward":
                check_boundary_sites(case,stage)
                check_stage(stage,run["mesh"],Fraction(case["model"]["gamma"]),
                            keys[0].split(".")[8],case["time"]["cfl_max"],
                            decoded(step["dt_word"]),require_noncontact=variant is None)
    if companion is not None:
        (target/"companion.json").write_bytes(canonical(companion))
    return dict(selectors=sorted(observed), case_sha256=digest_path(path),
                trace_sha256=native["trace_sha256"],executable_sha256=digest_path(binary),
                observed_provider=("tensor" if "tensor_geometry" in run["mesh"] else "polygon") if variant else None) | batch_evidence(target,path,KIND), run


def resolve_case(install, family, group):
    config = group["recipe"]
    keys = group["selectors"]
    if family in REFUSAL_FAMILIES:
        from check_f9_installed import ROOT
        from f9_refusal_witness import ROLES, registry, role_binding
        record = registry(ROOT)[group["pair"]]
        declared = record["keys"]
        (original, expected), = cases(declared, install)
        assert set(expected) == set(declared) and group["role"] in ROLES
        assert keys == record.get("credited_keys", declared)
        bindings = {"mean_budget_diagnosis_sha256", "replacement_case_sha256"}
        assert {field: group[field] for field in bindings & group.keys()} == role_binding(record, group["role"])
        assert sha256(canonical(original)).hexdigest() == record["original_sha256"]
        case = original if group["role"] == "negative" else record["positive_case"]
        return case, declared, None, None, None
    if family in PRODUCER_MUSCL_FAMILIES:
        from check_f9_installed import ROOT
        from f9_muscl_activity import ROLES, producer_registry

        binding = producer_registry(ROOT)[group["pair"]]
        role = group["role"]
        assert role in ROLES and tuple(config) == tuple(binding["recipe"])
        assert keys == binding["credited_selectors"]
        assert group["validation_selectors"] == binding["role_validation_selectors"]
        assert binding["profile"] == PRODUCER_MUSCL_FAMILIES[family].lstrip(".")
        case = binding[f"{role}_case"]
        validation = [key.split("|",1)[1] for key in binding["role_validation_selectors"]]
        return case, validation, None, None, binding["producer"]
    if family in MUSCL_FAMILIES:
        from check_f9_installed import ROOT
        from f9_muscl_activity import ROLES, registry

        record = registry(ROOT)[group["pair"]]
        role = group["role"]
        assert role in ROLES and set(keys) <= set(record["declared"])
        original = decode_case(config, keys, install)
        assert sha256(canonical(original)).hexdigest() == record["historical_case_sha256"]
        case = original if role == "original" else record["companion_case"]
        return case, record["declared"], None, None, None
    if family in {"affine","affine-first-order"}:
        variant, normalized = indexed(config,group)
        companion,case = build(*config[1:])
        if config[-1]=="copy-owner":
            noncontact_copy_owner(case)
        return case, normalized, variant, companion, None
    producer = None
    if family=="producer":
        producer = config[-1]
        config = config[:-2]
        keys = [key.split("|",1)[1] for key in keys]
    case = decode_case(config,keys,install)
    if producer:
        apply_producer_grading(case, producer)
    return case, keys, None, None, producer


def execute(install, target, family, group):
    case,normalized,variant,companion,producer = resolve_case(install,family,group)
    keys = group["selectors"]
    config = group["recipe"]
    if family in REFUSAL_FAMILIES:
        from check_f9_installed import ROOT
        from f9_refusal_witness import capture_negative, registry
        row = registry(ROOT)[group["pair"]]
        if group["role"] == "negative":
            receipt = capture_negative(install,target,case,row,normalized)
            return receipt | {"pair":group["pair"], "role":group["role"]}
        receipt = verify_case(install,target,case,set(normalized),refusal_witness=row)
        receipt.update(pair=group["pair"], role=group["role"])
    elif family in MUSCL_FAMILIES:
        capture_refusal = None
        if producer:
            from check_f9_installed import ROOT
            from f9_muscl_activity import producer_refusal, producer_registry

            pair = producer_registry(ROOT)[group["pair"]]
            binary = install/"bin/fv1d"

            def capture_refusal(exit_code, stdout):
                if exit_code not in (2, 3, 4):
                    return
                refusal = producer_refusal(case, pair, group["role"], binary, exit_code, stdout)
                (target/"producer-muscl-refusal.json").write_bytes(canonical(refusal)+b"\n")

        receipt = verify_case(install, target, case, set(normalized), witness_role=group["role"],
                              activity_producer=producer,capture_refusal=capture_refusal)
        receipt.update(pair=group["pair"], role=group["role"])
        if producer:
            receipt["selectors"] = [producer+"|"+key for key in receipt["selectors"]]
    elif family=="affine":
        receipt = run_case(install,target,0,config[1:])
    else:
        if case["scheme"]["reconstruction"]=="first-order":
            receipt,run = first_order(case,normalized,install,target,variant,companion)
        else:
            receipt = verify_case(install,target,case,set(normalized),assigned=True)
            run = json.loads((target/"run/f9-trace.json").read_bytes())["run"]
        if variant:
            receipt["selectors"] = [variant+"|"+key for key in receipt["selectors"]]
        if producer:
            check_grading(case,run,producer)
            receipt["selectors"] = [producer+"|"+key for key in receipt["selectors"]]
    assert set(keys) <= set(receipt["selectors"]), receipt
    return receipt | {"selectors":keys,"realized_selectors":receipt["selectors"]}
