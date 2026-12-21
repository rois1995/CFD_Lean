"""Verify the frozen grading spellings through the installed line sampler and replay."""

from fractions import Fraction
from itertools import product
import json

from check_f8_installed import fields
from check_f9_affine_open import full_receipt
from check_f9_installed import ROOT, canonical, digest_path, invoke
from check_f9_reconstruction_blend import CORRECTION, stage_check
from f9_executed_keys import executed_keys
from f9_smooth_contact import make_case
from check_f9_installed import decoded


SPELLINGS = {
    "periodic-line": ("uniform",),
    "periodic-line-equal-widths": ("widths-equal","geometric-one","map-identity"),
    "periodic-line-graded": ("widths-graded","geometric-graded","map-graded"),
    "bounded-1d": ("uniform","widths-equal","geometric-one","map-identity"),
    "bounded-1d-graded": ("widths-graded","geometric-graded","map-graded"),
}
PROFILES = ("f9-stage-v1","f9-stage-compact-v1")


def grading(name):
    if name=="uniform":
        return {"kind":"uniform"}
    if name=="widths-equal":
        return {"kind":"widths","values":[1/8]*8}
    if name=="widths-graded":
        return {"kind":"widths","values":[q/16 for q in (1,2,2,3,1,2,2,3)]}
    if name.startswith("geometric"):
        return {"kind":"geometric","ratio":1 if name=="geometric-one" else 9/8}
    if name.startswith("map"):
        return {"kind":"map","expression":"xi" if name=="map-identity" else "(xi+xi^2)/2"}
    raise ValueError(name)


def aliases():
    for provider, spellings in SPELLINGS.items():
        for label,profile in product(spellings,PROFILES):
            if provider.startswith("periodic"):
                case = json.loads((ROOT/"cases/f9/f9-periodic-line.json").read_bytes())
                case.pop("exact_solution",None)
                case["time"] = {"policy":"fixed","integrator":"fe","steps":1,"dt":1/4096,"cfl_max":1/8}
            else:
                case = make_case(1,8,"muscl",CORRECTION,1/4096)
                case["initial_condition"] = {"fields":fields("1+sin(2*pi*x)/8",1,[1/4])}
            case["scheme"] = {"reconstruction":"muscl","limiter":"barth-jespersen","correction":CORRECTION}
            case["evidence"] = {"kind":profile}
            if label!="uniform" or provider.startswith("periodic"):
                case["mesh"]["grading"] = grading(label)
            yield f"grading.{provider}.{label}.{profile}",case,provider,label


def stage_cases(target):
    for name,case,_,_ in aliases():
        (target/f"{name}.json").write_bytes(canonical(case))


def expected_widths(label):
    if label=="geometric-graded":
        weights = [Fraction(9,8)**i for i in range(8)]
        return [w/sum(weights) for w in weights]
    if label=="map-graded":
        edges = [(x+x*x)/2 for x in (Fraction(i,8) for i in range(9))]
        return [r-l for l,r in zip(edges, edges[1:])]
    if label=="widths-graded":
        return list(map(Fraction,grading(label)["values"]))
    return [Fraction(1,8)]*8


def check_install(install,target):
    from decimal import localcontext
    from check_f9_periodic_reconstruction import check_endpoints

    binary = install/"bin/fv1d"
    target.mkdir(parents=True,exist_ok=True)
    records = {}
    equal = {}
    for name,config,provider,label in aliases():
        path = install/"share/cfdlean/f9"/f"{name}.json"
        run = target/name
        assert invoke(binary,target,path,"--output",run)["status"]=="complete"
        assert invoke(binary,target,path,"--f9-verify",run)["status"]=="verified"
        native,full = full_receipt(binary,target,path,run)
        case = json.loads(path.read_bytes())
        assert case==config
        selectors = executed_keys(case,full,decoded)
        assert selectors and all(key.split(".")[1]==provider for key in selectors)
        result = full["run"]
        widths = list(map(Fraction,result["reference_volumes"]))
        assert len(widths)==8 and all(abs(a-b)<=Fraction(1,2**44) and a>0
                                    for a,b in zip(widths,expected_widths(label),strict=True))
        assert (len(set(widths))>1)==label.endswith("graded")
        step, = result["steps"]
        stage, = step["stages"]
        with localcontext() as context:
            context.prec = 400
            stage_check(case,step,stage,result["mesh"])
        if provider.startswith("periodic"):
            assert check_endpoints(case,result,stage)
        if label not in ("widths-graded","geometric-graded","map-graded"):
            mode = "periodic" if provider.startswith("periodic") else "bounded"
            signature = (result["reference_volumes"],result["initial_words"],stage["output_words"],
                         stage["raw_column_samples"],stage["cell_rate_words"])
            assert equal.setdefault(mode,signature)==signature
        records[name] = dict(case_sha256=digest_path(path),executable_sha256=digest_path(binary),
                             trace_sha256=native["trace_sha256"],volume_rationals=result["reference_volumes"])
    (target/"receipt.json").write_bytes(canonical(records))
