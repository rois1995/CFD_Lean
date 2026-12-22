"""Sharp high-only sonic and stagnant open-boundary controls."""

from copy import deepcopy
from fractions import Fraction
from itertools import product
import json

from check_f8_installed import fields, indexed_mesh, patch, word
from check_f9_affine_open import full_receipt
from check_f9_installed import canonical, digest_path, invoke
from check_f9_reconstruction_blend import CORRECTION, check_trace, require_mutation_refusal
from f9_smooth_contact import make_case


def rows():
    for provider,reason in product(("line","rectangle","shear"),("stagnant-open","sonic-open")):
        dim = 1 if provider=="line" else 2
        profiles = ("f9-stage-v1","f9-stage-compact-v1")
        if dim==2:
            profiles += ("f9-spatial-v1",)
        for profile in profiles:
            case = make_case(dim,8,"muscl",CORRECTION,1/4096)
            case["scheme"]["limiter"] = "none"
            case["evidence"]["kind"] = profile
            if provider=="shear":
                case["mesh"] = indexed_mesh((8,8),(("0","1"),("0","1")),shear="1/4")
            transverse = [] if dim==1 else [0]
            count = 1 if dim==1 else 8
            gamma = Fraction(17,16) if provider=="shear" else Fraction(3,2)
            case["model"]["gamma"] = float(gamma)
            if reason=="sonic-open":
                # On shear, |A|²=17/16 after division by the edge length.
                # With gamma=17/16 and p=rho=1 the sonic speed is exactly 17/16.
                vx,pressure = ((Fraction(17,16),Fraction(1)) if provider=="shear"
                               else (Fraction(3,2),Fraction(3,2)))
            else:
                vx,pressure = Fraction(0),Fraction(1)
            offset = [Fraction(2*i+1,128) for i in range(8)]
            xmom = [vx+x for x in offset]
            energy = [pressure/(gamma-1)+vx*vx/2+(vx+offset[0]/2)*x for x in offset]
            case["initial_condition"]["words"] = [
                [word(float(w)) for w in [1,u,*transverse,e]]
                for _ in range(count) for u,e in zip(xmom,energy,strict=True)]
            laws = []
            for name,i in (("west",0),("east",7)):
                local_p = (gamma-1)*(energy[i]-xmom[i]**2/2)
                laws.append(patch(name,"open",fields(1,float(local_p),[float(xmom[i]),*transverse])))
            if dim==2:
                laws.extend(patch(name,"symmetry") for name in ("south","north"))
            case["boundary_condition"]["patches"]=laws
            yield f"high-only.{provider}.{reason}.{profile}",case,reason


def stage_cases(target):
    for name,case,_ in rows():
        (target/f"{name}.json").write_bytes(canonical(case))
        raw = case | {"scheme":case["scheme"] | {"correction":"check"}}
        (target/f"{name}-raw.json").write_bytes(canonical(raw))


def check_install(install,target):
    target.mkdir(parents=True,exist_ok=True)
    records = {}
    fixtures = install/"share/cfdlean/f9"
    for name,case,reason in rows():
        binary = install/"bin"/f"fv{case['schema_version']}d"
        flags = ("--f9-spatial",) if name.endswith("f9-spatial-v1") else ()
        path = fixtures/f"{name}.json"
        assert json.loads(path.read_bytes())==case
        output = target/name
        actual = invoke(binary,target,path,*flags,"--output",output)
        assert actual["status"]=="complete"
        assert invoke(binary,target,path,"--f9-verify",output)["status"]=="verified"
        native,report = full_receipt(binary,target,path,output)
        assert check_trace(case,report)==1
        stage = report["run"]["steps"][0]["stages"][0]
        proof = stage["reconstruction_blend"]
        assert proof["failure"] == {
            "class":"high-unavailable","face":0,"label":0,"node":0,"patch":"west","reason":reason}
        assert proof["low_seed_check"]["status"]=="verified"
        assert not proof["trials"] and all(Fraction(row["factor"])==0
                                          for group in ("interior","boundary") for row in proof[group])
        raw,applied = stage["raw_column_samples"],stage["column_samples"]
        assert raw != applied
        if not flags and native["kind"]=="f9-stage-v1":
            swapped = deepcopy(native)
            visit = swapped["run"]["steps"][0]["stages"][0]
            visit["raw_column_samples"],visit["column_samples"] = applied,raw
            require_mutation_refusal(binary,target,path,output,swapped)
        raw_case = fixtures/f"{name}-raw.json"
        refused = invoke(binary,target,raw_case,*flags,"--output",target/raw_case.stem,status=2)
        assert (refused["reason"],refused["external"],refused["incidence"])==(reason,True,0)
        records[name] = dict(case_sha256=digest_path(path),raw_case_sha256=digest_path(raw_case),
                             executable_sha256=digest_path(binary),trace_sha256=native["trace_sha256"],
                             failure=proof["failure"],raw_refusal=refused)
    (target/"receipt.json").write_bytes(canonical(records))
