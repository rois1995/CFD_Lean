"""Exercise each ordered pair of resolved open regimes at native F9 endpoints."""

from decimal import localcontext
from fractions import Fraction
from itertools import product
import json

from check_f8_installed import conserved, fields, indexed_mesh, patch, word
from check_f9_affine_open import full_receipt
from check_f9_installed import canonical, digest_path, invoke
from check_f9_reconstruction_blend import CORRECTION, stage_check
from f9_smooth_contact import make_case


PROFILES = ("f9-stage-v1","f9-stage-compact-v1","f9-spatial-v1")
VELOCITY = {
    "subsonic-inflow":Fraction(1,4),
    "supersonic-inflow":Fraction(3,2),
    "subsonic-outflow":Fraction(-1,4),
    "supersonic-outflow":Fraction(-3,2),
}


def controls():
    for geometry,low,high in product(("bounded-1d","indexed-rectangular","indexed-sheared"),VELOCITY,VELOCITY):
        dimension = 1 if geometry=="bounded-1d" else 2
        profiles = PROFILES[:2] if dimension==1 else PROFILES
        center, edge = VELOCITY[low], VELOCITY[high]
        velocities = [center + 2*min(i,4)*(center-edge) for i in range(8)]
        exterior = Fraction(3,2) if "supersonic-inflow" in (low,high) else Fraction(1,4)
        for profile in profiles:
            case = make_case(dimension,8,"weno-js5",CORRECTION,1/4096)
            case["evidence"]["kind"] = profile
            if geometry=="indexed-sheared":
                case["mesh"] = indexed_mesh((8,8),(("0","1"),("0","1")),shear="1/4")
            transverse = [] if dimension==1 else [0]
            rows = 1 if dimension==1 else 8
            def boundary_data(case, densities):
                case["initial_condition"] = {"words":[
                    list(map(word,conserved(rho,[float(u)]+transverse,1,1.5)))
                    for _ in range(rows) for rho,u in zip(densities,velocities,strict=True)
                ]}
                west = fields(1,1,[float(exterior)]+transverse)
                east = fields(densities[-1],1,[float(velocities[-1])]+transverse)
                laws = [patch("west","open",west),patch("east","open",east)]
                if dimension==2:
                    laws.extend(patch(name,"symmetry") for name in ("south","north"))
                return case | {"boundary_condition":case["boundary_condition"] | {"patches":laws}}

            original = None
            density = [1]*8
            if dimension==2 and (low,high)==("supersonic-outflow","subsonic-inflow"):
                original = boundary_data(dict(case),density)
                # The last three columns vary while west stencils retain the same data.
                density = [1+max(0,i-4)/64 for i in range(8)]
            case = boundary_data(case,density)
            yield f"regime.{geometry}.{low}.{high}.{profile}",case,low,high,original


def stage_cases(target):
    for name,case,_,_,original in controls():
        (target/f"{name}.json").write_bytes(canonical(case))
        if original is not None:
            (target/f"{name}-original.json").write_bytes(canonical(original))


def check_install(install,target):
    target.mkdir(parents=True,exist_ok=True)
    records = {}
    for name,config,low,high,original in controls():
        path = install/"share/cfdlean/f9"/f"{name}.json"
        binary = install/"bin"/f"fv{config['schema_version']}d"
        run = target/name
        flags = ("--f9-spatial",) if config["evidence"]["kind"]=="f9-spatial-v1" else ()
        refusal = None
        if original is not None:
            previous = path.with_stem(f"{name}-original")
            assert json.loads(previous.read_bytes())==original
            refused = invoke(binary,target,previous,*flags,"--output",target/previous.stem,status=2)
            assert (refused["reason"],refused["step"],refused["fe_label"],
                    refused["cell"],refused["incidence"],refused["external"]) == (
                        "entropy-budget-exceeded",0,0,7,None,False)
            assert not (target/previous.stem/"f9-trace.json").exists()
            refusal = {"case_sha256":digest_path(previous),"status":refused}
        assert invoke(binary,target,path,*flags,"--output",run)["status"]=="complete"
        assert invoke(binary,target,path,"--f9-verify",run)["status"]=="verified"
        native,full = full_receipt(binary,target,path,run)
        case = json.loads(path.read_bytes())
        assert case==config
        step, = full["run"]["steps"]
        stage, = step["stages"]
        with localcontext() as context:
            context.prec = 400
            stage_check(case,step,stage,full["run"])
        boundary = stage["reconstruction_blend"]["boundary"][0]
        assert boundary["patch"]=="west"
        recorded = [[node["regime"] for node in boundary[key]["node_records"]] for key in ("low","high")]
        assert recorded==[[low]*len(recorded[0]),[high]*len(recorded[1])]
        assert recorded[0] and recorded[1]
        factor = Fraction(boundary["factor"])
        if low!=high:
            assert factor in (0,1)
        records[name] = dict(case_sha256=digest_path(path),executable_sha256=digest_path(binary),
                             trace_sha256=native["trace_sha256"],low=low,high=high,factor=str(factor),original_refusal=refusal)
    (target/"receipt.json").write_bytes(canonical(records))
