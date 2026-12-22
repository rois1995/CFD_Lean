"""Generate and run a shard of the frozen affine F9 selector matrix."""

import argparse
from copy import deepcopy
from fractions import Fraction
from itertools import product
import json
from pathlib import Path
import tarfile
import tempfile

from check_f8_installed import conserved, fields, indexed_mesh, patch, word
from check_f9_affine_open import batch_evidence, replay_full_receipt
from check_f9_installed import canonical, decoded, digest_path, invoke
from check_f9_reconstruction_blend import check_weak_seed_trace, high_transfer_branches
from f9_affine_geometry import variant_selectors
from f9_smooth_contact import make_case
from f9_temporal_graded_contact import FACES, graded_case


FRAMES = {
    "identity": ((1,0),(0,1)),
    "quarter-turn": ((0,-1),(1,0)),
    "oblique": ((Fraction(3,4),-1),(1,Fraction(3,4))),
}
SCHEDULES = {
    "fixed-dt": {"policy":"fixed","steps":1,"dt":1/4096,"cfl_max":1/8},
    "cfl-fixed-steps": {"policy":"fixed","steps":1,"cfl":1/256,"cfl_max":1/8},
    "cfl-fixed-final": {"policy":"fixed","final_time":1/4096,"cfl":1/32,"cfl_max":1/8},
    "cfl-adaptive-final": {"policy":"adaptive","final_time":1/4096,"cfl":1/32,"cfl_max":1/8},
}
FAMILIES = {
    "copy-owner": {"copy-owner"},
    "pressure": {"slip-wall-pressure","symmetry"},
    "reflected": {"slip-wall-reflected","symmetry"},
    "subsonic": {"subsonic-inflow","subsonic-outflow","symmetry"},
    "supersonic": {"supersonic-inflow","supersonic-outflow","symmetry"},
    "far-field": {"far-field"},
}


def mapped_mesh(mesh, matrix, cycle):
    (a,b),(c,d) = matrix
    jac = a*d-b*c

    def position(pair):
        x,y = map(Fraction,pair)
        return [float(a*x+b*y),float(c*x+d*y)]

    def area(pair):
        x,y = map(Fraction,pair)
        return [float(d*x-c*y),float(a*y-b*x)]

    for i,cell in enumerate(mesh["cells"]):
        corners = list(map(position,cell["vertices"]))
        offset = i%4 if cycle=="cyclic" else 0
        cell["vertices"] = corners[offset:]+corners[:offset]
        cell["volume"] *= float(jac)
    for face in mesh["faces"]+mesh["boundaries"]:
        face["area"] = area(face["area"])
        if "center" in face:
            face["center"] = position(face["center"])


def build(variant, scheme, limiter, correction, speed, integrator, schedule, profile, family):
    base,spacing,frame,cycle = variant.split(".")
    edges = FACES if spacing=="graded" else tuple(j/8 for j in range(9))
    n = len(edges)-1
    high = correction if correction!="legacy" else None
    if n==8:
        case = make_case(2,n,scheme,high,1/4096)
    else:
        geometry = graded_case("muscl","epo",4096,True)["mesh"]
        case = make_case(2,n,scheme,high,1/4096)
        case["mesh"] = geometry
    if base=="sheared":
        mapped_mesh(case["mesh"],((1,Fraction(1,4)),(0,1)),"ordered")
    companion = deepcopy(case)
    # The canonical companion supplies its geometry and case identity.
    matrix = FRAMES[frame]
    m, j = matrix
    mapped_mesh(case["mesh"],matrix,cycle)
    u = {"subsonic":Fraction(1,4),"supersonic":Fraction(2),"far-field":Fraction(1,4)}.get(family,Fraction(0))
    velocity = [float(m[0]*u),float(j[0]*u)]
    case["initial_condition"]["words"] = [
        list(map(word,conserved(1+row/64,velocity,1,1.5))) for row in range(n) for _ in range(n)
    ]
    scheme_data = case["scheme"]
    if scheme=="muscl":
        scheme_data["limiter"] = limiter
    if speed!="legacy":
        scheme_data["rusanov_speed"] = speed
    if family=="copy-owner":
        case["boundary_condition"]={"kind":"copy-owner"}
        for face in case["mesh"]["faces"]+case["mesh"]["boundaries"]:
            face.pop("center",None)
        for face in companion["mesh"]["faces"]+companion["mesh"]["boundaries"]:
            face.pop("center",None)
        companion["boundary_condition"]={"kind":"copy-owner"}
    else:
        jac = m[0]*j[1]-m[1]*j[0]
        y = f"((-({j[0]})*x+({m[0]})*y)/({jac}))"
        rho = str(1+Fraction(n-1,64))
        for row in reversed(range(n-1)):
            rho = f"if {y} < ({Fraction(edges[row+1])}) then ({1+Fraction(row,64)}) else ({rho})"
        incoming = fields(rho,1,velocity)
        laws = [patch("south","symmetry"),patch("north","symmetry")]
        if family in ("subsonic","supersonic"):
            laws += [patch("west","open",incoming),patch("east","open",fields(None,1,None))]
        elif family=="far-field":
            laws = [patch(name,"far-field",incoming) for name in ("west","east","south","north")]
        else:
            realization = "reflected-rusanov" if family=="reflected" else "pressure"
            laws += [patch("west","slip-wall",realization=realization),patch("east","symmetry")]
        case["boundary_condition"]["patches"] = laws
        for mesh in (case["mesh"],companion["mesh"]):
            for face in mesh["faces"]:
                face.pop("center",None)
    case["time"] = SCHEDULES[schedule] | {"integrator":integrator}
    case["evidence"]["kind"] = profile
    return companion,case


def noncontact_copy_owner(case):
    from math import isqrt

    n = isqrt(len(case["mesh"]["cells"]))
    assert n*n==len(case["mesh"]["cells"])
    case["initial_condition"]["words"] = [
        list(map(word,conserved(1+row/64,[0,0],1+(row+column)/128,1.5)))
        for row,column in product(range(n),repeat=2)
    ]


def check_boundary_sites(case,stage):
    from check_f8_installed import check_branch, exact_words, flux_oracle, physical
    if not stage["boundary"]:
        return
    gamma = Fraction(case["model"]["gamma"])
    policies = {p["name"]:p for p in case["boundary_condition"].get("patches",[])}
    for face in stage["boundary"]:
        area = exact_words(face["area_words"])
        policy = policies.get(face["patch"],{"kind":"copy-owner"})
        for node in face["nodes"]:
            actual = node["realized"]
            owner = exact_words(node["owner_words"])
            samples = {sample["field"]:exact_words((sample["word"],))[0]
                       for sample in actual["samples"]}
            branch = actual["branch"]
            check_branch(gamma,area,owner,policy,samples,branch)
            rate, = exact_words((actual["coefficient_word"],))
            expected = (physical(gamma,area,owner) if branch=="copy-owner" else
                        flux_oracle(gamma,area,owner,branch,samples,rate))
            words = exact_words(actual["transfer_words"])
            assert all(abs(q-r) <= Fraction(1,2**44)*(1+abs(r)) for q,r in zip(words,expected,strict=True))


def declared_selectors(axes):
    variant, scheme, limiter, correction, speed, integrator, schedule, profile, family = axes
    base = variant.split(".")[0]
    shape = "rectangle" if base=="rectangular" else "sheared-quad"
    geometry = f"indexed-copy-owner-{base}" if family=="copy-owner" else f"indexed-{base}"
    return sorted(f"{variant}|euler.{geometry}.{shape}.{branch}.rusanov.{scheme}.{limiter}."
                  f"{correction}.{speed}.{integrator}.{schedule}.{profile}" for branch in FAMILIES[family])


def run_case(install,parent,index,axes):
    variant, scheme, limiter, correction, speed, integrator, schedule, profile, family = axes
    companion,case = build(*axes)
    if family=="copy-owner":
        noncontact_copy_owner(case)
    path=parent/f"case-{index}.json"
    path.write_bytes(canonical(case))
    companion_file = parent/f"companion-{index}.json"
    companion_file.write_bytes(canonical(companion))
    binary=install/"bin/fv2d"
    archive=parent/f"run-{index}"
    flags=("--f9-spatial",) if profile=="f9-spatial-v1" else ()
    required = FAMILIES[family]
    try:
        assert invoke(binary,parent,path,*flags,"--output",archive)["status"]=="complete"
        native,full=replay_full_receipt(binary,parent,path,archive,profile)
        if correction=="blend-reconstruction":
            check_weak_seed_trace(case,full["run"])
            assert required <= high_transfer_branches(full), "a required branch has no high-order visit"
        for step in full["run"]["steps"]:
            for stage in step["stages"]:
                if stage["kind"]=="forward":
                    check_boundary_sites(case,stage)
        keys=set(variant_selectors(variant,companion,case,full,decoded))
        observed=sorted(key.rsplit(".",1)[0]+"."+profile for key in keys)
        realized={key.split("|",1)[1].split(".")[3] for key in observed}
        assert required <= realized
        return {"configuration":axes,"declared":declared_selectors(axes),"selectors":observed,
                "case_sha256":native["run"]["case_sha256"],
                "trace_sha256":native["trace_sha256"],"executable_sha256":native["run"]["executable_sha256"],
                "companion_sha256":digest_path(companion_file)} | batch_evidence(parent,path,profile)
    except (AssertionError,ValueError,TimeoutError) as error:
        return {"configuration":axes,"declared":declared_selectors(axes),"selectors":[],
                "error":str(error),"case_sha256":digest_path(path)}


def rows_from_keys(keys):
    for item in sorted(keys):
        variant,key=item.split("|",1)
        _,_,_,branch,_,scheme,limiter,correction,speed,integrator,schedule,profile=key.split(".")
        if branch=="symmetry":
            continue
        family=next(key for key,branches in FAMILIES.items() if branch in branches)
        if branch in ("subsonic-outflow","supersonic-outflow"):
            continue
        yield variant,scheme,limiter,correction,speed,integrator,schedule,profile,family


def main():
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--install",type=Path,required=True)
    parser.add_argument("--keys",type=Path,required=True)
    parser.add_argument("--receipts",type=Path,required=True)
    parser.add_argument("--limit",type=int)
    parser.add_argument("--variant")
    parser.add_argument("--batch-owns-compact", action="store_true")
    parser.add_argument("--shard-count",type=int,default=1)
    parser.add_argument("--shard-index",type=int,default=0)
    args=parser.parse_args()
    if not 0 <= args.shard_index < args.shard_count:
        parser.error("shard index must be in range")
    args.receipts.mkdir(parents=True,exist_ok=True)
    keys=json.loads(args.keys.read_bytes())
    if args.variant:
        keys=[key for key in keys if key.startswith(args.variant+"|")]
    if args.batch_owns_compact:
        keys = [key for key in keys if not key.endswith(".f9-stage-compact-v1")]
    rows=list(rows_from_keys(keys))
    shard = list(enumerate(rows))[args.shard_index::args.shard_count][:args.limit]
    assert shard
    failures = 0
    with ((args.receipts/"coverage.jsonl").open("w") as out,
          tarfile.open(args.receipts/"native-runs.tar.gz","w:gz",compresslevel=3) as archive):
        for i,axes in shard:
            with tempfile.TemporaryDirectory(dir=args.receipts) as scratch:
                parent = Path(scratch).resolve()
                receipt = run_case(args.install.resolve(),parent,i,axes)
                archive.add(parent,arcname=f"case-{i}")
            print(json.dumps(receipt),file=out,flush=True)
            failures += not receipt["selectors"]
    stored = {name:digest_path(args.receipts/name) for name in ("coverage.jsonl","native-runs.tar.gz")}
    (args.receipts/"artifact-sha256.json").write_bytes(canonical(stored))
    if failures:
        raise SystemExit(f"{failures} affine selector runs remain open")


if __name__=="__main__":
    main()
