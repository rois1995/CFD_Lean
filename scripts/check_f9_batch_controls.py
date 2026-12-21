"""Run native F9 compact batch identity, recipient and publication controls."""

from copy import deepcopy
import hashlib
import json
from pathlib import Path
from tempfile import TemporaryDirectory

from check_f9_affine_open import full_receipt
from check_f9_batch_publication import pinned_case, published_during_interruption
from check_f9_compact import KIND, check_empty_batch, checked_batch_steps, digest
from check_f9_installed import canonical, digest_path, invoke


def refusal(binary, target, case, run, output, reason, *extra, status=2):
    verdict = invoke(binary,target,case,"--f9-verify",run,"--f9-expand-all-steps",
                     "--output",output,*extra,status=status)
    assert verdict["reason"]==reason, verdict
    return verdict["reason"]


def recipient_controls(verdict, native, case, binary, artifact, scratch):
    original=json.loads(artifact.read_bytes())

    def changed(name):
        current=deepcopy(original)
        steps=current["steps"]
        if name=="wrong-kind":
            current["kind"]="f9-stage-expanded-v1"
        elif name=="wrong-version":
            current["schema_version"]=2
        elif name=="wrong-status":
            current["status"]="refused"
        elif name=="wrong-identity":
            current["trace_sha256"]="0"*64
        elif name=="delete-step":
            steps.pop()
        elif name=="extra-step":
            extra=deepcopy(steps[-1]["step"])
            extra["step"]=2
            steps.append({"step_index":2,"step":extra,"step_sha256":digest(extra)})
        elif name=="duplicate":
            steps[1]=deepcopy(steps[0])
        elif name=="reorder":
            steps.reverse()
        elif name=="shift-inner":
            steps[0]["step"]["step"]=1
            steps[0]["step_sha256"]=digest(steps[0]["step"])
        elif name=="step-digest":
            steps[0]["step_sha256"]="0"*64
        elif name=="rehashed-stage":
            steps[0]["step"]["stages"][0]["time_word"]="1"
            steps[0]["step_sha256"]=digest(steps[0]["step"])
        return canonical(current)+b"\n"

    records={}
    for name in ("wrong-kind","wrong-version","wrong-status","wrong-identity","delete-step",
                 "extra-step","duplicate","reorder","shift-inner","step-digest","rehashed-stage","truncation"):
        data=changed(name) if name!="truncation" else artifact.read_bytes()[:-7]
        mutated=scratch/f"{name}.json"
        mutated.write_bytes(data)
        command=verdict | {"batch":str(mutated),"batch_sha256":hashlib.sha256(data[:-1]).hexdigest()}
        try:
            checked_batch_steps(command,native,case,binary,mutated)
        except (AssertionError,ValueError):
            records["recipient-"+name]=digest_path(mutated)
        else:
            raise AssertionError(f"batch recipient accepted {name}")
    return records


def check_input_limit(binary, directory, case, native, target):
    limit=64*1024**2+1
    with TemporaryDirectory(dir=directory) as work:
        candidate=Path(work)/"f9-trace.json"
        raw=canonical(native)
        remaining=limit-len(raw)
        assert remaining>0
        with candidate.open("xb") as stream:
            stream.write(raw)
            while remaining:
                n=min(remaining,1024**2)
                stream.write(b" "*n)
                remaining-=n
        accepted=invoke(binary,directory,case,"--f9-verify",candidate.parent,
                        "--f9-expand-all-steps","--output",target)
        assert accepted["status"]=="verified"
        with candidate.open("ab") as stream:
            stream.write(b" ")
        refused=target.with_name("input-limit-refused")
        refusal(binary,directory,case,candidate.parent,refused,"report-limit",status=4)
        assert not refused.exists()
    return dict(accepted=limit,rejected=limit+1,reason="report-limit")


def check_weak_controls(install,directory,dimension):
    from check_f8_installed import fields, patch
    from check_f9_compact import projected_steps
    from check_f9_reconstruction_blend import CORRECTION, check_weak_seed_trace
    from f9_smooth_contact import make_case

    binary=install/"bin"/f"fv{dimension}d"
    if dimension==1:
        fixtures=install/"share/cfdlean/f9"
        cases=[json.loads((fixtures/f"f9-weak-boundary-muscl-{tag}-compact.json").read_bytes())
               for tag in ("matching","different")]
    else:
        config=make_case(2,8,"muscl",CORRECTION,1/4096)
        config["evidence"]={"kind":KIND}
        config["initial_condition"]={"fields":fields("5/4",1,[1/4,0])}
        config["boundary_condition"]={"kind":"euler-physical-v2","patches":[
            patch(name,"far-field",fields("5/4",1,[1/4,0]))
            for name in ("west","east","south","north")]}
        different=deepcopy(config)
        different["boundary_condition"]["patches"][0]["fields"]["rho"]="9/8"
        cases=[config,different]

    def low_cells(trace):
        return trace["run"]["steps"][0]["stages"][0]["reconstruction_blend"]["low_seed_check"]["cells"]

    receipts={}
    for tag,config in zip(("matching","different"),cases,strict=True):
        case,run=directory/f"weak-{tag}.json",directory/f"weak-{tag}"
        case.write_bytes(canonical(config))
        assert invoke(binary,directory,case,"--output",run)["status"]=="complete"
        native,full=full_receipt(binary,directory,case,run,batch=lambda dst: invoke(
            binary,directory,case,"--f9-verify",run,"--f9-expand-all-steps","--output",dst))
        check_weak_seed_trace(config,full["run"])
        rows=low_cells(full)
        if tag=="matching":
            assert all(row["weak_mean_residual"]["identity_id"]=="same-entropy-record" for row in rows)
            continue
        selected=next(i for i,row in enumerate(rows) if row["weak_mean_residual"]["identity_id"] is None)
        source=run/"f9-trace.json"
        original=source.read_bytes()
        for mutation in ("omitted","altered","forged-exact"):
            candidate=deepcopy(full)
            row=low_cells(candidate)[selected]
            if mutation=="omitted":
                del row["weak_mean_residual"]
            elif mutation=="altered":
                row["weak_mean_residual"]["upper"]="1/1"
            else:
                row["weak_mean_residual"]={"lower":"0/1","upper":"0/1","precision_bits":None,
                                           "identity_id":"same-entropy-record","witness":"exact-identity"}
            try:
                check_weak_seed_trace(config,candidate["run"])
            except (AssertionError,KeyError):
                pass
            else:
                raise AssertionError(f"weak certificate accepted {mutation}")
            projected=native["run"] | {"steps":projected_steps(candidate["run"])}
            try:
                source.write_bytes(canonical(native | {"run":projected,"trace_sha256":digest(projected)}))
                out=directory/f"weak-refused-{mutation}"
                receipts[mutation]=refusal(binary,directory,case,run,out,"f9-stage-ledger-mismatch")
                assert not out.exists()
            finally:
                source.write_bytes(original)
    return {"recipient-weak-negative":{key:receipts[key] for key in ("omitted","altered")},
            "recipient-weak-forged-exact":receipts["forged-exact"]}


def check_provider_parity(install, target):
    from f9_affine_campaign import build

    fixtures=install/"share/cfdlean/f9"
    ordinary_cases={
        "line": json.loads((fixtures/"f9-first-order-periodic-line-legacy-fe-fixed-dt.json").read_bytes()),
        "plane": json.loads((fixtures/"f9-first-order-periodic-sheared-legacy-fe-fixed-dt.json").read_bytes()),
        "bounded": json.loads((fixtures/"f9-bc-1d-pressure-epo-muscl.json").read_bytes()),
        "physical": json.loads((fixtures/"f9-bc-2d-subsonic-epo-muscl.json").read_bytes()),
        "polygon": json.loads((fixtures/"f9-first-order-indexed-triangular-legacy-fe-fixed-dt-pressure.json").read_bytes()),
        "copy-owner": json.loads((fixtures/"f9-first-order-indexed-copy-owner-sheared-legacy-fe-fixed-dt.json").read_bytes()),
        "affine": build("rectangular.uniform.oblique.ordered","muscl","vanleer","epo",
                        "legacy","fe","fixed-dt",KIND,"far-field")[1]
    }
    receipts={}
    for provider,config in ordinary_cases.items():
        if provider=="physical":
            # Use the legacy MUSCL route: the subsonic EPO trial rejects at the second FE visit.
            del config["scheme"]["correction"]
        binary=install/"bin"/f'fv{config["schema_version"]}d'
        for count in (1,2):
            work=target/provider/str(count)
            work.mkdir(parents=True)
            case=work/"case.json"
            ordinary=work/"ordinary.json"
            run=work/"compact"
            ordinary_run=work/"ordinary"
            config["time"]={"integrator":"fe" if count==1 else "ssprk2","policy":"fixed",
                            "steps":count,"dt":1/4096,"cfl_max":1/8}
            case.write_bytes(canonical(config | {"evidence":{"kind":KIND}}))
            ordinary.write_bytes(canonical(config | {"evidence":{"kind":"f9-stage-v1"}}))
            assert invoke(binary,work,case,"--output",run)["status"]=="complete"
            assert invoke(binary,work,ordinary,"--output",ordinary_run)["status"]=="complete"
            _,legacy=full_receipt(binary,work,case,run)
            _,expanded=full_receipt(binary,work,case,run,batch=lambda dst: invoke(
                binary,work,case,"--f9-verify",run,"--f9-expand-all-steps","--output",dst))
            original=json.loads((ordinary_run/"f9-trace.json").read_bytes())
            assert expanded["run"]["steps"] == legacy["run"]["steps"] == original["run"]["steps"]
            receipts[f"{provider}/{count}"]={"case_sha256":digest_path(case),
                "ordinary_trace_sha256":original["trace_sha256"],"batch_trace_sha256":expanded["trace_sha256"],
                "executable_sha256":digest_path(binary),"steps":count}
    (target/"batch-provider-parity.json").write_bytes(canonical(receipts))


def check_install(install, target):
    target.mkdir(parents=True)
    records={}
    fixtures=install/"share/cfdlean/f9"
    for dimension in (1,2):
        binary=install/"bin"/f"fv{dimension}d"
        opposite=install/"bin"/f"fv{3-dimension}d"
        publication=target/f"publication-{dimension}d"
        published_during_interruption(install,publication,dimension)
        directory=target/f"{dimension}d"
        directory.mkdir()
        case=pinned_case(install,directory,dimension)
        run=directory/"run"
        out=directory/"batch"
        assert invoke(binary,directory,case,"--output",run)["status"]=="complete"
        verdict=invoke(binary,directory,case,"--f9-verify",run,"--f9-expand-all-steps","--output",out)
        source=run/"f9-trace.json"
        native=json.loads(source.read_bytes())
        artifact=out/"f9-expanded-batch.json"
        steps=checked_batch_steps(verdict,native,case,binary,artifact)
        config=json.loads(case.read_bytes())
        ordinary=directory/"ordinary.json"
        ordinary.write_bytes(canonical(config | {"evidence":{"kind":"f9-stage-v1"}}))
        ordinary_run=directory/"ordinary"
        assert invoke(binary,directory,ordinary,"--output",ordinary_run)["status"]=="complete"
        _,legacy=full_receipt(binary,directory,case,run)
        ordinary_steps=json.loads((ordinary_run/"f9-trace.json").read_bytes())["run"]["steps"]
        assert steps==ordinary_steps==legacy["run"]["steps"]
        record={"legacy-parity-fe-two-steps":digest_path(artifact)}
        alias=fixtures/f"f9-compact-check-alias-{dimension}d-compact.json"
        alias_run=directory/"alias"
        assert invoke(binary,directory,alias,"--output",alias_run)["status"]=="complete"
        _,alias_full=full_receipt(binary,directory,alias,alias_run,batch=lambda dst: invoke(
            binary,directory,alias,"--f9-verify",alias_run,"--f9-expand-all-steps","--output",dst))
        assert alias_full["run"]["correction"]=="check"
        record["invariant-domain"]=alias_full["trace_sha256"]
        alt=directory/"different.json"
        alt.write_bytes(canonical(config | {"description":"Changed archived input identity."}))
        spatial=directory/"spatial.json"
        spatial.write_bytes(canonical(config | {"evidence":{"kind":"f9-spatial-v1"}}))
        rejected=directory/"refused"
        record["ordinary-profile"]=refusal(binary,directory,ordinary,ordinary_run,rejected,"f9-expand-requires-compact")
        record["spatial-profile"]=refusal(binary,directory,spatial,run,rejected,"f9-expand-requires-compact")
        record["wrong-dimension"]=refusal(opposite,directory,case,run,rejected,"dimension-mismatch")
        record["wrong-case"]=refusal(binary,directory,alt,run,rejected,"case-mismatch")
        record["invalid-mixed-flags"]=refusal(binary,directory,case,run,rejected,"incompatible-options",
                                              "--f9-expand-step","0")
        nondirectory=directory/"nondirectory"
        nondirectory.touch()
        record["write-failure"]=refusal(binary,directory,case,run,nondirectory,"f9-batch-write-error")
        for control,reason in (("wrong-executable","executable-mismatch"),
                               ("altered-compact-parent","f9-stage-ledger-mismatch")):
            changed=deepcopy(native)
            body=changed["run"]
            if control=="wrong-executable":
                body["executable_sha256"]="0"*64
            else:
                transfer=body["steps"][0]["stages"][0]["interior"][0]
                transfer[0]=str(int(transfer[0])^1)
            changed["trace_sha256"]=digest(body)
            original=source.read_bytes()
            try:
                source.write_bytes(canonical(changed))
                record[control]=refusal(binary,directory,case,run,rejected,reason)
            finally:
                source.write_bytes(original)
        assert not rejected.exists()
        with TemporaryDirectory(dir=directory) as work:
            record.update(recipient_controls(verdict,native,case,binary,artifact,Path(work)))
        published=json.loads((publication/"publication-receipt.json").read_bytes())
        record["interruption-before-commit"]=published["prior_sha256"]
        record["interruption-after-commit"]=published["committed_sha256"]
        empty=directory/"empty"
        check_empty_batch(binary,fixtures,empty,dimension)
        record["empty-fixed-cfl"]=digest_path(empty/"batch/f9-expanded-batch.json")
        record["cap-input"]=check_input_limit(binary,directory,case,native,directory/"input-limit")
        record.update(check_weak_controls(install,directory,dimension))
        records[f"{dimension}d"]={"executable_sha256":digest_path(binary),"case_sha256":digest_path(case),
                                  "controls":record}
    (target/"batch-controls.json").write_bytes(canonical(records))
    check_provider_parity(install,target/"provider-parity")
