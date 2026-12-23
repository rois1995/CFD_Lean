"""Rebind downloaded F9 batch receipts to the assigned native cases and visits."""

from copy import deepcopy
from functools import cache
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
import tarfile

from check_f9_affine_open import ordinary_replay_record
from check_f9_compact import KIND, checked_batch_steps, digest
from check_f9_installed import canonical, decoded, digest_path
from f9_affine_geometry import validate_first_order_geometry, variant_selectors
from f9_batch_cases import check_grading, resolve_case
from f9_batch_plan import MUSCL_FAMILIES, PAIR_FAMILIES, PRODUCER_MUSCL_FAMILIES, REFUSAL_FAMILIES, digest as manifest_digest
from f9_executed_keys import executed_keys
from f9_muscl_activity import STAGE_CONTROLS, check_activity


def sealed(path):
    body = json.loads(path.read_bytes())
    identity = body.pop("sha256")
    if manifest_digest(body)!=identity:
        raise ValueError(f"{path}: envelope digest mismatch")
    return body


def extract_one(archive, name, path, limit):
    members = [member for member in archive.getmembers() if member.name==name]
    if len(members)!=1 or not members[0].isfile() or not 0 < members[0].size <= limit:
        raise ValueError(f"missing, repeated, or invalid archived {name}")
    with archive.extractfile(members[0]) as stream, path.open("xb") as file:
        while chunk := stream.read(1024**2):
            file.write(chunk)


def executable_identity(path):
    stat=path.stat()
    return stat.st_dev,stat.st_ino,stat.st_size,stat.st_mtime_ns,stat.st_ctime_ns


@cache
def binary_digest(binary, metadata):
    value=digest_path(binary)
    if executable_identity(binary)!=metadata:
        raise ValueError(f"{binary}: installation changed during digest verification")
    return value


def refusal_positive_controls(archive, target, case, run, keys, evidence, replayed):
    from check_f9_blend import inspect as inspect_blend
    from f9_bounded_weno_oracle import check_bounded_weno
    from check_f9_epo import inspect as inspect_epo
    from check_f9_muscl_closure import check_closure
    from check_f9_reconstruction_blend import check_trace, high_transfer_branches
    from check_f9_schedule_routes import check_clocks
    from f9_affine_campaign import check_boundary_sites
    from f9_muscl_activity import has_muscl_slope
    from f9_nominal_campaign import check_nominal_alias, inadmissible_reconstruction, short_stencil

    case_sha256 = evidence["case_sha256"]
    executable = evidence["executable_sha256"]
    profile = case["evidence"]["kind"]
    mode = run["correction"]
    order = run["reconstruction"]

    def result_file(name, config, reason, *, located=False, suffix=False):
        file = target / name
        extract_one(archive,name,file,1024**2)
        result = json.loads(file.read_bytes())
        assert result["status"]=="refused" and not result["guarantee"]
        assert (result["reason"].endswith(reason) if suffix else result["reason"] == reason)
        assert result["case_sha256"]==config and result["executable_sha256"]==executable
        if located:
            assert (result["step"], result["fe_label"]) == (0,0)

    check_clocks(case,run,check_exterior=False)
    visits = [stage for step in run["steps"] for stage in step["stages"] if stage["kind"]=="forward"]
    for stage in visits:
        check_boundary_sites(case,stage)
    controls = {"changed-trace-word","mean-and-face-polynomial","stage-clock","realized-transfer"}
    result_file("clock-mutation-result.json",case_sha256,"f9-stage-ledger-mismatch")
    if order == "muscl":
        check_closure(run)
        if any(has_muscl_slope(stage) for stage in visits):
            controls.add("effective-slope")
    else:
        checked_samples = [check_bounded_weno(case,run,stage) for stage in visits]
        if any(checked_samples):
            controls.add("interior-sample")
    if profile == "f9-stage-v1":
        reduced, reason = short_stencil(case, keys[0].split(".")[1])
        result_file("short-stencil-result.json",sha256(canonical(reduced)).hexdigest(),reason,located=True)
        controls.add("insufficient-stencil")
        if order == "weno-js5":
            result_file("moment-mutation-result.json",case_sha256,"f9-stage-ledger-mismatch")
            controls.add("bad-moment")

    if mode == "blend-reconstruction":
        assert check_trace(case,replayed)>0
        assert {key.split(".")[3] for key in keys} <= high_transfer_branches(replayed)
        controls.update({"shared-face-factor","reconstruction-moment-budget","paired-entropy-transfer",
                         "actual-probe-prefix","rounded-tableau-ledger"})
    elif mode == "blend":
        factors,_ = inspect_blend(case,replayed)
        assert factors
        controls.update({"shared-face-factor","simultaneous-cell-budget"})
    elif mode == "epo":
        if any(0 < factor < 1 for factor in inspect_epo(case,run)):
            controls.add("active-radial-factor")
    elif mode == "check":
        assert profile=="f9-stage-v1"
        alias_config, alias_trace, alias_status = [target/name for name in
                                                     ("unchecked.json","unchecked-trace.json","unchecked-replay.json")]
        extract_one(archive,"unchecked.json",alias_config,64*1024**2)
        extract_one(archive,"unchecked/f9-trace.json",alias_trace,64*1024**2)
        extract_one(archive,"unchecked-replay.json",alias_status,1024**2)
        alias = deepcopy(case)
        del alias["scheme"]["correction"]
        assert alias_config.read_bytes()==canonical(alias)
        trace = json.loads(alias_trace.read_bytes())
        alias_run = trace["run"]
        assert alias_run["case_sha256"]==digest_path(alias_config)
        assert alias_run["executable_sha256"]==executable and trace["trace_sha256"]==digest(alias_run)
        verdict = {"guarantee":False,"kind":profile,"level":"binary64-replay",
                   "schema_version":1,"status":"verified"}
        assert json.loads(alias_status.read_bytes())==ordinary_replay_record(verdict,trace,digest_path(alias_trace))
        check_nominal_alias(run,alias_run)
        raw_digest = sha256(canonical(inadmissible_reconstruction(case))).hexdigest()
        result_file("inadmissible-raw-result.json",raw_digest,": inadmissible-columns-sample",
                    located=True,suffix=True)
        controls.update({"historic-check-word-parity","raw-euler-check-refuses"})
    assert controls==set(evidence["controls"])
    return sorted(controls)


def observed(install, manifest, group, receipt, path):
    family = manifest["family"]
    case,keys,variant,companion,producer = resolve_case(install,family,group)
    evidence = receipt["evidence"]
    profile = case["evidence"]["kind"]
    if family in PAIR_FAMILIES:
        assert (evidence["pair"], evidence["role"]) == (group["pair"], group["role"]), "paired witness role"
    else:
        assert profile == KIND
    name,source = ("case-0","run-0") if family=="affine" else ("case","run")
    binary = install/"bin"/f'fv{case["schema_version"]}d'
    with TemporaryDirectory() as temp, tarfile.open(path,"r:gz") as archive:
        target = Path(temp)
        config,native,batch,status = [target/n for n in ("case.json","f9-trace.json",
                                                       "f9-expanded-batch.json","status.json")]
        extract_one(archive,name+".json",config,64*1024**2)
        refusal = None
        if family in REFUSAL_FAMILIES:
            from check_f9_installed import ROOT
            from f9_refusal_witness import check_positive_data, expected_negative, registry, role_binding
            refusal = registry(ROOT)[group["pair"]]
            if group["role"] == "negative":
                executable = binary_digest(binary,executable_identity(binary))
                expected = expected_negative(refusal, executable)
                extract_one(archive,"negative-status.json",status,1024**2)
                assert config.read_bytes()==canonical(case) and digest_path(config)==expected["case_sha256"]
                assert json.loads(status.read_bytes())==expected
                binding = role_binding(refusal, "negative")
                assert evidence==({"selectors":keys, "pair":group["pair"], "role":"negative",
                                  "case_sha256":expected["case_sha256"], "executable_sha256":executable,
                                  "negative_status_sha256":digest_path(status)} | binding)
                assert not any(member.name == source+"/f9-trace.json" for member in archive.getmembers())
                return {"selectors":group["selectors"], "controls":["mean-over-budget"] if binding else []}
        extract_one(archive,source+"/f9-trace.json",native,64*1024**2+1)
        if companion is not None:
            saved = target/"companion.json"
            expected_name = "companion-0.json" if family=="affine" else "companion.json"
            extract_one(archive,expected_name,saved,64*1024**2)
            assert saved.read_bytes()==canonical(companion)
        assert config.read_bytes()==canonical(case)
        assert digest_path(config)==evidence["case_sha256"], "case digest differs from the issued receipt"
        executable_sha256=binary_digest(binary,executable_identity(binary))
        assert executable_sha256==evidence["executable_sha256"]
        native_trace = json.loads(native.read_bytes())
        assert native_trace["kind"] == profile, "native report profile differs from assignment"
        assert native_trace["trace_sha256"]==evidence["trace_sha256"]
        if profile == KIND:
            extract_one(archive,name+"-batch/f9-expanded-batch.json",batch,384*1024**2)
            extract_one(archive,name+"-batch/f9-expanded-batch-status.json",status,1024**2)
            assert digest_path(status)==evidence["batch_status_sha256"]
            assert digest_path(batch)==evidence["batch_file_sha256"]
            command = json.loads(status.read_bytes())
            assert Path(command["batch"]).name==batch.name
            assert command["batch_sha256"]==evidence["batch_sha256"]
            full = checked_batch_steps(command | {"batch":str(batch)},native_trace,config,binary,batch,
                                       verified_executable=executable_sha256)
            run = native_trace["run"] | {"steps":full}
            replayed = native_trace | {"kind":"f9-stage-v1","run":run,"trace_sha256":digest(run)}
        else:
            assert profile == "f9-stage-v1"
            extract_one(archive, name+"-replay.json", status, 1024**2)
            assert digest_path(status) == evidence["replay_status_sha256"]
            verdict = {"guarantee": False, "kind": profile, "level": "binary64-replay",
                       "schema_version": 1, "status": "verified"}
            assert json.loads(status.read_bytes()) == ordinary_replay_record(verdict, native_trace, digest_path(native))
            run = native_trace["run"]
            assert native_trace["trace_sha256"] == digest(run)
            assert run["case_sha256"] == evidence["case_sha256"]
            assert run["executable_sha256"] == executable_sha256
            replayed = native_trace
        if refusal:
            check_positive_data(refusal,case,run)
            if refusal["recipe"] == "plane-open-transverse-separated-mc":
                from f9_muscl_activity import has_muscl_slope
                assert any(has_muscl_slope(visit) for step in run["steps"] for visit in step["stages"]
                           if visit["kind"] == "forward")
        if family in MUSCL_FAMILIES:
            from check_f9_reconstruction_blend import check_trace
            from f9_muscl_activity import reject_inactive_companion
            assert check_trace(case, replayed) == 1
            check_activity(group["role"], case, replayed, keys, producer=producer)
            if group["role"] == "companion":
                reject_inactive_companion(case, replayed, keys, producer=producer)
                if producer:
                    assert "paired-inactive-transfer" in evidence["controls"]
            controls = STAGE_CONTROLS
            if profile == KIND:
                controls -= {"insufficient-stencil"}
            if group["role"] == "original":
                controls -= {"effective-slope"}
            assert controls <= set(evidence["controls"])
            if profile == "f9-stage-v1":
                from f9_nominal_campaign import short_stencil
                reduced, reason = short_stencil(case, keys[0].split(".")[1])
                payload = target/"short-stencil-result.json"
                extract_one(archive, payload.name, payload, 1024**2)
                stencil_refusal = json.loads(payload.read_bytes())
                assert stencil_refusal["status"] == "refused" and stencil_refusal["reason"] == reason
                assert (stencil_refusal["step"], stencil_refusal["fe_label"]) == (0, 0)
                assert stencil_refusal["executable_sha256"] == executable_sha256
                assert stencil_refusal["case_sha256"] == sha256(canonical(reduced)).hexdigest()
        if family=="affine":
            seen = set(variant_selectors(variant,companion,case,replayed,decoded))
        else:
            seen = set(executed_keys(case,replayed,decoded))
            if family=="affine-first-order":
                provider = validate_first_order_geometry(variant,companion,case,run,decoded)
                shape = "rectangle" if provider=="rectangular" else "sheared-quad"
                prefix = "indexed-copy-owner" if case["boundary_condition"]["kind"]=="copy-owner" else "indexed"
                seen = {variant+"|"+".".join((parts[0],f"{prefix}-{provider}",shape,*parts[3:]))
                        for parts in (key.split(".") for key in seen)}
            if producer:
                check_grading(case,run,producer)
                seen = {producer+"|"+key for key in seen}
        found = {key.rsplit(".",1)[0]+"."+profile for key in seen}
        assert set(evidence["realized_selectors"])==found
        assert set(group["selectors"]) <= found
        if family in PRODUCER_MUSCL_FAMILIES:
            assert found == set(group["validation_selectors"]), "producer pair omitted a realized branch"
        if refusal:
            assert found == set(keys), "nominal refusal witness omitted a required realized branch"
            return {"selectors":group["selectors"],
                    "controls":refusal_positive_controls(archive,target,case,run,keys,evidence,replayed)}
        return group["selectors"]


def check_producer_terminal(install, family, group, archive_path, error):
    from check_f9_installed import ROOT
    from f9_muscl_activity import producer_refusal, producer_registry

    name = "producer-muscl-refusal.json"
    with TemporaryDirectory() as folder, tarfile.open(archive_path, "r:gz") as archive:
        if not any(member.name == name for member in archive.getmembers()):
            assert not error.startswith(tuple(f"ValueError: case.json: exit {code}:" for code in (2, 3, 4))), (
                "native producer refusal is missing its role binding")
            return
        target = Path(folder)
        config, payload = target/"case.json", target/name
        extract_one(archive, config.name, config, 64*1024**2)
        extract_one(archive, payload.name, payload, 1024**2)
        case, _, _, _, _ = resolve_case(install, family, group)
        row = producer_registry(ROOT)[group["pair"]]
        assert config.read_bytes() == canonical(case)
        result = json.loads(payload.read_bytes())
        assert result == producer_refusal(case, row, group["role"], install/"bin/fv1d",
                                          result["exit_code"], result["stdout"])
        assert error.startswith(f'ValueError: case.json: exit {result["exit_code"]}: {result["stdout"]}')
        assert not any(member.name == "run/f9-trace.json" for member in archive.getmembers())


def verify_checkpoint(install, manifest, path):
    checkpoint = sealed(path/"checkpoint.json")
    assert checkpoint["manifest_sha256"]==manifest["sha256"]
    number = checkpoint["number"]
    assert isinstance(number,int) and number>=0
    expected = manifest["groups"][16*number:16*(number+1)]
    pairs = checkpoint["receipts"]
    assert expected and len(pairs)<=len(expected)
    received = {group for group,_ in pairs}
    assert pairs == sorted(pairs) and len(received) == len(pairs)
    assert received == {group["id"] for group in expected[:len(pairs)]}
    assigned = {group["id"]:group for group in expected}
    committed, terminal = {}, set()
    for group,receipt_hash in pairs:
        record_path,archive_path = path/f"{group}.json",path/f"{group}.tar.gz"
        assert digest_path(record_path)==receipt_hash
        record = sealed(record_path)
        assert (record["manifest_sha256"],record["group"])==(manifest["sha256"],group)
        assert digest_path(archive_path)==record["archive_sha256"]
        if record["status"]=="open":
            if manifest["family"] in PRODUCER_MUSCL_FAMILIES:
                check_producer_terminal(install, manifest["family"], assigned[group], archive_path, record["error"])
            terminal.add(group)
            continue
        assert (record["status"],record["phase"],record["command_exit"],record["native"],record["recipient"])==(
            "committed","recipient",0,"verified","checked")
        committed[group] = observed(install,manifest,assigned[group],record,archive_path)
    return committed, terminal
