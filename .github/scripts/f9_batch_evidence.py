"""Rebind downloaded F9 batch receipts to the assigned native cases and visits."""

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
from f9_batch_plan import MUSCL_FAMILIES, digest as manifest_digest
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


def observed(install, manifest, group, receipt, path):
    family = manifest["family"]
    case,keys,variant,companion,producer = resolve_case(install,family,group)
    evidence = receipt["evidence"]
    profile = case["evidence"]["kind"]
    if family in MUSCL_FAMILIES:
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
        if family in MUSCL_FAMILIES:
            from check_f9_reconstruction_blend import check_trace
            assert check_trace(case, replayed) == 1
            check_activity(group["role"], case, replayed, keys)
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
                refusal = json.loads(payload.read_bytes())
                assert refusal["status"] == "refused" and refusal["reason"] == reason
                assert (refusal["step"], refusal["fe_label"]) == (0, 0)
                assert refusal["executable_sha256"] == executable_sha256
                assert refusal["case_sha256"] == sha256(canonical(reduced)).hexdigest()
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
        return group["selectors"]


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
            terminal.add(group)
            continue
        assert (record["status"],record["phase"],record["command_exit"],record["native"],record["recipient"])==(
            "committed","recipient",0,"verified","checked")
        committed[group] = observed(install,manifest,assigned[group],record,archive_path)
    return committed, terminal
