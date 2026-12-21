"""Rebind downloaded F9 batch receipts to the assigned native cases and visits."""

import json
from pathlib import Path
from tempfile import TemporaryDirectory
import tarfile

from check_f9_compact import KIND, checked_batch_steps, digest
from check_f9_installed import canonical, decoded, digest_path
from f9_affine_geometry import validate_first_order_geometry, variant_selectors
from f9_batch_cases import check_grading, resolve_case
from f9_batch_plan import digest as manifest_digest
from f9_executed_keys import executed_keys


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


def observed(install, manifest, group, receipt, path):
    family = manifest["family"]
    case,keys,variant,companion,producer = resolve_case(install,family,group)
    evidence = receipt["evidence"]
    name,source = ("case-0","run-0") if family=="affine" else ("case","run")
    binary = install/"bin"/f'fv{case["schema_version"]}d'
    with TemporaryDirectory() as temp, tarfile.open(path,"r:gz") as archive:
        target = Path(temp)
        config,native,batch,status = [target/n for n in ("case.json","f9-trace.json",
                                                       "f9-expanded-batch.json","status.json")]
        extract_one(archive,name+".json",config,64*1024**2)
        extract_one(archive,source+"/f9-trace.json",native,64*1024**2+1)
        extract_one(archive,name+"-batch/f9-expanded-batch.json",batch,384*1024**2)
        extract_one(archive,name+"-batch/f9-expanded-batch-status.json",status,1024**2)
        if companion is not None:
            saved = target/"companion.json"
            expected_name = "companion-0.json" if family=="affine" else "companion.json"
            extract_one(archive,expected_name,saved,64*1024**2)
            assert saved.read_bytes()==canonical(companion)
        assert config.read_bytes()==canonical(case)
        assert digest_path(config)==evidence["case_sha256"]
        assert digest_path(status)==evidence["batch_status_sha256"]
        assert digest_path(batch)==evidence["batch_file_sha256"]
        command = json.loads(status.read_bytes())
        assert Path(command["batch"]).name==batch.name
        assert command["batch_sha256"]==evidence["batch_sha256"]
        assert digest_path(binary)==evidence["executable_sha256"]
        native_trace = json.loads(native.read_bytes())
        assert native_trace["trace_sha256"]==evidence["trace_sha256"]
        full = checked_batch_steps(command | {"batch":str(batch)},native_trace,config,binary,batch)
        run = native_trace["run"] | {"steps":full}
        replayed = native_trace | {"kind":"f9-stage-v1","run":run,"trace_sha256":digest(run)}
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
        found = {key.rsplit(".",1)[0]+"."+KIND for key in seen}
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


def reconcile(install, manifest, archive_root):
    """Allow credit only from the verified root or an exact retry remainder."""
    from f9_batch_plan import retry

    attempted = set()

    def visit(assigned):
        identity = assigned["sha256"]
        if identity in attempted:
            raise ValueError(f"{identity}: repeated retry manifest")
        attempted.add(identity)
        folder = archive_root/identity
        if not folder.exists():
            return {}, set()
        original = {key:value for key,value in assigned.items() if key!="sha256"}
        assert canonical(sealed(folder/"manifest.json")) == canonical(original)
        committed,terminal,checkpoints = {},set(),set()
        for path in sorted(folder.glob("checkpoint-*")):
            number = path.name.removeprefix("checkpoint-")
            assert number.isascii() and number.isdecimal() and str(int(number))==number
            assert int(number)==sealed(path/"checkpoint.json")["number"]
            assert number not in checkpoints
            checkpoints.add(number)
            verified,failures = verify_checkpoint(install,assigned,path)
            assert not (committed.keys() | terminal) & (verified.keys() | failures)
            committed.update(verified)
            terminal.update(failures)
        for child in retry(assigned,set(committed),terminal):
            verified,failures = visit(child)
            assert not (committed.keys() | terminal) & (verified.keys() | failures)
            committed.update(verified)
            terminal.update(failures)
        return committed, terminal

    covered,failed = visit(manifest)
    remaining = [row["id"] for row in manifest["groups"] if row["id"] not in covered]
    assert failed <= set(remaining)
    return covered, remaining, attempted
