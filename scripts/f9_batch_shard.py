"""Write an immutable, independently recheckable checkpoint of installed F9 cases."""

from argparse import ArgumentParser
from hashlib import sha256
import json
from pathlib import Path
from tempfile import TemporaryDirectory
from time import time
import tarfile

from check_f9_installed import digest_path
from f9_batch_cases import execute
from f9_batch_plan import PRODUCER_MUSCL_FAMILIES, canonical, digest, initial, signed


def publish(path, value):
    pending = path.with_suffix(".pending")
    with pending.open("xb") as file:
        file.write(canonical(value)+b"\n")
    pending.replace(path)


def checkpoint(install, target, manifest, number, deadline):
    if number < 0:
        raise ValueError("checkpoint index must be nonnegative")
    groups = manifest["groups"][16*number:16*(number+1)]
    if not groups:
        raise ValueError("checkpoint outside the manifest")
    target.mkdir(parents=True)
    records = []
    envelope = target/"checkpoint.json"

    def publish_progress():
        publish(envelope,signed(dict(manifest_sha256=manifest["sha256"],number=number,receipts=sorted(records))))

    publish_progress()
    for group in groups:
        if time()+7200+300>deadline:
            break
        name = group["id"]
        archive = target/f"{name}.tar.gz"
        pending = archive.with_suffix(".pending")
        with TemporaryDirectory(dir=target) as folder:
            scratch = Path(folder)
            try:
                native = execute(install,scratch,manifest["family"],group)
                record = {"status":"committed","phase":"recipient","command_exit":0,
                          "native":"verified","recipient":"checked","evidence":native}
            except Exception as error:
                record = {"status":"open","phase":"case","error":f"{type(error).__name__}: {error}"}
            with tarfile.open(pending,"x:gz",compresslevel=3) as spool:
                for path in sorted(scratch.iterdir()):
                    spool.add(path,arcname=path.name)
        pending.replace(archive)
        record.update(manifest_sha256=manifest["sha256"],group=name,archive_sha256=digest_path(archive))
        path = target/f"{name}.json"
        publish(path,signed(record))
        records.append([name,digest_path(path)])
        publish_progress()
    return len(records)


PILOT_SELECTION_SHA256 = "38548c8fac971d54f613fa3537fd934a6408b8071bab7f6f5800d540307e4035"


def validate_manifest(root, pinned, selection=None):
    original = {key: value for key, value in pinned.items() if key != "sha256"}
    if pinned.get("sha256") != digest(original):
        raise ValueError("manifest digest mismatch")
    if selection is None and "parent" in pinned:
        return
    family = pinned["family"]
    regenerated = initial(root, pinned["base"], pinned["head"], pinned["tree"],
                          family, pinned["variant"], pinned["slot"])
    if selection is not None:
        from f9_muscl_activity import ROLES, producer_registry

        selection_bytes = selection.read_bytes()
        if family not in PRODUCER_MUSCL_FAMILIES or sha256(selection_bytes).hexdigest() != PILOT_SELECTION_SHA256:
            raise ValueError("producer pilot selection differs from the frozen pin")
        selected = {row["original_sha256"]: row for row in map(json.loads, selection_bytes.splitlines())}
        if len(pinned["groups"]) != 2:
            raise ValueError("producer pilot requires exactly two roles")
        pair = pinned["groups"][0]["pair"]
        tasks = [group for group in regenerated["groups"] if group["pair"] == pair]
        if [group["role"] for group in tasks] != list(ROLES) or tasks[0]["pair"] not in selected:
            raise ValueError("producer pilot pair differs from the frozen census")
        row = producer_registry(root)[tasks[0]["pair"]]
        if any(canonical(value) != canonical(row[key]) for key, value in selected[tasks[0]["pair"]].items() if key != "pilot_stratum"):
            raise ValueError("producer pilot pair differs from its frozen input")
        regenerated = signed({key: value for key, value in regenerated.items()
                              if key not in {"sha256", "groups"}} | {"groups": tasks})
    if canonical(regenerated) != canonical(pinned):
        raise ValueError("manifest differs from the native census")


def main(argv=None):
    parser = ArgumentParser(description=__doc__)
    parser.add_argument("--install", required=True, type=Path)
    parser.add_argument("--target", required=True, type=Path)
    parser.add_argument("--manifest", required=True, type=Path)
    parser.add_argument("--checkpoint", required=True, type=int)
    parser.add_argument("--deadline", required=True, type=float)
    parser.add_argument("--pilot-selection", type=Path)
    args = parser.parse_args(argv)
    pinned = json.loads(args.manifest.read_bytes())
    validate_manifest(Path(__file__).resolve().parents[1], pinned, args.pilot_selection)
    return checkpoint(args.install.resolve(), args.target.resolve(), pinned, args.checkpoint, args.deadline)


if __name__ == "__main__":
    main()
