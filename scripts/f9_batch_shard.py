"""Write an immutable, independently recheckable checkpoint of installed F9 cases."""

from argparse import ArgumentParser
import json
from pathlib import Path
from subprocess import TimeoutExpired
from tempfile import TemporaryDirectory
from time import time
import tarfile

from check_f9_installed import digest_path
from f9_batch_cases import execute
from f9_batch_plan import canonical, digest, initial, signed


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
            except (AssertionError, KeyError, OSError, TimeoutExpired, ValueError) as error:
                record = {"status":"open","phase":"case","error":f"{type(error).__name__}: {error}"}
            with tarfile.open(pending,"x:gz",compresslevel=3) as spool:
                for path in sorted(scratch.iterdir()):
                    spool.add(path,arcname=path.name)
        pending.replace(archive)
        record.update(manifest_sha256=manifest["sha256"],group=name,archive_sha256=digest_path(archive))
        path = target/f"{name}.json"
        publish(path,signed(record))
        records.append([name,digest_path(path)])
    envelope = signed(dict(manifest_sha256=manifest["sha256"],number=number,
                           receipts=sorted(records)))
    publish(target/"checkpoint.json",envelope)
    return len(records)


if __name__=="__main__":
    parser=ArgumentParser(description=__doc__)
    parser.add_argument("--install",required=True,type=Path)
    parser.add_argument("--target",required=True,type=Path)
    parser.add_argument("--manifest",required=True,type=Path)
    parser.add_argument("--checkpoint",required=True,type=int)
    parser.add_argument("--deadline",required=True,type=float)
    args=parser.parse_args()
    pinned=json.loads(args.manifest.read_bytes())
    original={key:value for key,value in pinned.items() if key!="sha256"}
    if pinned.get("sha256")!=digest(original):
        raise SystemExit("manifest digest mismatch")
    if "parent" not in pinned:
        root=Path(__file__).resolve().parents[1]
        regenerated=initial(root,pinned["base"],pinned["head"],pinned["tree"],
                            pinned["family"],pinned["variant"],pinned["slot"])
        if canonical(regenerated)!=canonical(pinned):
            raise SystemExit("manifest differs from the native census")
    checkpoint(args.install.resolve(),args.target.resolve(),pinned,args.checkpoint,args.deadline)
