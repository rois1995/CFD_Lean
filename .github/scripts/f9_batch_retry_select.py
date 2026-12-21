"""Select the exact verified retry descendants assigned to this workflow slot."""

import json
from pathlib import Path
import sys

from f9_batch_plan import canonical, digest

if __name__=="__main__":
    report, target, base, head, tree, variant, slot, *families = sys.argv[1:]
    roots = list(Path(report).rglob("f9-batch-coverage.json"))
    assert len(roots)==1 and roots[0].stat().st_size>0
    destination = Path(target)
    for source in sorted(Path(report).rglob("f9-batch-retries/*.json")):
        data=json.loads(source.read_bytes())
        if data["family"] not in families or data["variant"]!=variant or data["slot"]!=int(slot):
            continue
        identity = data["sha256"]
        assert (data["base"],data["head"],data["tree"])==(base,head,tree)
        assert identity==source.stem==digest({key:value for key,value in data.items() if key!="sha256"})
        assert data["parent"]
        (destination/source.name).write_bytes(canonical(data)+b"\n")
