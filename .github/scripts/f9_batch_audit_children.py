"""Reconstruct the only permitted retry children from rechecked parent receipts."""

import json
from pathlib import Path
import re
import sys

from f9_batch_indices import verified
from f9_batch_plan import canonical, retry


if __name__=="__main__":
    manifest_path,index_path,directory=map(Path,sys.argv[1:])
    manifest=json.loads(manifest_path.read_bytes())
    index=json.loads(index_path.read_bytes())
    identity=manifest["sha256"]
    assert index["manifest_sha256"]==identity
    receipts={}
    for entry in index["uploads"]:
        match=re.fullmatch(rf"f9-batch-{identity}-(\d+)-a\d+",entry["name"])
        assert match is not None
        number=int(match[1])
        assert receipts.setdefault(number,entry["result"])==entry["result"]
    checked,terminal=verified(manifest,receipts)
    children=retry(manifest,checked,terminal)
    for child in children:
        (directory/f"{child['sha256']}.json").write_bytes(canonical(child)+b"\n")
    print(canonical([child["sha256"] for child in children]).decode())
