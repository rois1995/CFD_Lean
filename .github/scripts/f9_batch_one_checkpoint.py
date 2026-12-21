"""Recheck one downloaded checkpoint and return the committed group identities."""

import json
from pathlib import Path
import sys

from f9_batch_evidence import verify_checkpoint
from f9_batch_plan import canonical, digest

if __name__=="__main__":
    product, family, checkpoint = map(Path,sys.argv[1:])
    manifest=json.loads(family.read_bytes())
    original={key:value for key,value in manifest.items() if key!="sha256"}
    assert manifest["sha256"]==digest(original)
    covered,failed=verify_checkpoint(product,manifest,checkpoint)
    print(canonical(dict(committed=covered,terminal=sorted(failed))).decode())
