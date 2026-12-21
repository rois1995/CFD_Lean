"""Check interruption immediately before and after the batch commit point."""

import argparse
import json
import os
from pathlib import Path
import resource
import signal
import subprocess
from time import monotonic, sleep

from check_f9_compact import checked_batch_steps
from check_f9_installed import canonical, digest_path, invoke


def pinned_case(install, target, dimension):
    geometry = "periodic-line" if dimension == 1 else "periodic-cartesian"
    base = install/"share/cfdlean/f9"/f"f9-first-order-{geometry}-legacy-fe-fixed-dt.json"
    assert base.is_file()
    case = json.loads(base.read_bytes())
    case["time"]["steps"] = 2
    case["evidence"] = {"kind":"f9-stage-compact-v1"}
    path = target/"publication-case.json"
    path.write_bytes(canonical(case))
    return path


def published_during_interruption(install, target, dimension):
    target.mkdir(parents=True)
    binary = install/"bin"/f"fv{dimension}d"
    case = pinned_case(install,target,dimension)
    parent = target/"compact"
    assert invoke(binary,target,case,"--output",parent)["status"]=="complete"
    export = target/"batch"
    export.mkdir()
    artifact = export/"f9-expanded-batch.json"
    previous_case = target/"previous.json"
    previous_config = json.loads(case.read_bytes())
    previous_config["time"] = {"integrator":"fe","policy":"fixed","steps":0,"cfl":1/256,"cfl_max":1/8}
    previous_case.write_bytes(canonical(previous_config))
    previous_parent = target/"previous"
    assert invoke(binary,target,previous_case,"--output",previous_parent)["status"]=="complete"
    previous_verdict = invoke(binary,target,previous_case,"--f9-verify",previous_parent,
                              "--f9-expand-all-steps","--output",export)
    previous_trace = json.loads((previous_parent/"f9-trace.json").read_bytes())
    assert checked_batch_steps(previous_verdict,previous_trace,previous_case,binary,artifact)==[]
    previous = digest_path(artifact)
    args = [binary,"--case",case,"--f9-verify",parent,"--f9-expand-all-steps","--output",export]

    partial_limit = 512

    def stop_during_write():
        resource.setrlimit(resource.RLIMIT_FSIZE,(partial_limit,partial_limit))

    before = subprocess.Popen(args,cwd=target,stdout=subprocess.DEVNULL,stderr=subprocess.DEVNULL,
                              preexec_fn=stop_during_write)
    try:
        assert before.wait(timeout=600)==-signal.SIGXFSZ
        partial = export/f".f9-expanded-batch-{before.pid}.json.part"
        assert partial.stat().st_size==partial_limit
        staged_digest = digest_path(partial)
        assert digest_path(artifact)==previous
    finally:
        if before.poll() is None:
            before.kill()
            before.wait()

    read_fd,write_fd = os.pipe()
    try:
        # Keep the actual driver blocked before it can flush the success response.
        os.set_blocking(write_fd,False)
        try:
            while True:
                os.write(write_fd,b"x"*4096)
        except BlockingIOError:
            pass
        try:
            while True:
                os.write(write_fd,b"x")
        except BlockingIOError:
            pass
        os.set_blocking(write_fd,True)
        after = subprocess.Popen(args,cwd=target,stdout=write_fd,stderr=subprocess.DEVNULL)
        try:
            deadline = monotonic()+600
            while digest_path(artifact)==previous:
                assert after.poll() is None and monotonic()<deadline
                sleep(.02)
            committed = digest_path(artifact)
            assert after.poll() is None
            after.kill()
            assert after.wait(timeout=10)<0
            assert digest_path(artifact)==committed
        finally:
            if after.poll() is None:
                after.kill()
                after.wait()
    finally:
        os.close(write_fd)
        os.close(read_fd)
    native = json.loads((parent/"f9-trace.json").read_bytes())
    try:
        checked_batch_steps({},native,case,binary,artifact)
    except AssertionError:
        pass
    else:
        raise AssertionError("an interrupted invocation provided batch evidence")
    verified = invoke(binary,target,case,"--f9-verify",parent,"--f9-expand-all-steps","--output",export)
    assert len(checked_batch_steps(verified,native,case,binary,artifact))==2
    assert digest_path(artifact)==committed
    (target/"publication-receipt.json").write_bytes(canonical({
        "prior_sha256":previous,"committed_sha256":committed,"before_exit":before.returncode,
        "after_exit":after.returncode,"staged_bytes":partial_limit,
        "staged_sha256":staged_digest,"accepted_only_after_replay":True}))


if __name__=="__main__":
    parser=argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--install",required=True,type=Path)
    parser.add_argument("--evidence",required=True,type=Path)
    args=parser.parse_args()
    for dimension in (1,2):
        published_during_interruption(args.install.resolve(),args.evidence.resolve()/f"{dimension}d",dimension)
