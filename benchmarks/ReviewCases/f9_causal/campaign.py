"""Verify the frozen local causal cohorts using an isolated installed candidate."""

import argparse
from copy import deepcopy
from fractions import Fraction as Q
import hashlib
import json
from pathlib import Path
import resource
import signal
import subprocess
import traceback

from check_f9_installed import CAUSAL_CASES_PIN, causal_case_pins, digest_path
from criterion import Audit, discriminate
from generate import AMPLITUDES, METHODS, ORIGINS, canonical

FILE_LIMIT = 64*1024**2+1
COMMAND_TIMEOUT = 600
AUDIT_TIMEOUT = 600

def check_limits():
    line, = [line.split("::",1)[1] for line in Path("/proc/self/cgroup").read_text().splitlines()
             if line.startswith("0::")]
    path = Path("/sys/fs/cgroup") / line.lstrip("/")
    expected = {"memory.max":"4294967296","memory.swap.max":"0"}
    actual = {field:(path/field).read_text().strip() for field in expected}
    assert actual == expected
    return {"cgroup":line,**actual,"per_file_bytes":FILE_LIMIT,"command_seconds":COMMAND_TIMEOUT,
            "audit_seconds":AUDIT_TIMEOUT}

def limit_child():
    resource.setrlimit(resource.RLIMIT_FSIZE,(FILE_LIMIT,FILE_LIMIT))

def memory_events():
    path, = [line.split("::",1)[1] for line in Path("/proc/self/cgroup").read_text().splitlines()
             if line.startswith("0::")]
    kernel = Path("/sys/fs/cgroup") / path.lstrip("/")
    return dict((key,int(value)) for key,value in
                (line.split() for line in (kernel/"memory.events").read_text().splitlines()))

def parsed(path):
    if path.stat().st_size > FILE_LIMIT:
        raise ValueError(f"output file cap reached: {path.name}")
    data = json.loads(path.read_bytes())
    assert isinstance(data,dict)
    return data

def match_inputs(binary,case,binary_sha,case_sha):
    if digest_path(binary)!=binary_sha or digest_path(case)!=case_sha:
        raise ValueError("the installed executable or case differs from the admission pin")

def capture(binary,case,result,cwd,binary_sha,case_sha):
    assert not result.exists()
    for action, expected, opts in (
        ("capture","complete",("--output",result)),("replay","verified",("--f9-verify",result))
    ):
        stdout = result.with_suffix(f".{action}.stdout")
        stderr = result.with_suffix(f".{action}.stderr")
        match_inputs(binary,case,binary_sha,case_sha)
        events = memory_events()
        try:
            with stdout.open("xb") as out, stderr.open("xb") as err:
                proc = subprocess.run([binary,"--case",case,*opts],cwd=cwd,check=False,
                                      timeout=COMMAND_TIMEOUT,stdout=out,stderr=err,preexec_fn=limit_child)
            match_inputs(binary,case,binary_sha,case_sha)
            if proc.returncode < 0:
                killed = -proc.returncode
                oom = memory_events()["oom_kill"] > events["oom_kill"]
                status = "resources-exhausted" if killed==signal.SIGXFSZ or oom else "execution-signal"
                return None,{"status":status,"action":action,"signal":killed,"oom":oom}
            try:
                response = parsed(stdout)
            except (ValueError,AssertionError):
                return None,{"status":"malformed-native-response","action":action,"exit":proc.returncode}
        except subprocess.TimeoutExpired:
            return None,{"status":"resources-exhausted","action":action,"reason":"timeout"}
        if proc.returncode or response.get("status") != expected:
            reason = response.get("reason","")
            status = {3:"interval-inconclusive",4:"resources-exhausted"}.get(proc.returncode,"native-refusal")
            if reason.startswith(("$","invalid-json","invalid-f9-case")):
                status = "invalid-input"
            return None,{"status":status,"action":action,"exit":proc.returncode,"response":response}
    trace = parsed(result/"f9-trace.json")
    assert trace["run"]["case_sha256"] == case_sha
    assert trace["run"]["executable_sha256"] == binary_sha
    return trace,{"status":"verified","trace_sha256":trace["trace_sha256"],
                  "executable_sha256":binary_sha,"case_sha256":case_sha}

def reject_forged_accepted_budget(binary,case,result,trace,cwd):
    original = parsed(result/"f9-trace.json")
    assert original == trace
    changed = deepcopy(trace)
    accepted = changed["run"]["steps"][0]["stages"][0]["reconstruction_blend"]["cells"][0]
    accepted["budget_residual"]["upper"] = "1/1"
    changed["trace_sha256"] = hashlib.sha256(canonical(changed["run"])).hexdigest()
    native = result/"f9-trace.json"
    backup = result/"f9-trace.protected-original"
    native.rename(backup)
    try:
        native.write_bytes(canonical(changed))
        stdout = result.with_suffix(".mutated-replay.stdout")
        stderr = result.with_suffix(".mutated-replay.stderr")
        with stdout.open("xb") as out,stderr.open("xb") as err:
            proc = subprocess.run([binary,"--case",case,"--f9-verify",result],cwd=cwd,
                                  timeout=COMMAND_TIMEOUT,check=False,stdout=out,stderr=err,
                                  preexec_fn=limit_child)
        refusal = parsed(stdout)
        assert proc.returncode == 2 and refusal["reason"] == "f9-stage-ledger-mismatch"
        return {"exit":proc.returncode,"reason":refusal["reason"]}
    finally:
        backup.replace(native)

def save(path,data):
    staging = path.with_suffix(".pending")
    staging.write_bytes(canonical(data))
    staging.replace(path)

def acceptance(outcomes,gate):
    failures = any("audit-failure" in (row.get("status"),row.get("audit_status"))
                   for row in (*outcomes.values(),*gate.values()))
    uniform = [row for name,row in outcomes.items() if name.endswith("-uniform")]
    scientific = len(uniform)==4 and all(row.get("uniform_scientific_check") is True
                                        and row.get("audit_status")=="checked" for row in uniform)
    negatives = len(uniform)==4 and all(row.get("negative_replay")=={
        "exit":2,"reason":"f9-stage-ledger-mismatch"} for row in uniform)
    return {"qualified":scientific and negatives and not failures and any(row["qualifies"] for row in gate.values()),
            "mandatory_negatives":negatives,"mandatory_uniform_science":scientific}

def audit_limit(signum, frame):
    raise TimeoutError("independent local audit exceeded its fixed budget")


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("--install",required=True,type=Path)
    parser.add_argument("--evidence",required=True,type=Path)
    args = parser.parse_args()
    package,target = args.install.resolve(),args.evidence.resolve()
    binaries = {f"bin/fv{dim}d":digest_path(package/"bin"/f"fv{dim}d") for dim in (1,2)}
    inputs = {}
    fixtures = package/"share/cfdlean/f9"
    for name,sha in causal_case_pins().items():
        assert digest_path(fixtures/f"{name}.json")==sha
        inputs[name.removeprefix("f9-causal-")+".json"] = sha
    limits = check_limits()
    target.mkdir()
    signal.signal(signal.SIGALRM,audit_limit)
    (target/"effective-limits.json").write_bytes(canonical(limits | {"cases_sha256":digest_path(CAUSAL_CASES_PIN)}))
    outcomes = {Path(case).stem:{"status":"pending","case_sha256":sha} for case,sha in inputs.items()}
    strengths = [("pulse",a) for a in AMPLITUDES]
    gate = {f"{d}d-{m}-{kind}-{a.numerator}-of-{a.denominator}":{"status":"pending","qualifies":False}
            for d in (1,2) for m in METHODS for kind,a in strengths}
    save(target/"outcomes.json",outcomes)
    save(target/"gate.json",gate)
    for dimension in (1,2):
        binary = package/f"bin/fv{dimension}d"
        for method in METHODS:
            mode = f"{dimension}d-{method}"
            audits = {}
            rows = [(kind,Q(0),ORIGINS[0],kind) for kind in ("removed","uniform")]
            rows += [(kind,a,o,f"{kind}-{a.numerator}-of-{a.denominator}-{'initial' if o==ORIGINS[0] else 'moved'}")
                     for kind,a in strengths for o in ORIGINS]
            for control,a,o,label in rows:
                name = f"{mode}-{label}"
                case = fixtures/f"f9-causal-{name}.json"
                case_sha = inputs[f"{name}.json"]
                binary_sha = binaries[f"bin/fv{dimension}d"]
                outcome = {"status":"running","case_sha256":case_sha,"executable_sha256":binary_sha}
                outcomes[name] = outcome
                save(target/"outcomes.json",outcomes)
                try:
                    trace,native = capture(binary,case,target/name,target,binary_sha,case_sha)
                    outcome.update(native)
                    save(target/"outcomes.json",outcomes)
                    if trace is not None:
                        signal.alarm(AUDIT_TIMEOUT)
                        audits[label] = Audit(parsed(case),trace,control,a,o)
                        outcome.update(audits[label].staged())
                        outcome["audit_status"] = "checked"
                        signal.alarm(0)
                        if control == "uniform":
                            outcome["uniform_scientific_check"] = audits[label].uniform()
                            match_inputs(binary,case,binary_sha,case_sha)
                            outcome["negative_replay"] = reject_forged_accepted_budget(
                                binary,case,target/name,trace,target)
                            match_inputs(binary,case,binary_sha,case_sha)
                except subprocess.TimeoutExpired:
                    outcome.update(audit_status="resources-exhausted",action="mutated-replay")
                    audits.pop(label,None)
                except TimeoutError:
                    outcome.update(audit_status="resources-exhausted",action="independent-decoded-audit")
                    audits.pop(label,None)
                except Exception:
                    (target/f"{name}.audit.log").write_text(traceback.format_exc())
                    outcome.update(audit_status="audit-failure")
                    audits.pop(label,None)
                finally:
                    signal.alarm(0)
                outcomes[name] = outcome
                print(name,outcome["status"],outcome.get("audit_status"),flush=True)
                save(target/"outcomes.json",outcomes)
            for kind,a in strengths:
                names = [f"{kind}-{a.numerator}-of-{a.denominator}-{label}" for label in ("initial","moved")]
                cohort = (*names,"removed","uniform")
                key = f"{mode}-{kind}-{a.numerator}-of-{a.denominator}"
                if not all(name in audits for name in cohort):
                    gate[key] = {"status":"incomplete-cohort","qualifies":False}
                    continue
                try:
                    signal.alarm(AUDIT_TIMEOUT)
                    gate[key] = discriminate(*(audits[name] for name in cohort))
                except TimeoutError:
                    gate[key] = {"status":"resources-exhausted","action":"fixed-vector-audit","qualifies":False}
                except Exception:
                    (target/f"{key}.comparison.log").write_text(traceback.format_exc())
                    gate[key] = {"status":"audit-failure","qualifies":False}
                finally:
                    signal.alarm(0)
            save(target/"gate.json",gate)
    assert len(outcomes)==len(inputs)==16 and len(gate)==4
    verdict = acceptance(outcomes,gate)
    save(target/"acceptance.json",verdict | {"case_outcomes":len(outcomes),"paired_outcomes":len(gate)})
    artifacts = {str(path.relative_to(target)):digest_path(path) for path in sorted(target.rglob("*"))
                 if path.is_file() and not path.is_symlink()}
    (target/"artifacts.json").write_bytes(canonical(artifacts))
    return 0 if verdict["qualified"] else 1



if __name__ == '__main__':
    if not __debug__:
        raise SystemExit('F9 requires Python assertions')
    raise SystemExit(main())
