"""Build the native release targets and capture their exact qualification evidence."""

import argparse
import json
import os
from pathlib import Path
import platform
import re
import shutil
import subprocess
import sys
import tempfile

from qualified_release import (
    EULER_REVIEWS, F6_REVISION, FLAGS, FP3, FP3_PIN, HO64_PIN, MD64_ROUTES, MUSCL, TARGET, TOOLCHAIN, WENO,
    QualificationError, canonical_json, includes_euler_matrices, includes_f6, package_binaries, package_required_files,
    read_json, record_paths, require,
    sha256, source_metadata,
)


ROOT = Path(__file__).resolve().parents[1]
BENCH = ROOT / "benchmarks/ReviewCases"
FP3_SCOPE = "specifications/CONTRACTS-FP3-run-amendment-results.json"
HO64_SCOPE = "specifications/CONTRACTS-HO-BINARY64-results.json"
EXTRA_PROOF = (
    FP3_SCOPE,
    HO64_SCOPE,
    "specifications/CONTRACTS-FV-MULTIDIMENSIONAL-proposal.md",
    "specifications/CONTRACTS-FV-QUALIFIED-RELEASE-proposal.md",
    "specifications/CONTRACTS-FV-QUALIFIED-RELEASE-results.json",
    "reviews/CONTRACTS/FV-Qualified-Release-Contract-Freeze.md",
)


def run(*args, **kwargs):
    return subprocess.run(args, cwd=ROOT, check=True, **kwargs)


def output(*args):
    return run(*args, stdout=subprocess.PIPE, text=True).stdout.strip()


def git(*args):
    return output("git", *args)


def capture_stdout(destination, *args):
    with destination.open("wb") as stream:
        run(*args, stdout=stream)


def record_source(payload, version, tag):
    commit, tree = git("rev-parse", "HEAD", "HEAD^{tree}").splitlines()
    require(not git("status", "--porcelain", "--untracked-files=no"), "tracked sources must match HEAD")
    tag_object = None
    if tag is not None:
        ref = f"refs/tags/{tag}"
        require(tag == version and git("cat-file", "-t", ref) == "tag"
                and git("rev-parse", f"{ref}^{{commit}}") == commit, "build must use the exact annotated tag")
        require(commit in git("rev-list", "--first-parent", "refs/remotes/origin/main").splitlines(),
                "tag must be on the recorded main first-parent chain")
        tag_object = git("rev-parse", ref)
    data = {"commit": commit, "tree": tree, "version": version,
            "stage": "tagged" if tag else "draft", "tag": tag, "tag_object": tag_object}
    (payload / "metadata/source.json").write_bytes(canonical_json(data))
    return source_metadata(payload)


def build(payload, compiler, executable_directory, source):
    log = payload / "logs/build.log"
    binaries = package_binaries(source)
    targets = sorted(Path(name).name for name in binaries)
    try:
        with log.open("wb") as stream:
            run("lake", "-v", "build", "--wfail", *targets, stdout=stream, stderr=subprocess.STDOUT)
    except subprocess.CalledProcessError:
        print("\n".join(log.read_text(errors="replace").splitlines()[-60:]), file=sys.stderr)
        raise
    commands = log.read_text(errors="replace").splitlines()
    fp_commands = [line for line in commands if all(flag in line for flag in FLAGS)]
    links = [line for line in commands if f"{compiler} -o " in line and "/bin/fv1d " in line]
    require(fp_commands and links, "build log lacks the FP3 compile/link commands; use an empty build directory")
    (payload / "logs/compiler-commands.txt").write_text("\n".join(fp_commands) + "\n")
    (payload / "logs/linker-command.txt").write_text("\n".join(links) + "\n")
    shutil.copyfile(executable_directory / "fv1d.rsp", payload / "logs/fv1d-linker-arguments.rsp")
    for name in sorted(binaries):
        destination = payload / name
        shutil.copyfile(executable_directory / destination.name, destination)
        destination.chmod(0o755)


def capture_disassembly(payload):
    fv1d = payload / "bin/fv1d"
    mnemonic = re.compile(r"^\s*[0-9a-f]+:\s+([a-z][a-z0-9]*)", re.IGNORECASE)
    fused_instruction = re.compile(r"v?f(n?madd|n?msub)", re.IGNORECASE)
    fused_symbol = re.compile(r"<(__)?fma(f|l)?(@plt)?>")
    instructions = 0
    with subprocess.Popen(["objdump", "-d", "--no-show-raw-insn", fv1d], cwd=ROOT,
                          stdout=subprocess.PIPE, text=True) as process:
        assert process.stdout is not None
        for line in process.stdout:
            match = mnemonic.match(line)
            if match:
                instructions += 1
                if fused_instruction.match(match[1]) or fused_symbol.search(line):
                    process.kill()
                    raise QualificationError(f"FV1D fused arithmetic: {line.strip()}")
        require(process.wait() == 0 and instructions > 0, "could not disassemble fv1d")
    undefined = output("nm", "-D", "--undefined-only", fv1d)
    require(not re.search(r"(^|\s)(__)?fma(f|l)?(@[^\s]+)?$", undefined, re.MULTILINE),
            "fv1d imports a fused arithmetic function")
    (payload / "logs/disassembly.txt").write_text(
        output("objdump", "--version").splitlines()[0] + "\n"
        f"Disassembled instructions: {instructions}\nFused arithmetic and fma symbols: 0\n"
    )


def capture_native_replays(payload, source, toolchain):
    fv1d = payload / "bin/fv1d"
    commit = source["commit"]
    proof_revision = read_json(ROOT / FP3_SCOPE)["qualification"]["scientific_revision"]
    pin_map = read_json(ROOT / HO64_SCOPE)["native_qualification"]
    require(proof_revision == FP3_PIN and pin_map == dict.fromkeys(("muscl", "weno"), HO64_PIN),
            "repository scientific revision pins differ from the installed executable scope")
    for pin in (FP3_PIN, HO64_PIN):
        run("git", "merge-base", "--is-ancestor", pin, commit)
    print("Capturing FP3 native replay and floating-point environment", file=sys.stderr, flush=True)
    fp3_directory = payload / "replay/fp3"
    fp3_directory.mkdir(parents=True)
    capture_stdout(fp3_directory / "replay.json", sys.executable, BENCH / "fp3_run_native_replay.py",
                   fv1d, commit, proof_revision, toolchain)
    fp3 = read_json(fp3_directory / "replay.json")
    capture_stdout(fp3_directory / "arithmetic-controls.json", sys.executable,
                   BENCH / "fp3_arithmetic_controls.py", fp3_directory / "replay.json")
    (payload / "metadata/runtime-environment.json").write_bytes(canonical_json(fp3["environment_samples"]))
    exe_hash = sha256(fv1d)
    fp3_path = payload / record_paths(FP3, exe_hash)[0]
    fp3_path.parent.mkdir(parents=True)
    fp3_path.write_bytes((json.dumps(fp3["fixture_qualification"], sort_keys=True) + "\n").encode())
    require(sha256(fp3_path) == fp3["qualification_sha256"], "FP3 fixture bytes differ from the replay")

    print("Capturing HO64 native replays", file=sys.stderr, flush=True)
    ho_directory = payload / "replay/ho64"
    ho_directory.mkdir()
    ho_records = payload / "records/ho-binary64-qualified"
    capture_stdout(ho_directory / "replay.json", sys.executable, BENCH / "high_order_binary64_native_replay.py",
                   fv1d, toolchain, "--muscl-pin", pin_map["muscl"], "--weno-pin", pin_map["weno"],
                   "--qualification-output", ho_records)
    ho = read_json(ho_directory / "replay.json")
    for method in (MUSCL, WENO):
        record = payload / record_paths(method, exe_hash)[0]
        require(sha256(record) == ho["qualification_sha256"][method], f"{method}: exported record differs")

    replay_scripts = {"cartesian-burgers": "multidimensional_burgers_replay.py",
                      "euler-line": "multidimensional_euler_line_replay.py",
                      "euler-cartesian": "multidimensional_euler_cartesian_replay.py"}
    for route, (program, checker, _, _) in MD64_ROUTES.items():
        print(f"Capturing MD64 native replay {route}", file=sys.stderr, flush=True)
        run(sys.executable, BENCH / replay_scripts[route], payload / "bin" / program,
            payload / "bin" / checker, payload / "replay/md64" / route)


def capture(payload, version, tag, f6_workers=1):
    require(not payload.exists(), "capture output already exists")
    require(sys.platform == "linux" and platform.machine() == "x86_64" and sys.byteorder == "little",
            "qualification uses the reviewed Linux x86_64 little-endian runtime")
    require((ROOT / "lean-toolchain").read_text().strip() == TOOLCHAIN, "unexpected Lean toolchain")
    toolchain = Path(output("lean", "--print-prefix"))
    compiler = toolchain / "bin/clang"
    payload.parent.mkdir(parents=True, exist_ok=True)
    with tempfile.TemporaryDirectory(prefix=".qualified-capture-", dir=payload.parent) as temp:
        staging = Path(temp) / "payload"
        for name in ("bin", "metadata", "logs", "replay"):
            (staging / name).mkdir(parents=True, exist_ok=True)
        source = record_source(staging, version, tag)
        if includes_f6(source):
            version_file = ROOT / "VERSION"
            require(version_file.read_text().strip() == source["version"], "product VERSION does not match the capture")
            shutil.copyfile(version_file, staging / "metadata/product-version.txt")
        for item in ("lean-toolchain", "lake-manifest.json"):
            shutil.copyfile(ROOT / item, staging / "metadata" / item)
        environment = {"target": TARGET, "platform": platform.platform(), "lean": output("lean", "--version"),
                       "lake": output("lake", "--version"), "compiler": output(compiler, "--version"),
                       "compiler_sha256": sha256(compiler), "runtime_sha256": sha256(toolchain / "lib/lean/libleanrt.a"),
                       "python": platform.python_version(), "libc": platform.libc_ver(), "compiler_flags": FLAGS}
        (staging / "metadata/environment.json").write_bytes(canonical_json(environment))
        print("Building the native release executables", file=sys.stderr, flush=True)
        build(staging, compiler, ROOT / ".lake/build/bin", source)
        capture_stdout(staging / "metadata/dynamic-dependencies.txt", "ldd", staging / "bin/fv1d", staging / "bin/fv2d")
        capture_disassembly(staging)
        capture_native_replays(staging, source, toolchain)
        if includes_f6(source):
            run("git", "merge-base", "--is-ancestor", F6_REVISION, source["commit"])
            capture_stdout(staging / "logs/f6-installed-replays.log", sys.executable,
                           BENCH / "f6_qualified_capture.py", staging, "--workers", str(f6_workers))

        if includes_euler_matrices(source):
            for revision, _ in EULER_REVIEWS.values():
                run("git", "merge-base", "--is-ancestor", revision, source["commit"])
            sys.path.insert(0, str(BENCH))
            from euler_qualified_matrix import capture_certificates, check_qualification_refusals
            capture_certificates(staging, Path(temp) / "euler-receipts", f6_workers)

        proof = sorted(name.removeprefix("proof/") for name in package_required_files(source)
                       if name.startswith("proof/"))
        for name in (*proof, *EXTRA_PROOF):
            path = staging / "proof" / name
            path.parent.mkdir(parents=True, exist_ok=True)
            shutil.copyfile(ROOT / name, path)
        if includes_euler_matrices(source):
            check_qualification_refusals(staging)
        require(not git("status", "--porcelain", "--untracked-files=no"), "tracked sources changed during capture")
        require(git("rev-parse", "HEAD") == source["commit"], "source revision changed during capture")
        staging.rename(payload)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("payload", type=lambda path: Path(path).resolve())
    parser.add_argument("--version", required=True)
    parser.add_argument("--tag")
    parser.add_argument("--f6-workers", type=int, choices=(1, 2), default=1)
    args = parser.parse_args()
    os.environ.update({"LC_ALL": "C", "TZ": "UTC", "LEAN_NUM_THREADS": os.environ.get("LEAN_NUM_THREADS", "2")})
    try:
        capture(args.payload, args.version, args.tag, args.f6_workers)
    except (OSError, ValueError, KeyError, subprocess.CalledProcessError) as error:
        print(f"qualification capture refused: {error}", file=sys.stderr)
        return 1
    print(args.payload)
    return 0


if __name__ == "__main__":
    sys.exit(main())
