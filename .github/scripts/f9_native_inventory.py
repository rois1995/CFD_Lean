"""Reconcile native stage receipts with independently derived F9 selector obligations."""

import argparse
import hashlib
import json
import re
from pathlib import Path

from f9_baseline_inventory import classified, periodic_line_provider_gaps, periodic_line_provider_profiles, refusal_keys


def active_options(source):
    def choices(key):
        groups = re.findall(rf'choice \(scheme\.at "{key}"\) \[([^]]+)\]', source)
        if len(groups) != 1:
            raise ValueError(f"unrecognized F9 option declaration for {key}")
        return set(re.findall(r'"([^"]+)"', groups[0]))

    methods = source.split("private def methodOf ", 1)[1].split("\ndef stageTableau ", 1)[0]
    profiles = source.split("def StageProfile.evidence ", 1)[1].split("\ndef StageProfile.diskLimit ", 1)[0]
    return {"flux": choices("flux"), "correction": choices("correction") | {"legacy"},
            "tableau": set(re.findall(r'^  \| "([^"]+)" => pure', methods, re.M)),
            "evidence": set(re.findall(r'^  \| .* => "(f9-[^"]+)"$', profiles, re.M))}


def check_active_options(source, expected):
    options = active_options(source)
    for axis, column in (("flux", 4), ("correction", 7), ("tableau", 9)):
        frozen = {key.split(".")[column] for key in expected}
        if options[axis] != frozen:
            raise ValueError(f"installed F9 option perimeter differs on {axis}: {sorted(options[axis] ^ frozen)}")
    if options["evidence"] != {"f9-stage-v1", "f9-spatial-v1", "f9-stage-compact-v1"}:
        raise ValueError("the active F9 evidence profiles require a fresh route audit")


def selected_candidate_paths(receipts):
    for subdir in sorted(receipts.glob("f9-*")):
        path = subdir / "receipt.json"
        if not path.is_file():
            raise ValueError(f"{subdir.name}: missing installed selection receipt")
        yield path


def check_trace(receipt_path, receipt, product, executables):
    from check_f9_installed import canonical, decoded, digest_path
    from f9_executed_keys import executed_keys

    name = receipt["case"]
    case_path = product / "share/cfdlean/f9" / (name + ".json")
    case = json.loads(case_path.read_bytes())
    trace_path = receipt_path.parent / "run/f9-trace.json"
    trace = json.loads(trace_path.read_bytes())
    if trace.get("kind") == "f9-refusal-evidence-v1":
        raise ValueError(f"{receipt_path}: refusal evidence cannot supply selector credit")
    bound = trace["run"]
    for field, digest in (("case_sha256", digest_path(case_path)),
                          ("executable_sha256", executables[case["schema_version"]])):
        if receipt[field] != bound[field] or bound[field] != digest:
            raise ValueError(f"{receipt_path}: {field} does not match the trace and installation")
    payload_sha = hashlib.sha256(canonical(bound)).hexdigest()
    if trace["trace_sha256"] != payload_sha or receipt["trace_sha256"] not in (payload_sha, digest_path(trace_path)):
        raise ValueError(f"{receipt_path}: selector evidence does not bind the trace")
    if receipt["executed_selectors"] != executed_keys(case, trace, decoded):
        raise ValueError(f"{receipt_path}: reported selectors differ from verified trace visits")


def native_coverage(receipts, product=None):
    executables = {}
    if product is not None:
        for dimension in (1, 2):
            with (product / "bin" / f"fv{dimension}d").open("rb") as binary:
                executables[dimension] = hashlib.file_digest(binary, "sha256").hexdigest()
    keys = {}
    for path in selected_candidate_paths(receipts):
        receipt = json.loads(path.read_bytes())
        if receipt["case"] != path.parent.name:
            raise ValueError(f"{path}: receipt identifies the wrong case")
        observed = receipt["executed_selectors"]
        if not observed or len(set(observed)) != len(observed):
            raise ValueError(f"{path}: empty or repeated observed selectors")
        for field in ("case_sha256", "executable_sha256", "trace_sha256"):
            digest = receipt[field]
            if len(digest) != 64 or any(c not in "0123456789abcdef" for c in digest):
                raise ValueError(f"{path}: malformed {field}")
        if product is not None:
            check_trace(path, receipt, product, executables)
        controls = receipt.get("checked_controls", [])
        if not isinstance(controls,list) or any(not isinstance(control,str) for control in controls):
            raise ValueError(f"{path}: invalid list of checked control IDs")
        for key in observed:
            keys.setdefault(key,set()).update(controls)
    if not keys:
        raise ValueError("no installed F9 selector receipts")
    return keys


def native_keys(receipts, product=None):
    return set(native_coverage(receipts, product))


def line_provider_coverage(root, receipts, install):
    from check_f9_installed import canonical, digest_path
    from check_f9_periodic_reconstruction import INVALID_GRADING, inspect_line_provider, line_provider_cases

    paths = install/"share/cfdlean/f9"
    directory = receipts/"periodic-line-providers"
    declared = {key: config for key,config in line_provider_cases(paths)}
    record = json.loads((directory/"producer-receipts.json").read_bytes())
    executable = digest_path(install/"bin/fv1d")
    negatives = json.loads((directory/"producer-controls.json").read_bytes())
    assert negatives["executable_sha256"] == executable
    profiles = periodic_line_provider_profiles(root)
    assert set(negatives["controls"]) == {
        f"{kind}.{profile}" for kind in INVALID_GRADING.keys() | {"cross-provider"} for profile in profiles}
    for control, row in negatives["controls"].items():
        kind, profile = control.split(".",1)
        if kind == "cross-provider":
            path = paths/f"f9-line-provider-periodic-line-equal-widths.map.first-order.{profile}.json"
            reason = "case-mismatch"
        else:
            grading, reason = INVALID_GRADING[kind]
            path = directory/f"invalid-{control}.json"
            config = json.loads(path.read_bytes())
            assert config["mesh"]["grading"] == grading and config["evidence"]["kind"] == profile
        assert row["case_sha256"] == digest_path(path)
        assert row["result"]["exit"] == 2 and row["result"]["status"] == "refused"
        assert row["result"]["reason"].startswith(reason)
    observed = set()
    for key, row in record.items():
        config = declared[key]
        case = paths/f"f9-line-provider-{key}.json"
        assert case.read_bytes() == canonical(config)
        trace = json.loads((directory/key/"f9-trace.json").read_bytes())
        assert (row["capture"]["exit"],row["capture"]["status"],
                row["replay"]["exit"],row["replay"]["status"]) == (0,"complete",0,"verified")
        for field, value in (("case_sha256",digest_path(case)),("executable_sha256",executable)):
            assert row[field] == trace["run"][field] == value
        profile = config["evidence"]["kind"]
        assert row["capture"]["kind"] == row["replay"]["kind"] == profile
        ordinary, expanded = None, None
        if profile == profiles[1]:
            base = key.rsplit(".",1)[0]+"."+profiles[0]
            ordinary = json.loads((directory/base/"f9-trace.json").read_bytes())
            expanded = json.loads((directory/key/"f9-expanded-step.json").read_bytes())
        assert all(row[field] == value for field,value in inspect_line_provider(key,config,trace,ordinary,expanded).items())
        observed.add(key)
    return periodic_line_provider_gaps(root,set(declared),observed)


def report(expected, observed):
    return {"required": len(expected), "observed": len(observed & expected),
            "missing": sorted(expected - observed), "unexpected": sorted(observed - expected)}


def missing_controls(expected, observed):
    return {key: sorted(expected[key] - observed[key])
            for key in sorted(expected.keys() & observed.keys()) if expected[key] - observed[key]}


def first_order_polygon_keys(keys):
    return {key for key in keys if ".rusanov.first-order." in key
            and key.split(".")[2] in {"triangle", "nonaffine-polygon", "mixed-polygon"}}


def supported_first_order_gaps(expected, observed):
    supported = {
        "bounded-1d", "bounded-1d-graded", "indexed-rectangular", "indexed-sheared",
        "indexed-copy-owner-rectangular", "indexed-copy-owner-sheared",
    }
    family = first_order_polygon_keys(expected) | {
        key for key in expected if ".rusanov.first-order." in key
        and (key.startswith("euler.periodic-") or key.split(".")[1] in supported)
    }
    return sorted(key for key in family if expected[key] - observed.get(key, set()))


def periodic_reconstruction_gaps(expected, observed):
    return sorted(key for key in expected if key.startswith("euler.periodic-")
                  and key.split(".")[5] != "first-order"
                  and {"realized-transfer", "stage-clock", "changed-trace-word", "mean-and-face-polynomial"}
                  - observed.get(key, set()))


def refusal_dimensions(key):
    family = key.split(".")[1]
    return {"historical-window-on-f9-path": {1}, "invalid-affine-chart": {2}}.get(family, {1, 2})


def compact_axes(key):
    fields = key.split(".")
    dimension = 1 if fields[2] == "segment" else 2
    return {(dimension, axis, fields[axis]) for axis in range(1, 11)}


def compact_coverage(expected, receipts, product):
    from check_f9_compact import KIND, compact_name, digest, projected_steps
    from check_f9_installed import decoded, digest_path
    from f9_executed_keys import executed_keys

    required = set().union(*(compact_axes(key) for key in expected))
    polygon_keys = first_order_polygon_keys(expected)
    verified_polygons = set()
    for dimension in (1, 2):
        required.add((dimension, "spelling", "invariant_domain"))
        for correction in ("plain", "epo", "blend"):
            required.add((dimension, "forward", correction))
        for method in ("ssprk2", "ssprk3"):
            for mode in ("epo", "other"):
                required.add((dimension, method, mode))
    observed = set()
    compact_root = receipts/"compact"
    published = product/"share/cfdlean/f9"
    binary = {d: digest_path(product/"bin"/f"fv{d}d") for d in (1, 2)}
    def observe_overlap(ordinary_case, compact_case, ordinary, compact, receipt=None):
        name = ordinary_case.stem
        config = json.loads(ordinary_case.read_bytes())
        dimension = config["schema_version"]
        if json.loads(compact_case.read_bytes()) != config | {"evidence": {"kind": KIND}}:
            raise ValueError(f"{name}: compact case changed the numerical input")
        run = ordinary["run"]
        if (ordinary["kind"] != "f9-stage-v1" or run["case_sha256"] != digest_path(ordinary_case)
                or ordinary["trace_sha256"] != digest(run)
                or run["executable_sha256"] != binary[dimension]):
            raise ValueError(f"{name}: ordinary overlap identity mismatch")
        body = run | {"steps": projected_steps(run), "case_sha256": digest_path(compact_case)}
        if compact != ordinary | {"kind": KIND, "run": body, "trace_sha256": digest(body)}:
            raise ValueError(f"{name}: ordinary and compact overlap mismatch")
        keys = executed_keys(config, ordinary, decoded)
        if set(keys) - expected or (receipt is not None and receipt["executed_selectors"] != keys):
            raise ValueError(f"{name}: compact overlap has an unrecognized ordinary selector")
        observed.update(set().union(*(compact_axes(key) for key in keys)))
        if first_order_polygon_keys(keys) and receipt is not None and "capture" in receipt:
            if (receipt["capture"]["exit"], receipt["capture"]["status"],
                receipt["replay"]["exit"], receipt["replay"]["status"]) != (0, "complete", 0, "verified"):
                raise ValueError(f"{name}: no successful compact polygon execution receipt")
            verified_polygons.update(first_order_polygon_keys(keys))
        if "invariant_domain" in config["scheme"]:
            observed.add((dimension, "spelling", "invariant_domain"))
        method = config["time"]["integrator"]
        for step in run["steps"]:
            for visit in step["stages"]:
                if visit["kind"] == "forward":
                    mode = "epo" if "epo_stage_checks" in visit else "blend" if "face_blend_checks" in visit else "plain"
                    observed.add((dimension, "forward", mode))
                else:
                    mode = "epo" if "epo_stage_checks" in visit else "other"
                    observed.add((dimension, method, mode))

    for directory in sorted(compact_root.glob("f9-*")):
        name = directory.name
        observe_overlap(
            published/f"{name}.json", published/f"{compact_name(name)}.json",
            json.loads((directory/"ordinary/f9-trace.json").read_bytes()),
            json.loads((directory/"compact/f9-trace.json").read_bytes()),
            json.loads((directory/"receipt.json").read_bytes()),
        )

    # The regime producer already captures and verifies both profiles on the same input.
    regimes = receipts/"reconstruction-blend"/"regimes"
    records = json.loads((regimes/"receipt.json").read_bytes())
    for geometry in ("bounded-1d", "indexed-rectangular"):
        prefix = f"regime.{geometry}.subsonic-inflow.supersonic-inflow"
        ordinary_name, compact_case_name = f"{prefix}.f9-stage-v1", f"{prefix}.{KIND}"
        ordinary, compact = (
            json.loads((regimes/name/"f9-trace.json").read_bytes())
            for name in (ordinary_name, compact_case_name)
        )
        for name, trace in ((ordinary_name, ordinary), (compact_case_name, compact)):
            binding = {"trace_sha256": trace["trace_sha256"]}
            binding.update({field: trace["run"][field] for field in ("case_sha256", "executable_sha256")})
            if any(records[name][field] != value for field, value in binding.items()):
                raise ValueError(f"{name}: compact overlap regime receipt identity mismatch")
        observe_overlap(published/f"{ordinary_name}.json", published/f"{compact_case_name}.json",
                        ordinary, compact)

    return sorted(required - observed, key=str) + sorted(polygon_keys - verified_polygons)


def check_polygon_receipts(receipts, product):
    from check_f9_installed import digest_path

    root = receipts/"polygon-controls"
    outcomes = json.loads((root/"receipt.json").read_bytes())
    execut = digest_path(product/"bin/fv2d")
    refused = {
        "nested": "invalid-boundary-cell",
        "cross-cell-edge": "invalid-boundary-cell",
        "wrong-physical-centre": "boundary-orientation-mismatch",
        "incomplete-over-old-record-cap": "incomplete-boundary-incidences",
        "wrong-normal": "boundary-orientation-mismatch",
        "reversed-owner-neighbour": "boundary-orientation-mismatch",
        "clockwise-cell": "invalid-boundary-cell",
        "repeated-vertex": "invalid-boundary-cell",
        "wrong-volume": "invalid-boundary-cell",
        "open-cycle": "incomplete-boundary-incidences",
        "duplicate-occurrence": "duplicate-boundary-incidence",
        "misnamed-invalid-geometry": "boundary-orientation-mismatch",
        "self-crossing-cell": "invalid-boundary-cell",
        "coincident-area-vectors": "ambiguous-polygon-incidence",
        "unsplit-t-junction": "boundary-orientation-mismatch",
        "bad-limiter": "$.scheme.limiter: limiter is only used with muscl reconstruction",
        "bad-limiter-trapezoid": "$.scheme.limiter: limiter is only used with muscl reconstruction",
        "bad-correction": "first-order-correction",
        "bad-correction-trapezoid": "first-order-correction",
    }
    admitted = ("correct-physical-centre", "canonical-quad-projection", "cyclic-quad-projection",
                "misnamed-valid-triangle", "per-cell-256", "total-4096")
    for profile in ("f9-stage-v1", "f9-stage-compact-v1"):
        required = {f"{name}-{profile}": (2, "refused", reason) for name, reason in refused.items()}
        for name in admitted:
            required[f"{name}-{profile}"] = (0, "complete", None)
            required[f"{name}-{profile}-replay"] = (0, "verified", None)
        for name in ("nonaffine", "mixed", "cyclic-quad", "quarter-turn-quad"):
            required[f"predecessor-{name}-{profile}"] = (0, "complete", None)
            required[f"predecessor-{name}-{profile}-replay"] = (0, "verified", None)
        required[f"predecessor-coincident-boundary-vectors-{profile}"] = (2, "refused", "ambiguous-polygon-incidence")
        required[f"total-4097-{profile}"] = (4, "resource-exhausted", "polygon-geometry-scope")
        required[f"geometry-bytes-{profile}-0"] = (4, "resource-exhausted", "polygon-geometry-scope")
        required[f"geometry-bytes-{profile}-1"] = (4, "resource-exhausted", "report-limit")
        for key, expected in required.items():
            row = outcomes[key]
            result = row["result"]
            kind = "f9-stage-v1" if key == f"geometry-bytes-{profile}-1" else profile
            if (row["exit"], result["status"], result.get("reason")) != expected or (
                result["kind"] != kind or row["executable_sha256"] != execut):
                raise ValueError(f"{key}: wrong installed polygon geometry control")
        mutations = outcomes[f"edge-mutations-{profile}"]
        groups = {"interior", "boundary"} if profile == "f9-stage-v1" else {"visit-digest"}
        if mutations["executable_sha256"] != execut or set(mutations["refusals"]) != groups or any(
            row["reason"] != "f9-stage-ledger-mismatch" or row["exit"] != 2 or row["kind"] != profile
            for row in mutations["refusals"].values()
        ):
            raise ValueError(f"{profile}: wrong polygon trace mutation evidence")

    parity = json.loads((root/"historical-parity/receipt.json").read_bytes())
    names = {f"{shape}-{schedule}" for shape in ("tagged-triangle","triangular","nonaffine","mixed")
             for schedule in ("fixed-dt","cfl-fixed-steps","cfl-fixed-final","cfl-adaptive-final")}
    if set(parity) != names or any(
        row["executable_sha256"] != execut or not all(row[key] for key in
            ("same_state_words","same_clock_words","same_recorded_cfl"))
        for row in parity.values()
    ):
        raise ValueError("Missing or unequal historical polygon schedule parity")


def observed_affine_open(receipts, product):
    from itertools import product as combinations
    from check_f9_installed import canonical, decoded, digest_path
    from f9_affine_geometry import variant_selectors

    target = receipts/"affine-open"
    supplied = {row["case"]: row for row in json.loads((target/"receipt.json").read_bytes())}
    root = product/"share/cfdlean/f9"
    binary = digest_path(product/"bin/fv2d")
    declared, verified = set(), set()
    for regime, method, correction, profile in combinations(
        ("subsonic","supersonic"),("muscl","weno-js5"),("check","epo","blend"),
        ("f9-stage-v1","f9-stage-compact-v1"),
    ):
        suffix = "-".join((regime,method,correction,profile))
        name = f"oblique-contact-{suffix}.json"
        companion_name = f"mapped-canonical-{suffix}.json"
        row = supplied.pop(name)
        case, companion = root/name, root/companion_name
        run = target/case.stem
        trace = json.loads((run/"f9-trace.json").read_bytes())
        payload = trace["run"]
        assert trace["kind"] == row["profile"] == profile
        assert row["companion"] == companion_name and row["companion_sha256"] == digest_path(companion)
        assert binary == payload["executable_sha256"] == row["executable_sha256"]
        assert row["case_sha256"] == payload["case_sha256"] == digest_path(case)
        assert sha256_json(canonical, payload) == row["trace_sha256"] == trace["trace_sha256"]
        if profile == "f9-stage-compact-v1":
            path = target/(case.stem+"-expanded")/"f9-expanded-step.json"
            expanded = json.loads(path.read_bytes())
            assert expanded["trace_sha256"] == trace["trace_sha256"]
            assert expanded["step_sha256"] == sha256_json(canonical, expanded["step"])
            trace = dict(trace, kind="f9-stage-v1",run=dict(payload,steps=[expanded["step"]]))
        selected = variant_selectors("rectangular.uniform.oblique.ordered",
                                     json.loads(companion.read_bytes()),json.loads(case.read_bytes()),trace,decoded)
        actual = {key.rsplit(".",1)[0]+"."+profile for key in selected}
        primary = {regime+"-inflow",regime+"-outflow","symmetry"}
        independently_required = {
            "rectangular.uniform.oblique.ordered|euler.indexed-rectangular.rectangle."
            f"{branch}.rusanov.{method}.{'vanleer' if method == 'muscl' else 'na'}."
            f"{correction}.endpoints.fe.fixed-dt.{profile}" for branch in primary
        }
        if not independently_required <= actual or set(row["selectors"]) != actual:
            raise ValueError(f"{name}: verified affine open selectors differ from the expected native visits")
        declared.update(row["selectors"])
        verified.update(actual)
    if supplied:
        raise ValueError(f"unrecognized affine-open records: {sorted(supplied)}")
    return declared, verified


def check_shard_artifact_digests(path, downloaded=None):
    from check_f9_installed import digest_path

    expected = json.loads(path.with_name("artifact-sha256.json").read_bytes())
    if (expected.keys() != {"coverage.jsonl","native-runs.tar.gz"}
            or expected["coverage.jsonl"] != digest_path(path)
            or re.fullmatch(r"[a-f0-9]{64}",expected["native-runs.tar.gz"]) is None):
        raise ValueError(f"{path}: shard artifact digest mismatch")
    if downloaded is not None:
        archive, = downloaded.rglob("native-runs.tar.gz")
        if digest_path(archive) != expected["native-runs.tar.gz"]:
            raise ValueError(f"{archive}: downloaded native archive differs from the shard receipt")


def check_batch_fingerprints(row, path):
    fields = ("batch_sha256","batch_file_sha256","batch_status_sha256")
    compact = any(key.endswith(".f9-stage-compact-v1") for key in row["selectors"])
    if compact:
        if not all(re.fullmatch(r"[a-f0-9]{64}",row.get(field,"")) for field in fields):
            raise ValueError(f"{path}: missing verified compact batch fingerprints")
    elif set(fields) & row.keys():
        raise ValueError(f"{path}: noncompact case claims compact batch evidence")


def observed_affine_shards(directory, product, *, batch_owns_compact=False):
    expected_revision = (product/"revision.txt").read_bytes()
    binary = hashlib.sha256((product/"bin/fv2d").read_bytes()).hexdigest()
    declared, checked = set(), set()
    seen = set()
    for path in sorted(directory.rglob("coverage.jsonl")):
        check_shard_artifact_digests(path)
        if (path.parent/"revision.txt").read_bytes()!=expected_revision:
            raise ValueError(f"{path}: affine shard came from a different installed candidate")
        with path.open() as file:
            for line in file:
                record = json.loads(line)
                config = tuple(record["configuration"])
                if batch_owns_compact and (config[7] == "f9-stage-compact-v1" or any(
                        key.endswith(".f9-stage-compact-v1") for key in record["declared"] + record["selectors"])):
                    raise ValueError(f"{path}: ordinary affine shard duplicated a compact assignment")
                if config in seen:
                    raise ValueError(f"{path}: duplicate affine shard case {config}")
                seen.add(config)
                declared.update(record["declared"])
                if not record["selectors"]:
                    continue
                if record["executable_sha256"]!=binary:
                    raise ValueError(f"{path}: affine replay used a different executable")
                for field in ("case_sha256","companion_sha256","trace_sha256"):
                    digest = record[field]
                    if len(digest)!=64 or any(c not in "0123456789abcdef" for c in digest):
                        raise ValueError(f"{path}: malformed {field}")
                check_batch_fingerprints(record,path)
                checked.update(record["selectors"])
    return declared,checked



def batch_outcomes(evidence, identity, manifests, description):
    if evidence["schema_version"] != 1 or tuple(evidence["candidate"]) != identity:
        raise ValueError(f"{description} coverage came from a different candidate")
    recorded = evidence["groups"]
    if set(recorded) != {manifest["sha256"] for manifest in manifests}:
        raise ValueError(f"{description} coverage omitted or added a root assignment")
    for manifest in manifests:
        status = recorded[manifest["sha256"]]
        groups = {group["id"] for group in manifest["groups"]}
        if set(status) != {"checked", "open", "terminal"} or not all(isinstance(ids, list) for ids in status.values()):
            raise ValueError(f"{description} group outcomes are invalid")
        classified = [group for ids in status.values() for group in ids]
        if len(classified) != len(set(classified)) or set(classified) != groups:
            raise ValueError(f"{description} coverage repeated, omitted or added a group")
        yield manifest["groups"], set(status["checked"])


def affine_batch_keys(evidence, identity, manifests):
    complete = True
    keys = set()
    for groups, checked in batch_outcomes(evidence, identity, manifests, "compact affine"):
        complete &= len(checked) == len(groups)
        for group in groups:
            if group["id"] not in checked:
                continue
            for key in group["selectors"]:
                if not key.endswith(".f9-stage-compact-v1") or key in keys:
                    raise ValueError("compact affine coverage repeated a selector or used the wrong profile")
                keys.add(key)
    return keys if complete else set()


def muscl_batch_keys(evidence, identity, manifests, *, unique_selectors=False):
    from f9_batch_plan import verified_pair_keys

    keys = set()
    for groups, checked in batch_outcomes(evidence, identity, manifests, "nominal MUSCL pair"):
        observed = verified_pair_keys(groups, checked, unique_selectors=unique_selectors)
        if unique_selectors and observed & keys:
            raise ValueError("producer MUSCL pair selector is credited more than once")
        keys.update(observed)
    return keys


def refusal_batch_controls(evidence, identity, manifests):
    from f9_batch_plan import verified_pair_keys
    from f9_refusal_witness import ROLES

    statuses = {key: {name: value for name, value in status.items() if name != "controls"}
                for key, status in evidence["groups"].items()}
    output = {}
    for manifest, (groups, checked) in zip(
            manifests, batch_outcomes(evidence | {"groups":statuses}, identity, manifests, "nominal refusal pair"),
            strict=True):
        controls = evidence["groups"][manifest["sha256"]]["controls"]
        if set(controls) != checked:
            raise ValueError("nominal refusal pair omitted or repeated checked role controls")
        keys = verified_pair_keys(groups, checked, ROLES, unique_selectors=True)
        negatives = {group["pair"]: group for group in groups if group["role"] == "negative"}
        for group in groups:
            if group["role"] != "positive" or not set(group["selectors"]) <= keys:
                continue
            negative = negatives[group["pair"]]
            expected_negative = ["mean-over-budget"] if "mean_budget_diagnosis_sha256" in negative else []
            positive_controls = set(controls[group["id"]])
            if controls[negative["id"]] != expected_negative or positive_controls.intersection(expected_negative):
                raise ValueError("nominal refusal witness guard lacks its independently verified negative role")
            if expected_negative and "active-radial-factor" not in positive_controls:
                raise ValueError("nominal EPO refusal witness omitted the active radial factor")
            for key in group["selectors"]:
                if key in output or not positive_controls:
                    raise ValueError("nominal refusal pair duplicated or omitted positive controls")
                output[key] = positive_controls.union(expected_negative)
    return output


def observed_nominal_shards(directory, product):
    from check_f9_installed import digest_path

    revision = (product/"revision.txt").read_bytes()
    executables = {d:digest_path(product/"bin"/f"fv{d}d") for d in (1,2)}
    declared, checked, indices = set(), {}, set()
    for path in sorted(directory.rglob("coverage.jsonl")):
        check_shard_artifact_digests(path)
        if (path.parent/"revision.txt").read_bytes() != revision:
            raise ValueError(f"{path}: nominal shard came from a different installed candidate")
        with path.open() as stream:
            for line in stream:
                row = json.loads(line)
                if row["index"] in indices:
                    raise ValueError(f"{path}: duplicate nominal case {row['index']}")
                indices.add(row["index"])
                declared.update(row["declared"])
                if not row["selectors"]:
                    continue
                if row["executable_sha256"] != executables[row["dimension"]]:
                    raise ValueError(f"{path}: nominal replay used a different executable")
                if sorted(set(row["selectors"])) != row["declared"]:
                    raise ValueError(f"{path}: nominal receipt selector mismatch")
                for field in ("case_sha256","trace_sha256"):
                    if re.fullmatch(r"[a-f0-9]{64}",row[field]) is None:
                        raise ValueError(f"{path}: malformed {field}")
                check_batch_fingerprints(row,path)
                for key in row["selectors"]:
                    checked.setdefault(key,set()).update(row["controls"])
    return declared,checked

def sha256_json(canonical, payload):
    return hashlib.sha256(canonical(payload)).hexdigest()


def check_reconstruction_special_receipts(receipts, product):
    from check_f9_installed import digest_path
    from f9_amendment_inventory import members, refusal_keys as new_refusals

    target = receipts/"reconstruction-blend"
    locations = ("located-refusals","mixed-gauss","grading","regimes","high-only-open")
    grouped = {kind:json.loads((target/kind/"receipt.json").read_bytes()) for kind in locations}
    keys = set(grouped["located-refusals"]) | set(grouped["mixed-gauss"])
    expected = set(new_refusals())
    assert len(expected)==34 and keys==expected
    expected_grading = {key for key in members() if key.startswith("grading.")}
    assert len(expected_grading)==28 and set(grouped["grading"])==expected_grading
    expected_regimes = {key for key in members() if key.startswith("regime.")}
    assert len(expected_regimes)==128 and set(grouped["regimes"])==expected_regimes
    expected_high = {key for key in members() if key.startswith("high-only.")}
    assert len(expected_high)==16 and set(grouped["high-only-open"])==expected_high
    for kind, data in grouped.items():
        for key,row in data.items():
            path = product/"share/cfdlean/f9"/f"{key}.json"
            case = json.loads(path.read_bytes())
            assert row["case_sha256"]==digest_path(path)
            assert row["executable_sha256"]==digest_path(product/"bin"/f"fv{case['schema_version']}d")
            if kind=="located-refusals":
                reason = row["reason"]
                assert reason["reason"]=="missing-inflow-data" and reason["node"]==0 and reason["external"]
                if ".fatal-after-recoverable." in key:
                    assert row["earlier"]["incidence"]==0 and row["earlier"]["reason"]=="stagnant-open"
                    assert reason["incidence"] > row["earlier"]["incidence"]
            elif kind=="mixed-gauss":
                assert row["reason"]=="illegal-fractional-regime"
                assert row["branch_low"]==["subsonic-outflow"]*3
                assert row["branch_high"]==["subsonic-inflow","subsonic-outflow","subsonic-outflow"]
            elif kind=="high-only-open":
                reason = key.split(".")[2]
                raw_case = path.with_stem(f"{key}-raw")
                assert digest_path(raw_case)==row["raw_case_sha256"]
                assert row["failure"] == {
                    "class":"high-unavailable","face":0,"label":0,"node":0,"patch":"west","reason":reason}
                assert row["raw_refusal"]["reason"]==reason and row["raw_refusal"]["external"]
                trace = json.loads((target/kind/key/"f9-trace.json").read_bytes())
                assert trace["run"]["case_sha256"]==row["case_sha256"]
                assert trace["run"]["executable_sha256"]==row["executable_sha256"]
                assert trace["trace_sha256"]==row["trace_sha256"]
    return set(grouped["grading"]) | set(grouped["regimes"]) | set(grouped["high-only-open"])


def summarize_amendment(report):
    return {family: {
        "profile_counts": value["profile_counts"],
        **{field: {"count":len(value.get(field, [])), "sample":value.get(field, [])[:16]}
           for field in ("coverage","checks","unexpected")},
    } for family,value in report.items()}


def main(argv=None):
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("root", type=Path)
    parser.add_argument("receipts", type=Path)
    parser.add_argument("--install", type=Path, required=True)
    parser.add_argument("--require-complete", action="store_true")
    parser.add_argument("--affine-shards",type=Path)
    parser.add_argument("--batch-affine-coverage",type=Path)
    parser.add_argument("--candidate-base")
    parser.add_argument("--nominal-shards",type=Path)
    parser.add_argument("--batch-muscl-coverage", type=Path)
    args = parser.parse_args(argv)
    catalog = args.root / "specifications/CONTRACTS-FV-EULER-HO-matrix.json"
    obligation = {row["id"]:set(row["controls"]) for row in classified(args.root, json.loads(catalog.read_bytes()))
                  if row["disposition"] == "adapter-missing"}
    source = args.root / "CFDLean/Exec/FV/Contracts/EulerHO/Options.lean"
    check_active_options(source.read_text(), obligation)
    observed = native_coverage(args.receipts, args.install)
    blend_declared = set()
    blend_verified = set()
    if args.nominal_shards is not None:
        declared_shards,verified_shards = observed_nominal_shards(args.nominal_shards,args.install)
        if args.batch_muscl_coverage is not None:
            from f9_batch_plan import NOMINAL_MUSCL_FAMILIES, PRODUCER_MUSCL_FAMILIES, REFUSAL_FAMILIES, SHARDS, initial
            from f9_muscl_activity import STAGE_CONTROLS

            if args.candidate_base is None:
                parser.error("--batch-muscl-coverage requires --candidate-base")
            _, _, head, tree = (args.install/"revision.txt").read_text().splitlines()
            identity = (args.candidate_base, head, tree)
            manifests = [initial(args.root, *identity, family, "", slot)
                         for family in NOMINAL_MUSCL_FAMILIES for slot in range(SHARDS[family])]
            producer_manifests = [initial(args.root, *identity, family, "", slot)
                                  for family in PRODUCER_MUSCL_FAMILIES for slot in range(SHARDS[family])]
            refusal_manifests = [initial(args.root, *identity, family, "", slot)
                                 for family in REFUSAL_FAMILIES for slot in range(SHARDS[family])]
            producer_expected = {key for manifest in producer_manifests
                                 for task in manifest["groups"] for key in task["selectors"]}
            producer_verified = set()
            paired = {key for manifest in manifests + refusal_manifests
                      for task in manifest["groups"] for key in task["selectors"]}
            if paired & declared_shards:
                raise ValueError("nominal shard duplicated a paired assignment")
            declared_shards.update(paired)
            if args.batch_muscl_coverage.exists():
                audited = json.loads(args.batch_muscl_coverage.read_bytes())
                old_roots = {manifest["sha256"] for manifest in manifests}
                new_roots = {manifest["sha256"] for manifest in refusal_manifests}
                producer_roots = {manifest["sha256"] for manifest in producer_manifests}
                if set(audited["groups"]) != old_roots | new_roots | producer_roots:
                    raise ValueError("pair audit omitted or added root assignments")
                activity = audited | {"groups":{key:audited["groups"][key] for key in old_roots}}
                producer = audited | {"groups":{key:audited["groups"][key] for key in producer_roots}}
                refusals = audited | {"groups":{key:audited["groups"][key] for key in new_roots}}
                verified_shards.update({key: STAGE_CONTROLS for key in muscl_batch_keys(activity, identity, manifests)})
                verified_shards.update(refusal_batch_controls(refusals, identity, refusal_manifests))
                producer_verified = muscl_batch_keys(producer, identity, producer_manifests, unique_selectors=True)
            producer_pairs = report(producer_expected, producer_verified)
        blend_declared = {key for key in declared_shards if ".blend-reconstruction." in key}
        blend_verified = {key for key in verified_shards if ".blend-reconstruction." in key}
        for key,controls in verified_shards.items():
            if key.endswith(".f9-stage-v1"):
                observed.setdefault(key,set()).update(controls)
    coverage = report(set(obligation), set(observed))
    if args.nominal_shards is not None and args.batch_muscl_coverage is not None:
        coverage["producer_muscl_pairs"] = producer_pairs
    coverage["periodic_line_provider_gaps"] = line_provider_coverage(args.root,args.receipts,args.install)
    coverage["missing_controls"] = missing_controls(obligation, observed)
    coverage["missing_supported_first_order"] = supported_first_order_gaps(obligation, observed)
    coverage["missing_periodic_reconstruction"] = periodic_reconstruction_gaps(obligation, observed)
    coverage["missing_compact_overlap"] = compact_coverage(set(obligation), args.receipts, args.install)
    check_polygon_receipts(args.receipts, args.install)
    all_refusals = {key for key, _, _ in refusal_keys(args.root)}
    refused_path = args.receipts / "selector-refusals/receipt.json"
    refused = json.loads(refused_path.read_bytes())["refused_selectors"]
    for key, records in refused.items():
        if {record["dimension"] for record in records} != refusal_dimensions(key):
            raise ValueError(f"{key}: refusal missing on an installed driver")
    coverage["refusals"] = report(all_refusals, set(refused))
    from f9_amendment_inventory import amendment_coverage
    affine_declared, affine_verified = observed_affine_open(args.receipts, args.install)
    if args.affine_shards is not None:
        declared_shards,verified_shards = observed_affine_shards(
            args.affine_shards, args.install, batch_owns_compact=args.batch_affine_coverage is not None)
        affine_declared.update(declared_shards)
        affine_verified.update(verified_shards)
    if args.batch_affine_coverage is not None:
        from f9_amendment_inventory import check_affine_compact_partition, variant_classes
        from f9_batch_plan import SHARDS, initial

        if args.candidate_base is None:
            parser.error("--batch-affine-coverage requires --candidate-base")
        check_affine_compact_partition(args.root)
        _, _, head, tree = (args.install/"revision.txt").read_text().splitlines()
        identity = (args.candidate_base, head, tree)
        manifests = [initial(args.root, *identity, "affine", variant, slot)
                     for _, variant in variant_classes() for slot in range(SHARDS["affine"])]
        if args.batch_affine_coverage.exists():
            batch = affine_batch_keys(json.loads(args.batch_affine_coverage.read_bytes()), identity, manifests)
            affine_declared.update(batch)
            affine_verified.update(batch)
    amendments = amendment_coverage(args.root, {"affine":affine_declared,"blend":blend_declared},
                                    {"affine":affine_verified,"blend":blend_verified})
    from f9_amendment_inventory import members
    observed_members = check_reconstruction_special_receipts(args.receipts,args.install)
    member_gap = sorted(set(members()) - observed_members)
    coverage["reconstruction_blend_members"] = {"missing":member_gap,"observed":len(observed_members)}
    coverage["amendments"] = summarize_amendment(amendments)
    amendments_pending = any(row.get("coverage") or row.get("checks") for row in amendments.values())
    amendments_unexpected = any(row["unexpected"] for row in amendments.values())
    print(json.dumps(coverage, indent=2, sort_keys=True))
    producer_pairs = coverage.get("producer_muscl_pairs", {"missing": [], "unexpected": []})
    unexpected = coverage["unexpected"] or coverage["refusals"]["unexpected"] or producer_pairs["unexpected"]
    missing = coverage["missing"] or coverage["missing_controls"]
    raise SystemExit(1 if unexpected or coverage["refusals"]["missing"] or coverage["periodic_line_provider_gaps"] or
                     coverage["missing_supported_first_order"] or coverage["missing_periodic_reconstruction"] or
                     coverage["missing_compact_overlap"] or
                     amendments_unexpected or
                     (args.require_complete and (missing or amendments_pending or member_gap or producer_pairs["missing"])) else 0)


if __name__ == "__main__":
    main()
