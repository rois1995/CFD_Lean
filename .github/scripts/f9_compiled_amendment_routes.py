"""Reconstruct the F9 amendment obligations directly from Lean provider bindings."""

from itertools import product
import re


FV = "CFDLean/Exec/FV/Contracts"


def strings(source, pattern):
    section, = re.findall(pattern, source, flags=re.MULTILINE)
    return tuple(re.findall(r'"([^"]+)"',section))


def clause_names(source,header,next_header):
    section = source.split(f"def {header}",1)[1].split(next_header,1)[0]
    return set(re.findall(r'^  \| .* => "([^"]+)"$',section,flags=re.MULTILINE))


def installed_axes(root):
    schema = (root/"CaseFile/Schema.lean").read_text()
    options = (root/FV/"EulerHO/Options.lean").read_text()
    execute = (root/FV/"EulerHO/PhysicalRun.lean").read_text()
    periodic = (root/FV/"EulerHO/PeriodicRun.lean").read_text()
    physical = (root/FV/"EulerBoundary/PhysicalCase.lean").read_text()
    boundary = (root/FV/"EulerBoundary/BoundaryExecution.lean").read_text()
    speed = (root/FV/"EulerFace/Prepared.lean").read_text()
    open_boundary = (root/FV/"EulerBoundary/Open.lean").read_text()

    required = (
        (options,"decodeTensorStageHeader"),
        (options,"first-order-correction"),
        (options,"decodeSchedule"),
        (options,"if profile != .spatial"),
        (execute,"prepareReconstructionBlendStage"),
        (execute,"PhysicalSites.indexedMidpoint"),
        (periodic,"periodicLineSamples"),
        (periodic,"periodicTensorRange"),
        (physical,"bounded-1d"),
        (physical,"indexed-2d"),
    )
    for source,token in required:
        if token not in source:
            raise ValueError(f"F9 amendment applicability changed at {token}")

    limiters = strings(schema,r'^def limiters : List String := \[([^\]]+)\]')
    orders = strings(schema,r'^\s*\| some \w+ => choice [^\n]+\.reconstruction" \[([^\]]+)\]')
    correction = clause_names(options,"Correction.name","structure Scheme")
    corrections = (correction-{"none"}) | {"legacy"}
    methods = set(re.findall(r'^  \| "([^"]+)" => pure \.\w+$',
                  options.split("private def methodOf",1)[1].split("def stageTableau",1)[0],re.M))
    speeds = clause_names(speed,"SpeedPolicy.name","structure Route") | {"legacy"}
    profiles = clause_names(options,"StageProfile.evidence","def StageProfile.diskLimit")
    if profiles != {"f9-stage-v1","f9-stage-compact-v1","f9-spatial-v1"}:
        raise ValueError("the wire profiles require a fresh provider audit")
    regimes = clause_names(open_boundary,"OpenData.name","def dotArea")
    resolved = clause_names(boundary,"ResolvedBoundary.name","def resolveBoundary")
    if "copy-owner" not in resolved:
        raise ValueError("indexed copy-owner branch is absent")
    active = (resolved-{"copy-owner"}) | regimes
    schedule_decoder = options.split("def decodeSchedule ",1)[1].split("inductive StageProfile",1)[0]
    time_decoder = schema.split("def decodeTime ",1)[1].split("def decode ",1)[0]
    fixed_dt = bool(re.search(r'json\.getObjVal\? "dt".*?return \(method, \.steps',schedule_decoder,re.S))
    if "decodeTime json" not in schedule_decoder:
        raise ValueError("the CFL scheduling route requires a fresh audit")
    policies = strings(time_decoder,r'choice \(o\.at "policy"\) \[([^\]]+)\]')
    stop_keys = strings(time_decoder,r'match o\.get\? ("final_time", o\.get\? "steps") with')
    fixed_steps_only = 'if policy != "fixed" then err (o.at "steps")' in time_decoder
    schedules = ({"fixed-dt"} if fixed_dt else set()) | {
        f"cfl-{policy}-{'final' if stop=='final_time' else stop}"
        for policy,stop in product(policies,stop_keys)
        if not (stop=="steps" and fixed_steps_only and policy!="fixed")
    }
    return orders, limiters, corrections, methods, speeds, active, schedules


def installed_rows(root):
    orders,limiters,corrections,methods,speeds,active,schedules = installed_axes(root)
    providers = {
        "periodic-line": ("segment",{"periodic"}),
        "periodic-line-equal-widths": ("segment",{"periodic"}),
        "periodic-line-graded": ("segment",{"periodic"}),
        "periodic-cartesian": ("rectangle",{"periodic"}),
        "periodic-sheared": ("sheared-quad",{"periodic"}),
        "bounded-1d": ("segment",active),
        "bounded-1d-graded": ("segment",active),
        "indexed-rectangular": ("rectangle",active),
        "indexed-sheared": ("sheared-quad",active),
        "indexed-copy-owner-rectangular": ("rectangle",{"copy-owner"}),
        "indexed-copy-owner-sheared": ("sheared-quad",{"copy-owner"}),
    }
    for geometry,(shape,branches) in providers.items():
        for branch,order,speed,method,schedule in product(branches,orders,speeds,methods,schedules):
            for limiter in limiters if order=="muscl" else ("na",):
                for correction in {"legacy"} if order=="first-order" else corrections:
                    yield ("euler",geometry,shape,branch,"rusanov",order,limiter,
                           correction,speed,method,schedule,"f9-stage-v1")
