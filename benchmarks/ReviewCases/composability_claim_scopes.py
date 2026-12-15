"""Independently check the matrix's admitted proof scopes and their bindings."""

from copy import deepcopy

from contracts_manifest_replay import require

# Accepted bindings and their use in this census. This inventory is evaluated
# independently of the matrix predicates and of the driver's reported metadata.
# Each value gives the property, disposition and reviewed result-map entries.
SCOPED_CLAIMS = {
    "line-fo-balance": ("balance", "conditional-exact-real", {"C1": ["C1-BAL"]}),
    "periodic-grid-scalar-balance": ("balance", "conditional-exact-real", {"C1g": ["C1g-PER"]}),
    "indexed-boundary-balance": ("balance", "conditional-exact-real-boundary-balance", {"C1g": ["C1g-BAL"]}),
    "periodic-fo-rusanov-domain": ("invariant_domain", "conditional-exact-real",
                                   {"BLK": ["BLK-PATH", "BLK-INST", "BLK-RECOVER"]}),
    "line-uniform-euler-fo-domain": ("invariant_domain", "conditional-exact-real", {"C1": ["C1-E", "C1-SSP"]}),
    "periodic-cartesian-euler-fo-domain": ("invariant_domain", "conditional-exact-real",
                                          {"BLK": ["BLK-PATH", "BLK-INST", "BLK-RECOVER"]}),
    "periodic-line-hll-domain": ("invariant_domain", "conditional-exact-real",
                                 {"BLK-HLLX": ["BLK-HLLX-PATH", "BLK-HLLX-DRIVER"]}),
    "periodic-grid-hll-domain": ("invariant_domain", "conditional-exact-real",
                                 {"BLK-HLLX": ["BLK-HLLX-PATH", "BLK-HLLX-DRIVER"]}),
    "indexed-burgers-domain": ("invariant_domain", "conditional-exact-real",
                               {"BLK-HLLX": ["BLK-HLLX-PATH", "BLK-HLLX-DRIVER"]}),
    "indexed-euler-domain": ("invariant_domain", "conditional-exact-real", {"BLK": ["BLK-RECOVER"]}),
    "legacy-burgers-minmod": ("invariant_domain", "conditional-exact-real", {"C1b": ["C1b-TVD"]}),
    "legacy-euler-minmod": ("invariant_domain", "conditional-exact-real", {"C1b": ["C1b-TRACE", "C1b-E"]}),
    "guarded-burgers-muscl": ("invariant_domain", "conditional-exact-real",
                             {"BLK-HO": ["BLK-HO-MUSCL", "BLK-HO-FE", "BLK-HO-PATH"]}),
    "guarded-burgers-weno": ("invariant_domain", "conditional-exact-real",
                            {"BLK-HO": ["BLK-HO-WENO", "BLK-HO-FE", "BLK-HO-PATH"]}),
    "guarded-euler": ("invariant_domain", "conditional-exact-real", {"BLK-HO": ["BLK-HO-EULER", "BLK-HO-PATH"]}),
    "burgers-dyadic": ("machine", "checker-eligible", {"C2m": ["C2m-PATH", "C2m-INT", "C2m-RUN"]}),
    "burgers-shadow": ("machine", "checker-eligible", {"C2m": ["C2m-PATH", "C2m-SHADOW", "C2m-RUN"]}),
    "burgers-muscl-dyadic": ("machine", "checker-eligible", {"C2m": ["C2m-PATH", "C2m-INT", "C2m-RUN"]}),
    "euler-dyadic": ("machine", "checker-eligible", {"C2m": ["C2m-PATH", "C2m-INT", "C2m-RUN"]}),
    "fp3-ssprk3": ("machine", "qualified-build-required",
                   {"FP3": ["FP3-TRAJ"], "FP3-RUN": ["FP3-RUN-CAPTURE", "FP3-RUN-CHECK", "FP3-RUN-QUALIFY"]}),
}


def reference_scope(row):
    model, geometry, time, reconstruction, flux, domain, limiter = (
        row[axis] for axis in ("model", "geometry", "integrator", "reconstruction", "transfer", "domain", "limiter")
    )
    grid = geometry in {"cartesian", "sheared"}
    line = row["dimension"] == 1
    uniform = geometry == "line-uniform"
    first_order = reconstruction == "first-order"
    rusanov = flux == "rusanov"
    unguarded = domain == "absent"
    scalar = model == "burgers"
    fe = time == "fe"
    interval_tableau = time in {"fe", "ssprk3"}

    if geometry == "triangles":
        return {"indexed-boundary-balance", "indexed-burgers-domain" if scalar else "indexed-euler-domain"}
    if flux == "hll":
        return {"periodic-line-hll-domain" if line else "periodic-grid-hll-domain"}

    applicable = set()
    if first_order and rusanov:
        if uniform and fe:
            applicable.add("line-fo-balance")
        if scalar:
            applicable.add("periodic-fo-rusanov-domain")
        elif uniform:
            applicable.add("line-uniform-euler-fo-domain")
        elif grid:
            applicable.add("periodic-cartesian-euler-fo-domain")
    if grid and scalar and rusanov and unguarded and fe and reconstruction in {"first-order", "muscl"}:
        applicable.add("periodic-grid-scalar-balance")
    if line and unguarded and rusanov and reconstruction == "muscl" and limiter == "minmod" and fe:
        if scalar:
            applicable.add("legacy-burgers-minmod")
        elif uniform:
            applicable.add("legacy-euler-minmod")
    if not unguarded:
        applicable.add(("guarded-burgers-muscl" if domain == "check" else "guarded-burgers-weno")
                       if scalar else "guarded-euler")
    if uniform and unguarded and rusanov:
        if first_order and interval_tableau:
            applicable.update({"burgers-dyadic", "burgers-shadow"} if scalar else {"euler-dyadic"})
            if scalar and time == "ssprk3":
                applicable.add("fp3-ssprk3")
        if scalar and reconstruction == "muscl" and limiter != "barth-jespersen":
            applicable.add("burgers-muscl-dyadic")
    return applicable


def verify_scopes(matrix, admitted, classify):
    rules = {rule["id"]: rule for rule in matrix["guarantees"]}
    require(len(rules) == len(matrix["guarantees"]), "duplicate guarantee scope")
    for row in admitted:
        expected = reference_scope(row)
        actual = {name for names in classify(matrix, row).values() for name in names}
        require(expected == actual,
                f"{row}: missing applicable guarantees {expected - actual}; overstated guarantees {actual - expected}")
    require(rules.keys() == SCOPED_CLAIMS.keys(), "guarantee scope identifiers differ from the accepted crosswalk")
    for name, rule in rules.items():
        require((rule["property"], rule["grade"], rule["bindings"]) == SCOPED_CLAIMS[name],
                f"guarantee uses different accepted bindings or disposition: {name}")


def matrix_drift_controls(matrix, admitted, classify):
    missing = deepcopy(matrix)
    missing["guarantees"] = [rule for rule in missing["guarantees"] if rule["id"] != "indexed-boundary-balance"]
    overstated = deepcopy(matrix)
    inapplicable = next(rule for rule in overstated["guarantees"] if rule["id"] == "guarded-burgers-muscl")
    inapplicable["when"] = {"model": "burgers", "reconstruction": "muscl"}
    candidate = deepcopy(matrix)
    candidate["guarantees"][0]["bindings"] = {"C3": ["C3-UNIFORM"]}
    variants = {
        "removed-balance-guarantee": missing,
        "added-unlimited-muscl-domain": overstated,
        "candidate-promoted-to-accepted": candidate,
    }
    for label, variant in variants.items():
        try:
            verify_scopes(variant, admitted, classify)
        except ValueError:
            continue
        raise ValueError(f"{label} passed the independent matrix scope check")
    return list(variants)
