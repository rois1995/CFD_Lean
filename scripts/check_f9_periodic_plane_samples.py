"""Recover periodic planar sample values from independent cell moment fits."""

from functools import lru_cache
from math import fsum, sqrt
import sys

from check_f9_installed import ROOT, TOL, check_samples, close, decoded
from check_f9_muscl_closure import limited_offsets, slope
from fv1d_reference import weno

sys.path.insert(0, str(ROOT/"benchmarks/ReviewCases"))
from multidimensional_shadow_oracle import derivative_gram, inverse_moments, nearby


NODES = (-sqrt(3/5)/2, 0, sqrt(3/5)/2)


@lru_cache(maxsize=None)
def moment_inverse(offsets):
    return [[float(value) for value in row] for row in inverse_moments(offsets)]


def fit(values, offsets):
    matrix = moment_inverse(offsets)
    differences = [values[i+2]-values[2] for i in offsets]
    return [fsum(a*b for a, b in zip(row, differences, strict=True)) for row in matrix[1:]] + [0]*(5-len(matrix))


def transverse(values, epsilon):
    ideal = fit(values, (-2, -1, 0, 1, 2))
    sided = [fit(values, offsets) for offsets in ((-2, -1, 0), (-1, 0, 1), (0, 1, 2))]
    central = [2*i-fsum(c)/3 for i, c in zip(ideal, zip(*sided), strict=True)]
    polys = (central, *sided)
    gram = derivative_gram()
    smoothness = [fsum(float(gram[i][j])*p[i]*p[j] for i in range(4) for j in range(4)) for p in polys]
    weights = [d/(epsilon+s)**2 for d, s in zip((3, 1, 1, 1), smoothness, strict=True)]
    coeff = [fsum(w*c for w, c in zip(weights, column, strict=True))/fsum(weights)
             for column in zip(*polys, strict=True)]
    return [values[2]+fsum(c*b for c, b in zip(coeff, (x, x*x-1/12, x**3, x**4-1/80), strict=True))
            for x in NODES]


def expected(scheme, axis, cell, scalar, n, normals):
    if scheme["reconstruction"] == "weno-js5":
        epsilon = scheme.get("weno_epsilon", 1e-6)
        sites = [nearby(cell, 1-axis, j, n, 2) for j in range(-2, 3)]
        left, right = [transverse([ends[i] for i in sites], epsilon) for ends in normals]
        means = transverse([scalar[i] for i in sites], epsilon)
        return [(l, (6*m-l-r)/4, r) for l, m, r in zip(left, means, right, strict=True)]
    limiter = scheme["limiter"]
    center = scalar[cell]
    before = scalar[nearby(cell, axis, -1, n, 2)]
    after = scalar[nearby(cell, axis, 1, n, 2)]
    if limiter == "barth-jespersen":
        neighbors = [scalar[nearby(cell, d, shift, n, 2)] for d in (0, 1) for shift in (-1, 1)]
        x, y = [(neighbors[2*d+1]-center)/2 for d in (0, 1)]
        limited = limited_offsets(center, neighbors, (-x, x, -y, y))
        return [(limited[2*axis], None, limited[2*axis+1])]
    half = ((after-center) if limiter == "none" else slope(limiter, center-before, after-center))/2
    return [(center-half, None, center+half)]


def check_geometry(case, run):
    n = case["mesh"]["cells"]
    shear = case["mesh"]["shear"]
    assert not run["mesh"]["outside"] and len(run["mesh"]["inside"]) == 2*n*n
    for i, face in enumerate(run["mesh"]["inside"]):
        axis, owner = divmod(i, n*n)
        assert (face["owner"], face["neighbour"]) == (owner, nearby(owner, axis, 1, n, 2))
        reference = (1/n, -shear/n) if axis == 0 else (0, 1/n)
        for value, expected_value in zip(map(decoded, face["area_words"]), reference, strict=True):
            close(value, expected_value, "oriented periodic plane face")


def check_endpoints(case, body, stage):
    n = case["mesh"]["cells"]
    scheme = case["scheme"]
    means = [list(map(decoded, row)) for row in stage["input_words"]]
    check_samples(stage, means)
    changed = False
    for field, scalar in enumerate(zip(*means, strict=True)):
        for axis, key in enumerate(("column_samples", "row_samples")):
            groups = stage.get("raw_"+key, stage[key])
            normals = None
            if scheme["reconstruction"] == "weno-js5":
                epsilon = scheme.get("weno_epsilon", 1e-6)
                normals = [[weno([1.]*5, [scalar[nearby(i, axis, orientation*j, n, 2)]
                                          for j in range(-2, 3)], epsilon)
                            for i in range(n*n)] for orientation in (-1, 1)]
            for i, lines in enumerate(groups):
                reference = expected(scheme, axis, i, scalar, n, normals)
                for sample, value in zip(lines, reference, strict=True):
                    for kind, q in zip(("left_words", "middle_words", "right_words"), value, strict=True):
                        if q is None:
                            assert sample[kind] is None
                        else:
                            actual = decoded(sample[kind][field])
                            close(actual, q, f"{key} cell {i} component {field} {kind}")
                            if kind != "middle_words":
                                changed |= abs(actual-scalar[i]) > TOL*max(1, abs(scalar[i]))
    return changed
