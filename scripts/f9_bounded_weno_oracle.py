"""Recompute the bounded raw WENO nodes from actual cell averages and intervals."""

from fractions import Fraction
from functools import lru_cache
from math import fsum

from check_f9_installed import TOL, check_samples, close, decoded
from check_f9_muscl_closure import line_geometry, moment
from check_f9_periodic_plane_samples import NODES, derivative_gram
from fv1d_reference import solve, weno


@lru_cache(maxsize=None)
def extension(near, distance):
    edges = [Fraction(0)]
    for width in near:
        edges.append(edges[-1] + width)
    size = len(near)
    matrix = [[moment(edges[j],edges[j+1],k) for j in range(size)] for k in range(size)]
    target = [moment(-distance*near[0],(1-distance)*near[0],k) for k in range(size)]
    return solve(matrix,target)


def stencil(widths,values,cell,direction=1):
    count = len(widths)
    samples = []
    sizes = []
    for offset in range(-2,3):
        at = cell + direction*offset
        if 0 <= at < count:
            samples.append(values[at])
            sizes.append(widths[at])
            continue
        if at < 0:
            local, near, distance = values[:5], widths[:5], -at
        else:
            local, near, distance = values[::-1][:5], widths[::-1][:5], at - count + 1
        weights = extension(tuple(near),distance)
        samples.append(fsum(float(w)*u for w,u in zip(weights,local,strict=True)))
        sizes.append(near[0])
    return sizes,samples


@lru_cache(maxsize=None)
def transverse_moments(widths):
    center = widths[2]
    edges = [-Fraction(1,2)-(widths[0]+widths[1])/center]
    for width in widths:
        edges.append(edges[-1]+width/center)
    return [[moment(a,b,k) for k in range(5)] for a,b in zip(edges,edges[1:])]


def transverse(widths,values,epsilon):
    moments = transverse_moments(tuple(widths))
    differences = [u-values[2] for u in values]
    ideal = solve(moments,differences)[1:]
    candidates = [solve([row[:3] for row in moments[i:i+3]],differences[i:i+3])[1:]+[0.,0.]
                  for i in range(3)]
    central = [2*v-fsum(rows)/3 for v,rows in zip(ideal,zip(*candidates,strict=True),strict=True)]
    polys = (central,*candidates)
    gram = derivative_gram()
    indicators = [fsum(float(gram[i][j])*p[i]*p[j] for i in range(4) for j in range(4)) for p in polys]
    factors = [linear/(epsilon+beta)**2 for linear,beta in zip((3,1,1,1),indicators,strict=True)]
    weights = [q/fsum(factors) for q in factors]
    coeff = [fsum(w*c for w,c in zip(weights,column,strict=True)) for column in zip(*polys,strict=True)]
    return [values[2]+fsum(c*b for c,b in zip(coeff,(x,x*x-1/12,x**3,x**4-1/80),strict=True))
            for x in NODES]


def normal_endpoints(widths,values,i,epsilon):
    return [weno(*stencil(widths,values,i,d),epsilon) for d in (-1,1)]


def check_bounded_weno(case,run,stage):
    means = [list(map(decoded,row)) for row in stage["input_words"]]
    check_samples(stage,means)
    epsilon = case["scheme"].get("weno_epsilon",1e-6)
    _,geometry = line_geometry(run)
    if run["dimension"] == 1:
        indices,widths = geometry[0]
        geometry = [([indices],widths)]
    recorded = [stage.get("raw_"+axis,stage[axis]) for axis in ("column_samples","row_samples")]
    changed = False
    for component,values in enumerate(zip(*means,strict=True)):
        for axis,(lines,widths) in enumerate(geometry):
            endpoints = {}
            for line in lines:
                normal = [values[i] for i in line]
                for i,j in enumerate(line):
                    endpoints[j] = normal_endpoints(widths,normal,i,epsilon)
            if run["dimension"] == 1:
                return_samples = {j:[(l,(6*values[j]-l-r)/4,r)]
                                  for j,(l,r) in endpoints.items()}
            else:
                across,transverse_widths = geometry[1-axis]
                return_samples = {}
                for line in across:
                    column = tuple([endpoints[j][side] for j in line] for side in range(2))
                    local_means = [values[j] for j in line]
                    for i,j in enumerate(line):
                        left,right,average = [transverse(*stencil(transverse_widths,local,i),epsilon)
                                              for local in (*column,local_means)]
                        return_samples[j] = [(l,(6*m-l-r)/4,r)
                                             for l,m,r in zip(left,average,right,strict=True)]
            for j,prediction in return_samples.items():
                for group,expected in zip(recorded[axis][j],prediction,strict=True):
                    for key,q in zip(("left_words","middle_words","right_words"),expected,strict=True):
                        actual = decoded(group[key][component])
                        close(actual,q,"bounded raw WENO sample")
                        changed |= abs(actual-values[j]) > TOL*max(1,abs(values[j]))
    return changed
