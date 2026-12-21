"""Generate exact projected contacts and FE stencil masks. No solver imports or runs."""

from fractions import Fraction as Q
from itertools import product
from pathlib import Path
import json
import sys

N = 32
H = Q(1, N)
DT = H/8
CFL = Q(1)
METHODS = ("muscl", "weno-js5")
AMPLITUDES = (Q(1),)
SEED = (Q(1,4),Q(1,16),Q(-4))
ORIGINS = (H/3, H/3 + Q(1, 2))
PULSE_WIDTH = Q(1, 8)
THRESHOLD = Q(1, 2**40)


def canonical(data):
    return json.dumps(data, sort_keys=True, ensure_ascii=False, separators=(",",":")).encode()


def background_primitive(x, order):
    """Primitive of B(s)=1/4 q²(1-q)², q=frac(2s), anchored at zero."""
    result = Q(0)
    for k in range(4):
        remaining = x-Q(k,2)
        z = min(max(remaining,Q(0)),Q(1,2))
        area = z**3/3-z**4+4*z**5/5
        first_moment = z**4/4-4*z**5/5+2*z**6/3
        result += area if order == 1 else remaining*area-first_moment
    return result


def background_average(dimension, start):
    f = lambda i: background_primitive(start+i*H,dimension)
    return (f(1)-f(0))/H if dimension == 1 else (f(2)-2*f(1)+f(0))/H**2


def volume_below(dimension, start, level):
    v = level-start
    if dimension == 1:
        return min(max(v/H,0),1)
    return (max(v,0)**2-2*max(v-H,0)**2+max(v-2*H,0)**2)/(2*H**2)


def pulse_average(dimension, start, origin):
    return sum(volume_below(dimension,start,origin+k+PULSE_WIDTH)-
               volume_below(dimension,start,origin+k) for k in (-1,0,1,2))


def relative_cells(dimension, method):
    """Normal/tranverse node dependencies about a cell's mean."""
    normal = range(-1,2) if method == "muscl" else range(-2,3)
    if dimension == 1:
        return [{(i,) for i in normal}]
    if method == "muscl":
        return [{(i,0) for i in normal},{(0,i) for i in normal}]
    rectangle = set(product(normal, repeat=2))
    return [rectangle,rectangle]


def cell_shift(cell, offsets):
    return tuple((x+d)%N for x,d in zip(cell,offsets,strict=True))


def geometry_masks(dimension, method, origin):
    cells = list(product(range(N), repeat=dimension))
    support = relative_cells(dimension,method)
    axes = [tuple(int(axis==i) for i in range(dimension)) for axis in range(dimension)]
    jump_fraction = {cell:pulse_average(dimension,H*sum(cell),origin) for cell in cells}

    def straddles(dependencies):
        v = [jump_fraction[c] for c in dependencies]
        return any(x>0 for x in v) and any(x<1 for x in v)

    def dependencies(cell, axis):
        return {cell_shift(cell,delta) for delta in support[axis]}

    face_rows, cell_rows = {}, {}
    total = set()
    for cell in cells:
        mass = {cell}
        for axis, step in enumerate(axes):
            forward = cell_shift(cell,step)
            reverse = cell_shift(cell,tuple(-x for x in step))
            face_support = dependencies(cell,axis) | dependencies(forward,axis)
            mass |= face_support | dependencies(reverse,axis)
            row = (cell,axis)
            if straddles(face_support):
                face_rows[row] = sorted(face_support)
                total.update(face_support)
        if straddles(mass):
            cell_rows[cell] = sorted(mass)
    return jump_fraction,face_rows,cell_rows


def projected(dimension, control, origin):
    from gate import cons, hypothetical

    if control == "uniform":
        state = cons(Q(1),Q(1),Q(1,4),Q(1,8) if dimension==2 else Q(0))
        return [state]*(N**dimension)
    seed = SEED if control=="pulse" else (Q(1),Q(1),Q(1,4))
    return hypothetical(dimension,seed,origin)


def primitive(row):
    from gate import GAMMA

    rho,mx,my,e = row
    vx,vy = mx/rho,my/rho
    p = (GAMMA-1)*(e-rho*(vx*vx+vy*vy)/2)
    assert rho>0 and p>0
    return rho,vx,vy,p


def predicted_conserved(dimension, row):
    from gate import GAMMA
    rho,vx,vy,p = map(float,primitive(row))
    mx,my = rho*vx,rho*vy
    internal = p/(float(GAMMA)-1)
    kinetic = .5*rho*vx*vx if dimension==1 else (mx*vx+my*vy)/2
    return tuple(map(Q,(rho,mx,my,internal+kinetic)))


def projected_expression(dimension, rows, component):
    by_diagonal = [None]*(dimension*(N-1)+1)
    for i,row in enumerate(rows):
        diagonal = i if dimension==1 else sum(divmod(i,N))
        value = primitive(row)[component]
        assert by_diagonal[diagonal] in (None,value)
        by_diagonal[diagonal] = value
    coordinate = "x" if dimension==1 else "x+y"
    offset = Q(dimension+1,2)
    values = [repr(float(value)) for value in by_diagonal]
    assert all(value is not None for value in by_diagonal)
    return "".join(f"if {coordinate} < ({H*(i+offset)}) then ({value}) else "
                   for i,value in enumerate(values[:-1]))+f"({values[-1]})"


def cases(package):
    source = package/"share/cfdlean/f9"
    for dimension,method in product((1,2),METHODS):
        template = "f9-periodic-line.json" if dimension==1 else "f9-periodic-affine.json"
        base = json.loads((source/template).read_bytes())
        base.pop("description",None)
        base.pop("exact_solution",None)
        base["mesh"]["cells"] = N
        base["model"]["gamma"] = 1.4
        if dimension == 2:
            base["mesh"]["shear"] = 0
        base["scheme"] = {"reconstruction":method,"correction":"blend-reconstruction"}
        if method == "muscl":
            base["scheme"]["limiter"] = "vanleer"
        base["time"] = {"integrator":"fe","policy":"fixed","steps":1,"dt":float(DT),"cfl_max":float(CFL)}
        for control,origin in (("uniform",ORIGINS[0]),("removed",ORIGINS[0]),
                               ("pulse",ORIGINS[0]),("pulse",ORIGINS[1])):
            rows = projected(dimension,control,origin)
            rho,vx,vy,p = [projected_expression(dimension,rows,i) for i in range(4)]
            config = base | {"initial_condition":{
                "density":rho, "pressure":p, "velocity":vx if dimension==1 else [vx,vy],
                "sampling":{"kind":"center"},
            }}
            stem = f"{dimension}d-{method}-{control}"
            if control=="pulse":
                stem += f"-1-of-1-{'initial' if origin==ORIGINS[0] else 'moved'}"
            yield stem,config


def ratios_file():
    rows = {}
    for dimension,method,origin in product((1,2),METHODS,ORIGINS):
        jump_fraction, faces, cells = geometry_masks(dimension,method,origin)
        key = f"{dimension}d-{method}-{'moved' if origin==ORIGINS[1] else 'initial'}"
        rows[key] = {"fractions":[[list(cell),str(value)] for cell,value in sorted(jump_fraction.items())],
                     "faces":[[list(i),d,len(subset)] for (i,d),subset in sorted(faces.items())],
                     "cells":[[list(i),len(subset)] for i,subset in sorted(cells.items())]}
    return rows


if __name__ == "__main__":
    package, target = map(Path,sys.argv[1:])
    for name, config in cases(package):
        (target/f"{name}.json").write_bytes(canonical(config))
    (target.parent/"influence-manifest.json").write_bytes(canonical(ratios_file()))
