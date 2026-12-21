"""Generate immutable mapped smooth-contact assets for the F9 affine review."""

from fractions import Fraction as Q
from functools import lru_cache
from itertools import product
import json
from pathlib import Path
import sys

from check_f8_installed import conserved, indexed_mesh, word
from check_f9_installed import canonical, digest_path
from f9_smooth_contact import GAMMA, SIZES, analytic_density, make_case

FRAMES = {
    'oblique-rectangular': (Q(3,4), Q(-1), Q(1), Q(3,4)),
    'oblique-sheared': (Q(3,4), Q(-13,16), Q(1), Q(1)),
}
SCALE = Q(5,4)


@lru_cache(maxsize=None)
def mesh(size, frame):
    a,b,c,d = FRAMES[frame]
    j = a*d-b*c
    records = indexed_mesh((size,size), (('0','1'),('0','1')))
    def physical(pair):
        x,y = map(Q,pair)
        return [float(a*x+b*y),float(c*x+d*y)]
    def normal(pair):
        x,y = map(Q,pair)
        return [float(d*x-c*y),float(-b*x+a*y)]
    for cell in records['cells']:
        cell['vertices'] = list(map(physical,cell['vertices']))
        cell['volume'] = float(j*Q(cell['volume']))
    for face in (*records['faces'], *records['boundaries']):
        face['area'] = normal(face['area'])
        if 'center' in face:
            face['center'] = physical(face['center'])
    return records


@lru_cache(maxsize=None)
def inputs(size, frame):
    a,b,c,d = FRAMES[frame]
    j = a*d-b*c
    velocity = tuple(float(v/(4*SCALE)) for v in (a+b,c+d))
    qsum = f'((({d-c})*x + ({a-b})*y)/({j}))'
    rho = f'1+sin(2*pi*({qsum}-t/({2*SCALE})))/8'
    states = []
    for cell in range(size*size):
        density,_ = analytic_density(2,size,cell,0)
        states.append([word(value) for value in conserved(density,velocity,1,GAMMA)])
    return velocity,rho,states


def case(frame,size,method,correction):
    config = make_case(2,16,method,correction,1/(64*size))
    config['evidence']['kind']='f9-spatial-v1'
    config['mesh']=mesh(size,frame)
    velocity,rho,states=inputs(size,frame)
    config['initial_condition']['words']=states
    for p in config['boundary_condition']['patches']:
        p['fields'].update(rho=rho,vx=velocity[0],vy=velocity[1])
    return config


if __name__ == '__main__':
    target=Path(sys.argv[1]); target.mkdir()
    hashes = {}
    schemes=(('first-order',None), *product(('muscl','weno-js5'),(None,'check','epo','blend')))
    for frame,size,(method,correction) in product(FRAMES,SIZES,schemes):
        path=target/f'{frame}-{size}-{method}-{correction or "raw"}.json'
        path.write_bytes(canonical(case(frame,size,method,correction)))
        hashes[path.name]=digest_path(path)
    print(json.dumps(hashes,indent=2,sort_keys=True))
