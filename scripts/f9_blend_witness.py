"""Measure the exact-decoded face tangents and fully high-order budget excess."""

import json
import sys
from fractions import Fraction as Q
from pathlib import Path

from check_f8_installed import audit_eta, audit_pair, audit_sum, exact_words
from check_f9_installed import TOL, decoded
from f9_smooth_contact import analytic_density


def compute(path):
    name = path.parent.name
    cfg = json.loads((path.parents[1] / f'{name}.json').read_text())
    gamma = Q(cfg['model']['gamma'])
    trace = json.loads(path.read_text())
    run = trace['run']
    step = run['steps'][0]
    visit = step['stages'][0]
    blend = visit['face_blend_checks']
    means = list(map(exact_words, visit['input_words']))
    lo_residual = [[Q(0)] * 4 for _ in means]
    hi_residual = [[Q(0)] * 4 for _ in means]
    hi_g_delta = [[] for _ in means]
    duration = Q(decoded(step['dt_word']))
    volume = list(map(Q, run['reference_volumes']))
    for kind in ('interior', 'boundary'):
        for face, entry in zip(visit[kind], blend[kind], strict=True):
            owner = face['owner']['cell']
            lo = exact_words(entry['low_words'])
            hi = exact_words(entry['high_words'])
            delta = tuple(h - l for h, l in zip(hi, lo, strict=True))
            for j, (low, high) in enumerate(zip(lo, hi, strict=True)):
                lo_residual[owner][j] += low
                hi_residual[owner][j] += high
                if kind == 'interior':
                    lo_residual[face['neighbor']][j] -= low
                    hi_residual[face['neighbor']][j] -= high
            if kind == 'boundary':
                hi_g_delta[owner].append((1, audit_pair(gamma, means[owner], delta)))
                continue
            other = face['neighbor']
            avg = [(Q(1, 2), audit_pair(gamma, means[k], delta)) for k in (owner, other)]
            hi_g_delta[owner].extend(avg)
            hi_g_delta[other].extend((-w, box) for w, box in avg)
    low = [tuple(m-duration*r/v for m,r in zip(u,fi,strict=True))
           for u,fi,v in zip(means,lo_residual,volume,strict=True)]
    high = [tuple(m-duration*r/v for m,r in zip(u,fi,strict=True))
            for u,fi,v in zip(means,hi_residual,volume,strict=True)]
    tangents = []
    global_interior_tangents = []
    global_boundary_tangents = []
    active = []
    for face, row in zip(visit['interior'], blend['interior'], strict=True):
        owner, other = face['owner']['cell'], face['neighbor']
        delta = tuple(new-old for new,old in zip(exact_words(row['high_words']),exact_words(row['low_words']),strict=True))
        avg = [(Q(1, 2),audit_pair(gamma,means[k],delta)) for k in (owner,other)]
        owner_range = audit_sum((*avg,(-1,audit_pair(gamma,low[owner],delta))))
        other_range = audit_sum(((1,audit_pair(gamma,low[other],delta)),*((-w,b) for w,b in avg)))
        tangents.append(max(owner_range[0], other_range[0]))
        global_interior_tangents.append(audit_sum(((1,audit_pair(gamma,low[other],delta)),
                                                  (-1,audit_pair(gamma,low[owner],delta))))[0])
        active.append(any(abs(a-b) > TOL * max(1,abs(a),abs(b))
                          for a,b in zip(exact_words(row['low_words']),exact_words(row['applied_words']),strict=True)))
    for face, row in zip(visit['boundary'], blend['boundary'], strict=True):
        owner = face['owner']['cell']
        delta = tuple(new-old for new,old in zip(exact_words(row['high_words']),exact_words(row['low_words']),strict=True))
        global_boundary_tangents.append(audit_sum(((1,audit_pair(gamma,means[owner],delta)),
                                                  (-1,audit_pair(gamma,low[owner],delta))))[0])
    excess = [audit_sum(((1,audit_eta(gamma,(1,),(h,))),(-1,audit_eta(gamma,(1,),(l,))),
                         *((duration*w/v,box) for w,box in terms)))
              for h,l,v,terms in zip(high,low,volume,hi_g_delta,strict=True)]
    if name.startswith('smooth-'):
        applied = [Q(0)] * len(means)
        for kind in ('interior', 'boundary'):
            for face in visit[kind]:
                flux = exact_words(face['transfer_words'])[0]
                applied[face['owner']['cell']] += flux
                if kind == 'interior':
                    applied[face['neighbor']] -= flux
        errors = [abs(float(-flow/v)-analytic_density(1,len(means),i,0)[1])
                  for i,(flow,v) in enumerate(zip(applied,volume,strict=True))]
        error_inter = sum(errors[2:-2])/(len(errors)-4)
        error_boundary = sum(errors[:2]+errors[-2:])/4
    else:
        error_inter = error_boundary = None
    return dict(case=name, trace_sha256=trace['trace_sha256'], frozen_profile=name.startswith('smooth-'),
                changed_faces=sum(active), interior_faces=len(active),
                positive_tangents=sum(t>0 for t in tangents),
                global_interior_negative_lower=sum(t<0 for t in global_interior_tangents),
                global_boundary_negative_lower=sum(t<0 for t in global_boundary_tangents),
                global_interior_positive_lower=sum(t>0 for t in global_interior_tangents),
                global_boundary_positive_lower=sum(t>0 for t in global_boundary_tangents),
                minimum_tangent_lower=float(min(tangents)), max_full_high_budget_lower=float(max(r[0] for r in excess)),
                interior_residual_error=error_inter, boundary_residual_error=error_boundary)


for directory in sys.argv[1:]:
    for path in sorted(Path(directory).glob('*/f9-trace.json')):
        print(json.dumps(compute(path),sort_keys=True))
