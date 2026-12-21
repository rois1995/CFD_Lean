"""Exact conservative projection for the independently frozen F9 cohort."""

from fractions import Fraction as Q

from generate import H, N, background_average, pulse_average

GAMMA = Q(7,5)

def cons(r,p,ux,uy):
    return r,r*ux,r*uy,p/(GAMMA-1)+r*(ux*ux+uy*uy)/2

def hypothetical(dimension,state,origin):
    uy = Q(1,8) if dimension==2 else Q(0)
    particle = cons(state[0],state[1],state[2],uy)
    rest = cons(Q(1),Q(1),Q(1,4),uy)
    values = []
    for i in range(N**dimension):
        diagonal = i if dimension==1 else sum(divmod(i,N))
        s = H*diagonal
        base = cons(1+background_average(dimension,s),Q(1),Q(1,4),uy)
        pulse = pulse_average(dimension,s,origin)
        values.append(tuple(u+pulse*(b-a) for u,b,a in zip(base,particle,rest,strict=True)))
    return values
