"""Rigorous interval evaluation of F9's stage-local entropy expressions."""

from fractions import Fraction as Q
from functools import lru_cache

import high_order_binary64_oracle as outward
from high_order_binary64_oracle import Box, maximum
from multidimensional_euler_entropy_oracle import log_reduced
from multidimensional_shadow_oracle import Inconclusive, absolute, root


@lru_cache(maxsize=16384)
def log_point(value, precision):
    k = value.numerator.bit_length()-value.denominator.bit_length()
    if value < Q(2)**k:
        k -= 1
    reduced = value/(Q(2)**k)
    assert 1 <= reduced < 2
    terms = max(64,precision//2+2)
    return log_reduced((reduced-1)/(reduced+1),terms)+k*log_reduced(Q(1,3),terms)


def log(value):
    if value.lo <= 0:
        raise Inconclusive("log interval crosses zero")
    precision = outward.SCALE.bit_length()-1
    return Box(log_point(value.lo,precision).lo,log_point(value.hi,precision).hi)


def square(value):
    a = absolute(value)
    return Box.enclose(a.lo**2,a.hi**2)


def pressure(gamma, u):
    rho, mx, my, energy = u
    return (gamma-1)*(energy-(square(mx)+square(my))/(2*rho))


def entropy(gamma, u):
    rho = u[0]
    return rho*(gamma*log(rho)-log(pressure(gamma,u)))


def entropy_variables(gamma,u):
    rho,mx,my,_ = u
    p = pressure(gamma,u)
    factor = (gamma-1)/p
    return (gamma+gamma*log(rho)-log(p)-factor*(square(mx)+square(my))/(2*rho),
            factor*mx,factor*my,-factor*rho)


def pairing(left,right):
    return sum(a*b for a,b in zip(left,right,strict=True))


def allowance(gamma, mean, weights, samples):
    h = entropy(gamma,mean)
    v = entropy_variables(gamma,mean)
    return sum(w*(entropy(gamma,node)-h-pairing(v,(a-b for a,b in zip(node,mean,strict=True))))
               for w,node in zip(weights,samples,strict=True))


def flux_pair(gamma, unit_normal, area, left, right, recorded_rate=None):
    """Return conserved and entropy flux. The rate is already area-scaled."""
    def physical(u):
        rho,mx,my,energy = u
        p = pressure(gamma,u)
        un = pairing((mx/rho,my/rho),unit_normal)
        sound = root(gamma*p/rho)
        flux = (rho*un,mx*un+p*unit_normal[0],my*un+p*unit_normal[1],(energy+p)*un)
        return un,sound,flux

    ul,cl,fl = physical(left)
    ur,cr,fr = physical(right)
    rate = maximum(absolute(ul)+cl,absolute(ur)+cr)*area if recorded_rate is None else recorded_rate
    conserved = tuple((area*(a+b)-rate*(v-u))/2
                      for a,b,u,v in zip(fl,fr,left,right,strict=True))
    el,er = entropy(gamma,left), entropy(gamma,right)
    charge = (area*(el*ul+er*ur)-rate*(er-el))/2
    return conserved,charge


def self_test():
    b = Box.point
    assert b(Q(1,3)).lo < Q(1,3) < b(Q(1,3)).hi
    assert root(b(Q(4))) == b(Q(2))
    r = root(b(Q(15)))
    assert r.lo**2 <= 15 <= r.hi**2
    assert log(b(1)) == b(0)
    assert log(b(2)).lo > 0 and log(b(Q(1,2))).hi < 0
    exact = tuple(b(q) for q in (1,0,0,2))
    assert entropy(Q(3,2),exact) == b(0)
    assert allowance(Q(3,2),exact,(Q(1,2),Q(1,2)),(exact,exact)) == b(0)
    conserved,charge = flux_pair(Q(3,2),(1,0),Q(1,8),exact,exact)
    assert conserved == (b(0),b(Q(1,8)),b(0),b(0)) and charge == b(0)


if __name__ == "__main__":
    self_test()
