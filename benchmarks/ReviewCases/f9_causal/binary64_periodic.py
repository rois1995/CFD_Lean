"""Independent scalar/component evaluation of the four periodic binary64 lifts."""

from functools import cache
from math import sqrt

from high_order_binary64_oracle import weno_float
from multidimensional_shadow_oracle import nearby

NODES = (-float("0.77459666924148338")/2,0.0,float("0.77459666924148338")/2)
WEIGHTS = (float("0.55555555555555556")/2,float("0.88888888888888889")/2,
           float("0.55555555555555556")/2)


def smoothness(p):
    b,c,d,e = p
    def square(x):
        return x*x
    return (square(b+d/4)+square(c+3*e/10)/3+square(d/2)/5+square(e/5)/7
            +square(2*c+e)+square(3*d)/3+square(2*e)/5+square(6*d)+square(12*e)/3+square(24*e))


def transverse(values, epsilon):
    a,b,u,d,e = values
    l2,l,r,r2 = a-u,b-u,d-u,e-u
    opt = (5*(l2-r2)/48+17*(r-l)/24,3*(l+r)/4-(l2+r2)/16,
           (r2-l2)/12+(l-r)/6,(l2+r2)/24-(l+r)/6)
    left = (l2/2-2*l,l2/2-l,0.,0.)
    middle = ((r-l)/2,(l+r)/2,0.,0.)
    right = (2*r-r2/2,r2/2-r,0.,0.)
    central = tuple(2*p-(l+m+r)/3 for p,l,m,r in zip(opt,left,middle,right,strict=True))
    polys = (central,left,middle,right)
    denominators = [epsilon+smoothness(p) for p in polys]
    smallest = min(denominators)
    a,b,c,d = [smallest/s for s in denominators]
    wa,wb,wc,wd = 3*(a*a),b*b,c*c,d*d
    total = wa+wb+wc+wd
    a,b,c,d = [(wa*p+wb*l+wc*m+wd*r)/total for p,l,m,r in zip(*polys,strict=True)]
    return [u+(a*x+b*(x*x-1/12)+c*(x*x)*x+d*((x*x)*(x*x)-1/80)) for x in NODES]


def rusanov(gamma, area, left, right):
    def physical(u):
        rho,mx,my,e = u
        pressure = (gamma-1)*(e-(mx*mx+my*my)/(2*rho))
        ax,ay = area
        m = mx*ax+my*ay
        v = m/rho
        return (m,mx*v+pressure*ax,my*v+pressure*ay,(e+pressure)*v),abs(v)+sqrt(gamma*pressure/rho)*sqrt(ax*ax+ay*ay)
    a,l = physical(left)
    b,r = physical(right)
    rate = max(l,r)
    f = tuple(0.5*(u+v)-(rate*0.5)*(y-x) for u,v,x,y in zip(a,b,left,right,strict=True))
    return f,rate


class Binary64:
    def __init__(self, values, n, dimension, method, epsilon):
        self.values = values
        self.n,self.dimension,self.method,self.epsilon = n,dimension,method,epsilon
        self.normal = cache(self._normal)
        self.samples = cache(self._samples)

    def neighbour(self,cell,axis,offset):
        return nearby(cell,axis,offset,self.n,self.dimension)

    def _normal(self,cell,axis,side):
        means = self.values
        if self.method=="muscl":
            last,now,next_ = (means[self.neighbour(cell,axis,i)] for i in (-1,0,1))
            output = []
            for l,m,r in zip(last,now,next_,strict=True):
                a,b = m-l,r-m
                product = a*b
                half = (2*product/(a+b) if product>0 else 0.0)/2
                output.append(m-half if side==-1 else m+half)
            return tuple(output)
        stencil = [means[self.neighbour(cell,axis,side*j)] for j in range(-2,3)]
        return tuple(weno_float(row,self.epsilon) for row in zip(*stencil,strict=True))

    def _samples(self,cell,axis):
        lower,upper = [self.normal(cell,axis,side) for side in (-1,1)]
        if self.method=="muscl":
            return [(lower,None,upper)]
        if self.dimension==1:
            points = [(lower,self.values[cell],upper)]
        else:
            cross = [self.neighbour(cell,1-axis,i) for i in range(-2,3)]

            def across(rows):
                return zip(*(transverse(col,self.epsilon) for col in zip(*rows,strict=True)),strict=True)

            lo = across([self.normal(i,axis,-1) for i in cross])
            middle = across([self.values[i] for i in cross])
            hi = across([self.normal(i,axis,1) for i in cross])
            points = zip(lo,middle,hi,strict=True)
        return [(l,tuple((6*m-a-b)/4 for a,m,b in zip(l,mid,r,strict=True)),r) for l,mid,r in points]
