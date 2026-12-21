"""Independent exact reconstruction and outward FE residual for a fixed face vector."""

from fractions import Fraction as Q
from functools import cache, lru_cache

from high_order_binary64_oracle import Box
from multidimensional_shadow_oracle import Inconclusive, nearby, root, transverse
from fv1d_reference import weno

from shadow import allowance, entropy, flux_pair, pressure


def linear_face(old, center, new, side):
    a, b = center-old, new-center
    increment = a*b/(a+b) if a*b > 0 else Q(0)
    return center+side*increment


@lru_cache(maxsize=16384)
def rational_weno(stencil, epsilon):
    return weno((Q(1),)*5, stencil, epsilon)


class Stage:
    def __init__(self, values, n, dimension, method, gamma, epsilon, dt):
        self.values = values
        self.n = n
        self.dimension = dimension
        self.method = method
        self.gamma = gamma
        self.epsilon = epsilon
        self.dt = dt
        self.h = Q(1,n)
        self.volume = self.h**dimension
        self.normal = cache(self._normal)
        self.samples = cache(self._samples)
        self.endpoints = cache(self._endpoints)

    def neighbour(self,cell,axis,offset):
        return nearby(cell,axis,offset,self.n,self.dimension)

    def _normal(self,cell,axis,side):
        if self.method == "muscl":
            i = self.neighbour(cell,axis,-1)
            j = self.neighbour(cell,axis,1)
            return tuple(linear_face(a,b,c,side) for a,b,c in zip(
                self.values[i],self.values[cell],self.values[j],strict=True))
        stencil = [self.values[self.neighbour(cell,axis,side*k)] for k in range(-2,3)]
        return tuple(rational_weno(column,self.epsilon) for column in zip(*stencil,strict=True))

    def _samples(self,cell,axis):
        center = tuple(map(Box.point,self.values[cell]))
        if self.method == "muscl":
            return [(tuple(map(Box.point,self.normal(cell,axis,side))),Q(1,2)) for side in (-1,1)]
        if self.dimension == 1:
            left,right = [tuple(map(Box.point,self.normal(cell,axis,side))) for side in (-1,1)]
            middle = tuple((6*m-l-r)/4 for m,l,r in zip(center,left,right,strict=True))
            return [(left,Q(1,6)),(middle,Q(2,3)),(right,Q(1,6))]
        edge = root(Box.point(Q(3,5)))/2
        nodes = (-edge,Box.point(0),edge)
        stencil = [self.neighbour(cell,1-axis,i) for i in range(-2,3)]

        def interpolate(rows):
            return list(zip(*(transverse(tuple(map(Box.point,column)),self.epsilon,nodes)
                              for column in zip(*rows,strict=True)),strict=True))

        left = interpolate([self.normal(i,axis,-1) for i in stencil])
        right = interpolate([self.normal(i,axis,1) for i in stencil])
        means = interpolate([self.values[i] for i in stencil])
        samples = []
        for l,m,r,gauss in zip(left,means,right,(Q(5,18),Q(4,9),Q(5,18)),strict=True):
            mid = tuple((6*q-a-b)/4 for a,q,b in zip(l,m,r,strict=True))
            samples.extend(((l,gauss/6),(mid,2*gauss/3),(r,gauss/6)))
        return samples

    def _endpoints(self,cell,axis):
        neighbor = self.neighbour(cell,axis,1)
        normal = (1,0) if axis == 0 else (0,1)
        area = self.h**(self.dimension-1)
        low_l,low_r = [tuple(map(Box.point,self.values[i])) for i in (cell,neighbor)]
        low = flux_pair(self.gamma,normal,area,low_l,low_r)
        left,right = [self.samples(i,axis) for i in (cell,neighbor)]
        offset = 1 if self.method == "muscl" else 2
        points = list(zip(left[offset::offset+1],right[::offset+1],strict=True))
        flux = tuple(Box.point(0) for _ in low_l)
        charge = Box.point(0)
        for (u,w),(v,x) in points:
            assert w == x
            if min(u[0].lo,v[0].lo,pressure(self.gamma,u).lo,pressure(self.gamma,v).lo) <= 0:
                raise Inconclusive("raw real high endpoint not proved admissible")
            f,e = flux_pair(self.gamma,normal,area,u,v)
            # Convert the normal node weight to the transverse face weight.
            face_weight = w*(2 if self.method == "muscl" else 6)
            flux = tuple(a+face_weight*b for a,b in zip(flux,f,strict=True))
            charge += face_weight*e
        return low,(flux,charge)

    def residual(self,cell,factors):
        mean = tuple(map(Box.point,self.values[cell]))
        samples = sum((self.samples(cell,a) for a in range(self.dimension)),[])
        weights = [w/self.dimension for _,w in samples]
        assert sum(weights) == 1
        j = allowance(self.gamma,mean,weights,[u for u,_ in samples])
        outgoing = [Box.point(0) for _ in mean]
        signed = Box.point(0)
        absolute_charge = Q(0)
        for axis in range(self.dimension):
            before = self.neighbour(cell,axis,-1)
            for owner,sign in ((cell,1),(before,-1)):
                theta = factors[(owner,axis)]
                low,high = self.endpoints(owner,axis)
                mix = lambda a,b: (1-theta)*a+theta*b
                f = [mix(x,y) for x,y in zip(low[0],high[0],strict=True)]
                q = mix(low[1],high[1])
                outgoing = [x+sign*y for x,y in zip(outgoing,f,strict=True)]
                signed += sign*q
                absolute_charge += max(abs(q.lo),abs(q.hi))
        updated = tuple(x-self.dt/self.volume*y for x,y in zip(mean,outgoing,strict=True))
        before,after = entropy(self.gamma,mean),entropy(self.gamma,updated)
        scale = max(Q(1),*(max(abs(v.lo),abs(v.hi)) for v in (before,after,j)),
                    self.dt/self.volume*absolute_charge)
        return after-before+self.dt/self.volume*signed-j,scale


def self_test():
    gamma,epsilon,dt = Q(3,2),Q(1,1000000),Q(1,512)
    mean = tuple(map(Q,(1,0,0,2)))
    for dimension,method in ((1,"muscl"),(1,"weno-js5"),(2,"muscl"),(2,"weno-js5")):
        n = 8
        values = [mean]*(n**dimension)
        stage = Stage(values,n,dimension,method,gamma,epsilon,dt)
        factors = {(cell,axis):Q(1) for cell in range(len(values)) for axis in range(dimension)}
        box,scale = stage.residual(0,factors)
        assert box.lo <= 0 <= box.hi and scale==1,(dimension,method,box,scale)


if __name__ == "__main__":
    self_test()
