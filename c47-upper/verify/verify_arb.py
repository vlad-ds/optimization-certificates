#!/usr/bin/env python3
"""Continuum certificate checker using Arb and Bernstein control nets."""
import argparse
from fractions import Fraction as Q
from functools import lru_cache
import json
import math
from pathlib import Path
import time

from flint import arb, arb_mat, ctx

ctx.prec = 96
ZERO = arb(0)
AXIS_END = Q(1) + Q(1, 2**28)
AXIS_CLEARANCE = Q(1, 2**28)
BEZIER = [
    (Q(-1,2),Q(1,4),Q(-1,8)),
    (Q(-1,6),Q(-1,12),Q(1,8)),
    (Q(1,6),Q(-1,12),Q(-1,8)),
    (Q(1,2),Q(1,4),Q(1,8)),
]


class Rejected(Exception):
    pass


def scalar(x):
    x = Q(x)
    return arb(x.numerator) / x.denominator


BEZIER_ARB = tuple(tuple(scalar(t) for t in row) for row in BEZIER)
ELEVATE = tuple(scalar(Q(k,3)) for k in range(4))


def matrix(data):
    return arb_mat([[scalar(x) for x in row] for row in data])


def bernstein_crop(net, left, right):
    # Compose a cubic in Bernstein form with an affine map, using its blossom.
    values = []
    for j in range(4):
        row = list(net)
        for x in [left]*(3-j) + [right]*j:
            row = [(1-x)*v + x*w for v,w in zip(row,row[1:])]
        values.append(row[0])
    return values


@lru_cache(maxsize=65536)
def basis_net(left, right):
    nets = [[Q(v,6) for v in b] for b in ((1,0,0,0),(4,4,2,1),(1,2,4,4),(0,0,0,1))]
    return matrix([bernstein_crop(b,left,right) for b in nets])


class Check:
    def __init__(self, data):
        self.aq = Q(data["alpha"])
        self.Rq = Q(data["R"])
        self.hq = Q(data["h"])
        self.cq = Q(data["c"])
        self.bound = Q(data["bound"])
        if not (1 < self.aq < 2 and self.Rq > AXIS_END and self.hq > 0 and self.cq > 0):
            raise Rejected("parameters")
        a = self.a = scalar(self.aq)
        self.R = scalar(self.Rq)
        self.h = scalar(self.hq)
        self.c = scalar(self.cq)
        self.con = -8*(1-a).gamma()*(2*a).gamma()*(a*arb.pi()/2).cos()**2/(1+a).gamma()
        if self.con <= 0:
            raise Rejected("radial operator sign")
        self.q = 3-a
        self.scale = 2/(a*(a-1)*(2-a)*(3-a))*self.h**(-a)
        self.Rpower = self.R**(-a)
        self.coeff = {}
        for key,value in data["a"].items():
            i,j = map(int,key.split(','))
            v = Q(value)
            if not (0 <= j <= i) or key != f"{i},{j}":
                raise Rejected("coefficient index")
            if v:
                self.coeff[i,j] = v
        self.n = max((i for i,j in self.coeff), default=0)
        self.max_sum = max((i+j for i,j in self.coeff), default=0)
        self.m = range(-self.n-2,self.n+3)

    def coefficient(self,i,j):
        a,b = sorted((abs(i),abs(j)),reverse=True)
        return self.coeff.get((a,b),0)

    @lru_cache(maxsize=None)
    def local(self,i,j):
        return matrix([[self.coefficient(k,l) for l in range(j-1,j+3)] for k in range(i-1,i+3)])

    @lru_cache(maxsize=None)
    def strips(self,j):
        w = [1,-4,6,-4,1]
        rows = [[sum(wk*self.coefficient(m-k,l) for wk,k in zip(w,range(-2,3)))
                 for l in range(j-1,j+3)] for m in self.m]
        return (matrix(rows),matrix([[max(0,v) for v in row] for row in rows]),
                matrix([[max(0,-v) for v in row] for row in rows]))

    @lru_cache(maxsize=200000)
    def pow_net(self,l,r):
        width = r-l
        length = scalar(width)
        cap = (self.q-1)*self.q**(-self.q/(self.q-1))*length**self.q
        values = [[],[],[],[]]
        low_errors, high_errors = [],[]
        for m in self.m:
            left,right = abs(l-m),abs(r-m)
            minimum = min(left,right)
            if minimum <= width/2:
                v0,v1 = self.knot_power(left),self.knot_power(right)
                approximations = [scalar(Q(3-k,3))*v0+scalar(Q(k,3))*v1 for k in range(4)]
                error = cap
                high = ZERO
            else:
                distance = (l+r)/2-m
                coeffs = self.taylor_power(distance, width)
                approximations = [sum(coef*b for coef,b in zip(coeffs[1:],row))+coeffs[0]
                                  for row in BEZIER_ARB]
                error = (abs(self.q*(self.q-1)*(self.q-2)*(self.q-3))
                          *self.knot_fourth_power(minimum)*(length/2)**4/24)
                high = error
            for k,v in enumerate(approximations):
                values[k].append(v)
            low_errors.append(error.upper())
            high_errors.append(high.upper())
        return arb_mat(values),arb_mat([low_errors]),arb_mat([high_errors])

    @lru_cache(maxsize=262144)
    def taylor_power(self,d,w):
        v = self.knot_power(abs(d))
        ratio = scalar(w/d)
        p = self.q
        return (v,p*v*ratio,p*(p-1)*v*ratio**2/2,p*(p-1)*(p-2)*v*ratio**3/6)

    @lru_cache(maxsize=262144)
    def knot_power(self,d):
        return scalar(d)**self.q if d else ZERO

    @lru_cache(maxsize=262144)
    def knot_fourth_power(self,d):
        return scalar(d)**(self.q-4)

    @lru_cache(maxsize=262144)
    def tail(self,d,derivative):
        a,R = self.a,self.R
        D = scalar(d)
        b = a+derivative
        if d <= self.Rq:
            v = D**(1-b)*R**(-a-1)*(1-D/R).hypgeom_2f1(a+1,1,a+b+1)/(a+b)
        else:
            v = R**(-a)*D**(-b)*(1-R/D).hypgeom_2f1(b,1,a+b+1)/(a+b)
        return (v,-a*v,a*(a+1)*v)[derivative]

    @staticmethod
    def minus_integral(y,R,r,g,b):
        split = r/2

        def antiderivative(q, e, f):
            z = q/r
            return q**(1-e)*r**(-f)*z.hypgeom_2f1(1-e,f,2-e)/(1-e)

        if R <= split:
            return antiderivative(R,g,b)-antiderivative(y,g,b)
        if y >= split:
            return antiderivative(r-y,b,g)-antiderivative(r-R,b,g)
        return (antiderivative(split,g,b)-antiderivative(y,g,b)
                +antiderivative(split,b,g)-antiderivative(r-R,b,g))

    @staticmethod
    def plus_integral(y,R,d,g,b,d_sign):
        if d_sign==0:
            return (R**(1-g-b)-y**(1-g-b))/(1-g-b)
        if d_sign<0:
            y,R,d,g,b = y+d,R+d,-d,b,g

        def low(q):
            z = q/(q+d)
            return (q/(q+d))**(1-g)*d**(1-g-b)*z.hypgeom_2f1(1-g,2-g-b,2-g)/(1-g)

        def high(q):
            z = d/(q+d)
            return -(q+d)**(1-g-b)*z.hypgeom_2f1(g+b-1,g,g+b)/(g+b-1)

        if R <= d:
            return low(R)-low(y)
        if y >= d:
            return high(R)-high(y)
        return low(d)-low(y)+high(R)-high(d)

    @lru_cache(maxsize=262144)
    def exterior_line(self,x,y,dx,dy):
        if y >= self.Rq:
            return ZERO
        assert x+y > self.Rq and x > 0 and y > 0
        X,Y,R,a = scalar(x),scalar(y),self.R,self.a
        g,b = a+dy,1+a+dx
        d_sign = int(x>y)-int(x<y)
        value = self.minus_integral(Y,R,X+Y,g,b) + self.plus_integral(Y,R,X-Y,g,b,d_sign)
        if dy:
            boundary = a*R**(-a-1)*((X+Y-R)**(-b)+(X-Y+R)**(-b))
            return a*(a+1)*value+boundary
        value -= self.Rpower * ((X+Y-R)**(1-b)-(X-Y+R)**(1-b))/(b-1)
        return b*(b-1)*value if dx==2 else value

    @lru_cache(maxsize=262144)
    def exterior_value(self,x,y):
        return 2*(self.exterior_line(x,y,0,0)+self.exterior_line(y,x,0,0))

    def exterior_xx(self,x,y,top_x):
        x_line = self.exterior_line(x,y,2,0)
        y_line = self.exterior_line(y,x,0,2)
        if x < self.Rq:
            a = self.a
            if top_x > x:
                high = min(top_x,self.Rq)
                y_line += a*self.R**(-a-1)*(scalar(y+self.Rq-high)**(-a-1)-scalar(y+self.Rq-x)**(-a-1))
            # At x=R the boundary term disappears, with a continuous first derivative.
        return 2*(x_line+y_line)

    def singular_lower(self,x0,x1,y0,y1):
        r0,r1 = x0+y0,x1+y1
        if r1 < self.Rq:
            xm,ym = (x0+x1)/2,(y0+y1)/2
            wx,wy = x1-x0,y1-y0
            z = xm+ym
            radial_point = r1 if 2*r0 < r1 else z
            scale_rad = self.con*scalar(radial_point)**(-2*self.a)
            slope_rad = -2*self.a*scale_rad/scalar(radial_point)
            radial_curv = (2*self.a)*(2*self.a+1)*self.con*scalar(r1)**(-2*self.a-2)
            args = [self.Rq-z,self.Rq+xm-ym,self.Rq+ym-xm]
            v = [self.tail(d,0) for d in args]
            g = [self.tail(d,1) for d in args]
            b = [(self.tail(d+(wx+wy)/2,2)/2).lower() for d in args]
            center = scale_rad+scalar(z-radial_point)*slope_rad+4*v[0]+2*v[1]+2*v[2]
            dx = slope_rad-4*g[0]+2*g[1]-2*g[2]
            dy = slope_rad-4*g[0]-2*g[1]+2*g[2]
            if radial_point==z:
                b[0] += radial_curv.lower()/8
            sums = (4*b[0]+2*b[1]+2*b[2], 4*b[0]-2*b[1]-2*b[2])
            net = []
            for tx,tx2,_ in BEZIER_ARB:
                net.append([self.c*(center+dx*scalar(wx)*tx+dy*scalar(wy)*ty+
                            sums[0]*(scalar(wx)**2*tx2+scalar(wy)**2*ty2)
                            +2*sums[1]*scalar(wx*wy)*tx*ty)
                            for ty,ty2,_ in BEZIER_ARB])
            return net
        if r0 > self.Rq and x0>0 and y0>0:
            min_val = self.exterior_value(x1,y1).lower()
            err = (self.exterior_xx(x0,y0,x1)*scalar(x1-x0)**2
                   +self.exterior_xx(y0,x0,y1)*scalar(y1-y0)**2)/8
            corners = [[(self.exterior_value(x,y)-err).lower() for y in (y0,y1)] for x in (x0,x1)]
            if sum(v for row in corners for v in row) >= 4*min_val:
                return [[self.c*((1-t)*((1-s)*corners[0][0]+s*corners[0][1])
                                +t*((1-s)*corners[1][0]+s*corners[1][1]))
                         for s in ELEVATE] for t in ELEVATE]
            return [[self.c*min_val]*4]*4
        lower = None
        if r0 < self.Rq:
            lower = (self.con*scalar(min(r1,self.Rq))**(-2*self.a)+4*self.tail(self.Rq-r0,0)
                     +2*self.tail(self.Rq+x1-y0,0)+2*self.tail(self.Rq+y1-x0,0)).lower()
        if r1 > self.Rq:
            ext = self.exterior_value(x1,y1).lower()
            lower = ext if lower is None else min(lower,ext)
        assert lower is not None
        return [[self.c*lower]*4]*4

    def check_mass(self):
        s = sum(v*(1 if i==j==0 else 4 if i==j or j==0 else 8)
                for (i,j),v in self.coeff.items())
        value = self.c*self.a*self.R**(2-self.a)/(2-self.a)+scalar(s*self.hq**2/2)
        if not value < scalar(self.bound):
            raise Rejected(f"C3 mass {value}; bound {self.bound}")
        print(f"C3 half_mass={value} bound={self.bound}",flush=True)

    def spline_net(self,i,j,x0,x1,y0,y1):
        bx,by = basis_net(x0-i,x1-i),basis_net(y0-j,y1-j)
        return bx.transpose()*self.local(i,j)*by

    def sliced_kernel(self,net,x0,x1,y0,y1,target):
        # Mean-value enclosure for the polynomial minorant, restricted to
        # the polygon obtained by clipping this rectangle to the diamond.
        # The lower affine-in-each-orthant expression is concave.
        cut=AXIS_END/self.hq
        corners=[(u,v) for u in (x0,x1) for v in (y0,y1) if u+v<=cut]
        corners.extend((u,cut-u) for u in (x0,x1) if y0<=cut-u<=y1)
        corners.extend((cut-v,v) for v in (y0,y1) if x0<=cut-v<=x1)
        weights=(1,3,3,1)
        middle=sum(weights[k]*weights[l]*net[k][l] for k in range(4) for l in range(4))/64
        du=[3*(net[k+1][l]-net[k][l]) for k in range(3) for l in range(4)]
        dv=[3*(net[k][l+1]-net[k][l]) for k in range(4) for l in range(3)]
        dx=(min(z.lower() for z in du),max(z.upper() for z in du))
        dy=(min(z.lower() for z in dv),max(z.upper() for z in dv))
        for u,v in corners:
            t=(u-x0)/(x1-x0)-Q(1,2)
            s=(v-y0)/(y1-y0)-Q(1,2)
            candidate=middle+scalar(t)*dx[int(t<0)]+scalar(s)*dy[int(s<0)]
            if not candidate>=target:
                return False
        return True

    def kernel_box(self,i,j,x0,x1,y0,y1,obstacle):
        S = self.spline_net(i,j,x0,x1,y0,y1)
        target = scalar(1+AXIS_CLEARANCE) if obstacle else ZERO
        r0,r1 = (x0+y0)*self.hq,(x1+y1)*self.hq
        if r0 >= self.Rq:
            return all(S[i,j]>=target for i in range(4) for j in range(4))
        mid = min(r1 if 2*r0 < r1 else (r0+r1)/2,self.Rq)
        value = scalar(mid)**(-self.a)
        slope = -self.a*value/scalar(mid)
        width_x,width_y = (x1-x0)*self.hq/3,(y1-y0)*self.hq/3
        net=[[S[k,l]+self.c*(value-self.Rpower+slope*scalar(r0+k*width_x+l*width_y-mid))
              for l in range(4)] for k in range(4)]
        if all(v>=target for row in net for v in row):
            return True
        if not obstacle:
            return all(v>=0 for v in S.entries())
        if r1>AXIS_END:
            return self.sliced_kernel(net,x0,x1,y0,y1,target)
        return False

    def operator_box(self,i,j,x0,x1,y0,y1):
        bx,by = basis_net(x0-i,x1-i),basis_net(y0-j,y1-j)
        px,ex,gx = self.pow_net(x0,x1)
        py,ey,gy = self.pow_net(y0,y1)
        d1,a1,b1 = self.strips(j)
        d2,a2,b2 = self.strips(i)
        horizontal = (px*d1)*by
        vertical = (py*d2)*bx
        error1 = (ex*a1+gx*b1)*by
        error2 = (ey*a2+gy*b2)*bx
        lb = self.singular_lower(x0*self.hq,x1*self.hq,y0*self.hq,y1*self.hq)
        for k in range(4):
            for l in range(4):
                smooth = horizontal[k,l]+vertical[l,k]-error1[0,l]-error2[0,k]
                if not self.scale*smooth+lb[k][l] >= 0:
                    return False
        return True

    def run(self,kind,max_depth):
        if kind=="C3":
            self.check_mass()
            return
        n = max(self.n+2,math.ceil(self.Rq/self.hq))
        nboxes = 0
        historical_depth = 0
        for i in range(n):
            for j in range(i+1):
                if kind=="C2" and (i+j)*self.hq>AXIS_END:
                    continue
                if (kind in ("C1","C4") and i+j>self.max_sum+4 and (i+j)*self.hq>=self.Rq):
                    continue
                if kind=="C4" and (i+j)*self.hq>=self.Rq and all(v.is_zero() for v in self.local(i,j).entries()):
                    continue
                queue = [(Q(i),Q(i+1),Q(j),Q(j+1),0)]
                while queue:
                    x0,x1,y0,y1,depth = queue.pop()
                    if kind=="C2" and (x0+y0)*self.hq>AXIS_END:
                        continue
                    if x1<=y0:
                        continue
                    nboxes += 1
                    historical_depth = max(historical_depth,depth)
                    box = i,j,x0,x1,y0,y1
                    passed = self.operator_box(*box) if kind=="C4" else self.kernel_box(*box,kind=="C2")
                    if passed:
                        continue
                    if depth>=max_depth:
                        print(f"{kind}: boxes={nboxes} depth={depth}",flush=True)
                        raise Rejected(f"{kind} unresolved box {box}")
                    x,y = (x0+x1)/2,(y0+y1)/2
                    queue.extend((lx,hx,ly,hy,depth+1) for lx,hx in ((x0,x),(x,x1))
                                 for ly,hy in ((y0,y),(y,y1)))
            if kind=="C4" and i%5==4:
                print(f"C4 progress i={i} boxes={nboxes} depth={historical_depth}",flush=True)
        print(f"{kind} PASS boxes={nboxes} max_depth={historical_depth}",flush=True)


def main():
    p = argparse.ArgumentParser()
    p.add_argument("certificate")
    p.add_argument("--check",choices=("C1","C2","C3","C4"),action="append")
    p.add_argument("--max-depth",type=int,default=17)
    args=p.parse_args()
    start=time.monotonic()
    try:
        instance=Check(json.loads(Path(args.certificate).read_text()))
        for kind in args.check or ["C3","C1","C2","C4"]:
            t=time.monotonic()
            instance.run(kind,args.max_depth)
            print(f"{kind} seconds={time.monotonic()-t:.3f}",flush=True)
    except Rejected as error:
        print(f"REJECT {error}",flush=True)
        return 1
    print(f"ACCEPT seconds={time.monotonic()-start:.3f}",flush=True)
    return 0


if __name__=="__main__":
    raise SystemExit(main())
