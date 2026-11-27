#!/usr/bin/env python3
"""Independent continuum checker using interval means and rational power series."""
import argparse
from fractions import Fraction
from functools import lru_cache
import json
from math import ceil, comb, factorial, isqrt, lcm, prod
from pathlib import Path
from time import monotonic

from mpmath import iv

iv.dps = 61
BITS = 172
UNIT = 1 << BITS
Z = (0,0)
EXPANSION = Fraction(1, 1 << 28)
OBSTACLE = 1+EXPANSION


class Failure(Exception):
    pass


def pure(value):
    return iv.mpf(value.numerator)/value.denominator


def rational(value):
    v = Fraction(value)*UNIT
    return v.numerator//v.denominator, ceil(v)


def outward(endpoint, upper):
    neg, mantissa, exp, size = endpoint
    if size < 0:
        raise Failure("nonfinite interval")
    signed = -mantissa if neg else mantissa
    shift = exp+BITS
    if shift >= 0:
        return signed << shift
    return -((-signed) >> -shift) if upper else signed >> -shift


def fixed(interval):
    a,b = interval._mpi_
    return outward(a,False),outward(b,True)


def airy(interval):
    return iv.mpf([interval[0],interval[1]])/UNIT


def add(a,b):
    return a[0]+b[0],a[1]+b[1]


def sub(a,b):
    return a[0]-b[1],a[1]-b[0]


def mul(a,b):
    p = a[0]*b[0],a[0]*b[1],a[1]*b[0],a[1]*b[1]
    return min(p)>>BITS,-((-max(p))>>BITS)


def scale(a,number):
    return (a[0]*number,a[1]*number) if number>=0 else (a[1]*number,a[0]*number)


def divide(a,number):
    return a[0]//number,-((-a[1])//number)


def total(values):
    low,high = 0,0
    for a,b in values:
        low,high = low+a,high+b
    return low,high


def hull(a,b):
    return min(a[0],b[0]),max(a[1],b[1])


@lru_cache(maxsize=250000)
def power(arg,exponent):
    return pure(arg)**pure(exponent)


@lru_cache(maxsize=32)
def series_coefficients(a,b,c):
    # Here z is in [0,1/2]. Certify a uniform ratio bound for all
    # remaining terms before constructing their geometric majorant.
    count = 54
    ratio = (count+abs(a))*(count+abs(b))/(2*(count-abs(c))*count)
    if not (count>abs(c) and ratio<1):
        raise Failure("series ratio")
    coef = Fraction(1)
    vals = []
    for k in range(count):
        vals.append(rational(coef))
        coef *= (k+a)*(k+b)/((k+c)*(k+1))
    error = ceil(UNIT*abs(coef) / (2**count*(1-ratio)))
    return vals,error


def series(a,b,c,z):
    if not 0<=z<=Fraction(1,2):
        raise Failure("series argument")
    if not z:
        return iv.mpf(1)
    coeffs,error = series_coefficients(a,b,c)
    argument = rational(z)
    value = Z
    for coefficient in reversed(coeffs):
        value = add(coefficient,mul(value,argument))
    return airy((value[0]-error,value[1]+error))


@lru_cache(maxsize=10)
def connection(a,b,c):
    delta = c-a-b
    G = lambda t: iv.gamma(pure(t))
    return G(c)*G(delta)/(G(c-a)*G(c-b)),G(c)*G(-delta)/(G(a)*G(b))


def hyper(a,b,c,z):
    if z<=Fraction(1,2):
        return series(a,b,c,z)
    w = 1-z
    delta = c-a-b
    left,right = connection(a,b,c)
    return (left*series(a,b,1-delta,w)
            +right*power(w,delta)*series(c-a,c-b,1+delta,w))


@lru_cache(maxsize=65536)
def cubic_values(t):
    q = Fraction(1,6)
    return ((1-t)**3*q,(4-6*t*t+3*t**3)*q,(1+3*t+3*t*t-3*t**3)*q,t**3*q)


@lru_cache(maxsize=65536)
def cubic_slopes(t):
    return (-(1-t)**2/2,-2*t+3*t*t/2,Fraction(1,2)+t-3*t*t/2,t*t/2)


@lru_cache(maxsize=65536)
def basis(lower,upper):
    middle = (lower+upper)/2
    v = [rational(t) for t in cubic_values(middle)]
    low,high = cubic_values(lower),cubic_values(upper)
    ranges = [hull(rational(x),rational(y)) for x,y in zip(low,high)]
    low,high = cubic_slopes(lower),cubic_slopes(upper)
    slopes = [hull(rational(x),rational(y)) for x,y in zip(low,high)]
    for k,pos in [(1,Fraction(2,3)),(2,Fraction(1,3))]:
        if lower<=pos<=upper:
            slopes[k] = hull(slopes[k],rational(cubic_slopes(pos)[k]))
    return v,ranges,slopes


# Monomial coefficients of the four translates, scaled by 6.
CUBICS = ((1,-3,3,-1),(4,0,-6,3),(1,3,3,-3),(0,0,0,1))


@lru_cache(maxsize=65536)
def positive_controls(l,r):
    w=r-l
    data = []
    for cubic in CUBICS:
        co = [sum(cubic[j]*comb(j,k)*l**(j-k)*w**k for j in range(k,4))
              for k in range(4)]
        data.append([sum(co[k]*Fraction(comb(j,k),comb(3,k)) for k in range(j+1))
                     for j in range(4)])
    return data


@lru_cache(maxsize=50000)
def centered_basis(l,r):
    mid=(l+r)/2
    width=(r-l)/2
    return [[rational(sum(cubic[j]*comb(j,k)*mid**(j-k)*width**k for j in range(k,4))/6)
             for k in range(4)] for cubic in CUBICS]


def sliced_vertices(x,y,limit):
    a,b=x
    c,d=y
    vertices = [(u,v) for u in x for v in y if u+v<=limit]
    vertices.extend((u,limit-u) for u in x if c<=limit-u<=d)
    vertices.extend((limit-v,v) for v in y if a<=limit-v<=b)
    return vertices


def polynomial_lower(coeff):
    bound=coeff[0][0][0]
    tail=0
    for k in range(4):
        for l in range(4):
            if k+l>=3:
                a,b=coeff[k][l]
                tail+=min(0,a) if k%2==l%2==0 else -max(abs(a),abs(b))
    magnitude=lambda q:max(abs(q[0]),abs(q[1]))
    dx,dy,cross=magnitude(coeff[1][0]),magnitude(coeff[0][1]),magnitude(coeff[1][1])
    a,b=coeff[2][0][0],coeff[0][2][0]
    simple=min(0,a)+min(0,b)-dx-dy-cross

    def one_dimension(q,g):
        # Minimum of q*t^2-g*t on [0,1], rounded down.
        if q>0 and 2*q>=g:
            return -((g*g+4*q-1)//(4*q))
        return q-g

    best=simple
    if a>0 or b>0:
        ratios=[(1,1)]
        if a>0 and b>0:
            ratios.append((max(1,isqrt((a<<24)//b)),1<<12))
        for n,d in ratios:
            # Young's inequality with exact positive ratio n/d.
            ax=a-(cross*n+2*d-1)//(2*d)
            by=b-(cross*d+2*n-1)//(2*n)
            best=max(best,one_dimension(ax,dx)+one_dimension(by,dy))
    return bound+tail+best


class Certificate:
    def __init__(self,filename):
        data = json.loads(Path(filename).read_text())
        self.a,self.h,self.R,self.c,self.bound = (Fraction(data[k]) for k in ("alpha","h","R","c","bound"))
        if not (1<self.a<2 and self.h>0 and self.R>OBSTACLE and self.c>0):
            raise Failure("parameters")
        a = pure(self.a)
        # Use Gamma recurrence to evaluate all Gamma calls at positive arguments.
        self.constant = 8*iv.gamma(2-a)*iv.gamma(2*a)*iv.cos(iv.pi*a/2)**2/((a-1)*iv.gamma(1+a))
        if not self.constant>0:
            raise Failure("radial coefficient")
        self.singular_coeff = rational(self.c)
        self.factor = fixed(2*power(self.h,-self.a)/(a*(a-1)*(2-a)*(3-a)))
        self.radius_power = power(self.R,-self.a)
        self.array = {}
        self.canonical = {}
        for name,value in data["a"].items():
            i,j = map(int,name.split(","))
            if not (i>=j>=0 and name==f"{i},{j}"):
                raise Failure("coefficient index")
            fraction = Fraction(value)
            if fraction:
                self.canonical[i,j] = fraction
        self.den = lcm(*(q.denominator for q in self.canonical.values()))
        for (i,j),v in self.canonical.items():
            for u,w in ((i,j),(j,i)):
                for sx in (-1,1):
                    for sy in (-1,1):
                        self.array[sx*u,sy*w] = int(v*self.den)
        self.N = max((i for i,j in self.canonical),default=0)
        self.radial_support = max((i+j for i,j in self.canonical),default=0)

    def mass(self):
        a = pure(self.a)
        half = pure(self.c)*a*power(self.R,2-self.a)/(2-a)
        half += pure(Fraction(sum(self.array.values()),self.den)*self.h**2/2)
        if not half<pure(self.bound):
            raise Failure(f"C3 mass {half} fails {self.bound}")
        print(f"C3 PASS half_mass={half} bound={self.bound}",flush=True)

    @lru_cache(maxsize=10000)
    def local(self,i,j):
        return tuple(tuple(self.array.get((m,n),0) for n in range(j-1,j+3))
                     for m in range(i-1,i+3))

    @lru_cache(maxsize=None)
    def lines(self,j):
        result = []
        for n in range(j-1,j+3):
            data = {}
            for k in range(-self.N,self.N+1):
                A = self.array.get((k,n),0)
                if A:
                    for e,v in enumerate((1,-4,6,-4,1),-2):
                        data[k+e] = data.get(k+e,0)+v*A
            result.append(tuple((k,v) for k,v in data.items() if v))
        return result

    @lru_cache(maxsize=250000)
    def floored_power(self,d,slope=False):
        p = 3-self.a
        if d==0:
            return Z
        if not slope:
            return fixed(power(abs(d),p))
        value = fixed(pure(p)*power(abs(d),p-1))
        return value if d>0 else (-value[1],-value[0])

    @lru_cache(maxsize=160000)
    def knot_model(self,d,half_width):
        p=3-self.a
        f=self.floored_power(d)
        if abs(d)<=Fraction(5,2)*half_width:
            g=mul(self.floored_power(d,True),rational(half_width))
            a=sub(self.floored_power(d-half_width),sub(f,g))[1]
            b=sub(self.floored_power(d+half_width),add(f,g))[1]
            return (f,g,Z,Z),max(0,a,b),0
        ratio=half_width/d
        taylor=tuple(mul(f,rational(prod(p-j for j in range(k))*ratio**k/factorial(k))) for k in range(4))
        remainder=power(abs(d)-half_width,p-4)*pure(abs(prod(p-j for j in range(4)))*half_width**4/24)
        err=fixed(remainder)[1]
        return taylor,err,err

    @lru_cache(maxsize=10000)
    def knot_vectors(self,left,right):
        middle=(left+right)/2
        half=(right-left)/2
        return [self.knot_model(middle-k,half) for k in range(-self.N-2,self.N+3)]

    @lru_cache(maxsize=90000)
    def polynomials(self,j,left,right):
        knots=self.knot_vectors(left,right)
        result=[]
        for weights in self.lines(j):
            low=[0]*4
            high=[0]*4
            eps=0
            for k,w in weights:
                values,positive_error,negative_error=knots[k+self.N+2]
                if w>0:
                    eps+=w*negative_error
                    for m,(a,b) in enumerate(values):
                        low[m]+=w*a
                        high[m]+=w*b
                else:
                    eps-=w*positive_error
                    for m,(a,b) in enumerate(values):
                        low[m]+=w*b
                        high[m]+=w*a
            result.append(([divide(iv,self.den) for iv in zip(low,high)],divide((0,eps),self.den)))
        return result

    @lru_cache(maxsize=262144)
    def integral_tail(self,d,diff):
        # Integrate (R+s)^(-a-1) (d+s)^(-a-diff) over the positive ray.
        # Euler's integral and its connection around argument 1 are
        # evaluated by signed rational series with a geometric remainder.
        a,R,b = self.a,self.R,self.a+diff
        if d<=R:
            integral = power(d,1-b)*power(R,-a-1)*hyper(a+1,1,a+b+1,1-d/R)
        else:
            integral = power(R,-a)*power(d,-b)*hyper(b,1,a+b+1,1-R/d)
        factor = pure(prod(-a-k for k in range(diff)))
        return fixed(factor*integral/pure(a+b))

    @lru_cache(maxsize=262144)
    def power_radial(self,r,diff=False):
        a=self.a
        factor = pure(prod(-2*a-k for k in range(diff)))
        return fixed(factor*self.constant*power(r,-2*self.a-diff))

    def exterior_primitive(self,lower,upper,shift,p,q,opposite):
        # Integrate z^-p (shift +/- z)^-q. A binomial expansion integrated
        # termwise is written as a 2F1 power series on [0,1/2].
        if opposite:
            def small(z,s,t):
                return power(z,1-s)*power(shift,-t)*series(1-s,t,2-s,z/shift)/pure(1-s)
            half = shift/2
            if upper<=half:
                return small(upper,p,q)-small(lower,p,q)
            if lower>=half:
                return small(shift-lower,q,p)-small(shift-upper,q,p)
            return small(half,p,q)-small(lower,p,q)+small(half,q,p)-small(shift-upper,q,p)
        if shift==0:
            return (power(upper,1-p-q)-power(lower,1-p-q))/pure(1-p-q)
        if shift<0:
            lower,upper,shift,p,q = lower+shift,upper+shift,-shift,q,p

        def near(z):
            # Pfaff's form of the integrated binomial series at negative z/shift.
            return power(z,1-p)*power(shift+z,-q)*series(q,1,2-p,z/(shift+z))/pure(1-p)

        def far(z):
            return -power(shift+z,1-p-q)*series(p,p+q-1,p+q,shift/(shift+z))/pure(p+q-1)

        if upper<=shift:
            return near(upper)-near(lower)
        if lower>=shift:
            return far(upper)-far(lower)
        return near(shift)-near(lower)+far(upper)-far(shift)

    @lru_cache(maxsize=120000)
    def exterior_pair(self,x,y,b):
        p=self.a+1
        return (self.exterior_primitive(y,self.R,x+y,p,b,True),
                self.exterior_primitive(y,self.R,x-y,p,b,False))

    @lru_cache(maxsize=160000)
    def exterior_line(self,x,y,which):
        if y>=self.R:
            return Z
        a=self.a
        # Integration by parts eliminates q^-a - R^-a from the value and x
        # derivative. The endpoint terms cancel across the two rays.
        b = a if which=="value" else a+1
        u,v=self.exterior_pair(x,y,b)
        if which=="value":
            return fixed(u-v)
        if which=="x":
            return fixed(-pure(a)*(u-v))
        return fixed(-pure(a)*(u+v))

    @lru_cache(maxsize=262144)
    def exterior(self,x,y,which):
        if which=="y":
            return self.exterior(y,x,"x")
        if which=="x":
            return scale(add(self.exterior_line(x,y,"x"),self.exterior_line(y,x,"y")),2)
        return scale(add(self.exterior_line(x,y,"value"),self.exterior_line(y,x,"value")),2)

    def clipped_lower(self,u,v):
        x0,x1=u
        y0,y1=v
        r0,r1=x0+y0,x1+y1
        lower = None
        if r0<self.R:
            lower = total((self.power_radial(min(r1,self.R)),
                           scale(self.integral_tail(self.R-r0,0),4),
                           scale(self.integral_tail(self.R+x1-y0,0),2),
                           scale(self.integral_tail(self.R+y1-x0,0),2)))[0]
        if r1>self.R:
            value = self.exterior(x1,y1,"value")[0]
            lower = value if lower is None else min(lower,value)
        if lower is None:
            raise Failure("empty cutoff box")
        return mul(self.singular_coeff,(lower,lower))[0]

    def spline_model(self,i,j,x,y):
        vx=self.polynomials(j,*x)
        vy=self.polynomials(i,*y)
        bx=centered_basis(x[0]-i,x[1]-i)
        by=centered_basis(y[0]-j,y[1]-j)
        _,mx,_=basis(x[0]-i,x[1]-i)
        _,my,_=basis(y[0]-j,y[1]-j)
        loss=total(mul(coeff[1],v) for coeff,v in [*zip(vx,my),*zip(vy,mx)])
        net=[[mul(self.factor,total([*(mul(vx[b][0][k],by[b][l]) for b in range(4)),
                                     *(mul(vy[b][0][l],bx[b][k]) for b in range(4))]))
              for l in range(4)] for k in range(4)]
        return net,mul(self.factor,loss)[1]

    def add_interior(self,net,px,py):
        wx,wy=(px[1]-px[0])/2,(py[1]-py[0])/2
        cx,cy=(px[1]+px[0])/2,(py[1]+py[0])/2
        span=wx+wy
        R=self.R
        terms=[(self.power_radial,cx+cy,1,wx,wy),
               (self.integral_tail,R-cx-cy,4,-wx,-wy),
               (self.integral_tail,R+cx-cy,2,wx,-wy),
               (self.integral_tail,R+cy-cx,2,-wx,wy)]
        remainder=0
        for fun,center,weight,dx,dy in terms:
            values=[fun(center,k) for k in range(4)]
            eps=fun(center-span,4)
            remainder+=mul(eps,rational(self.c*weight*span**4/24))[1]
            for k in range(4):
                for l in range(4-k):
                    coeff=weight*self.c*dx**k*dy**l*comb(k+l,k)/factorial(k+l)
                    net[k][l]=add(net[k][l],mul(values[k+l],rational(coeff)))
        return remainder

    def add_exterior(self,net,x,y):
        corners=[self.exterior(u,v,"value") for u in x for v in y]
        # Coefficients of the bilinear interpolant, with both coordinates
        # normalized to [-1,1].
        for i in (0,1):
            for j in (0,1):
                terms=[scale(corners[2*k+l],(-1)**(i*(1-k)+j*(1-l)))
                       for k in (0,1) for l in (0,1)]
                net[i][j]=add(net[i][j],mul(self.singular_coeff,divide(total(terms),4)))
        # For a one-dimensional convex differentiable f, the secant gap
        # is at most width*(sup f' - inf f')/4. Apply on each tensor axis.
        error=0
        for symbol,segment in (("x",x),("y",y)):
            gradient_min=self.exterior(x[0],y[0],symbol)[0]
            gradient_max=self.exterior(x[1],y[1],symbol)[1]
            change=max(0,gradient_max-gradient_min)
            error+=mul((0,change),rational(self.c*(segment[1]-segment[0])/4))[1]
        return error

    def box_operator(self,i,j,x,y):
        px,py=tuple(t*self.h for t in x),tuple(t*self.h for t in y)
        net,rem=self.spline_model(i,j,x,y)
        if 0<px[0]+py[0] and px[1]+py[1]<self.R:
            rem+=self.add_interior(net,px,py)
            return polynomial_lower(net)>=rem
        lb=self.clipped_lower(px,py)
        if polynomial_lower(net)+lb>=rem:
            return True
        if px[0]+py[0]>self.R and px[0]>0 and py[0]>0:
            rem+=self.add_exterior(net,px,py)
            return polynomial_lower(net)>=rem
        return False

    def box_kernel(self,i,j,x,y,kind):
        q = self.local(i,j)
        if kind=="C1":
            if all(A>=0 for row in q for A in row):
                return True
            if (x[1]+y[1])*self.h>=self.R:
                cx,cy=positive_controls(x[0]-i,x[1]-i),positive_controls(y[0]-j,y[1]-j)
                if all(sum(cx[m][a]*cy[n][b]*q[m][n] for m in range(4) for n in range(4))
                       >=0 for a in range(4) for b in range(4)):
                    return True
        Bx,X,Dx = basis(x[0]-i,x[1]-i)
        By,Y,Dy = basis(y[0]-j,y[1]-j)
        calc = lambda a,b: divide(total(scale(mul(a[m],b[n]),q[m][n])
                                        for m in range(4) for n in range(4) if q[m][n]),self.den)
        center = calc(Bx,By)
        sx,sy = calc(Dx,Y),calc(X,Dy)
        lower,upper = (x[0]+y[0])*self.h,(x[1]+y[1])*self.h
        if lower>0 and upper<self.R:
            rad_value = fixed(pure(self.c)*(power((lower+upper)/2,-self.a)-self.radius_power))
            rad_slope = hull(fixed(-pure(self.a*self.c*self.h)*power(lower,-self.a-1)),
                             fixed(-pure(self.a*self.c*self.h)*power(upper,-self.a-1)))
            center = add(center,rad_value)
            sx,sy = add(sx,rad_slope),add(sy,rad_slope)
        else:
            rad_value = fixed(pure(self.c)*(power(upper,-self.a)-self.radius_power)) if upper<self.R else Z
            # Direct monotone bound for the non-smooth part.
            center = add(center,rad_value)
        wx,wy = rational((x[1]-x[0])/2)[1],rational((y[1]-y[0])/2)[1]
        err = ((max(abs(sx[0]),abs(sx[1]))*wx)>>BITS)+((max(abs(sy[0]),abs(sy[1]))*wy)>>BITS)+2
        if kind=="C1":
            return center[0]-err>=0
        target = rational(OBSTACLE)[1]
        if center[0]-err>=target:
            return True
        threshold=OBSTACLE/self.h
        if x[1]+y[1]<=threshold:
            return False
        mx,my=(x[0]+x[1])/2,(y[0]+y[1])/2
        return all(center[0]+mul(sx,rational(u-mx))[0]+mul(sy,rational(v-my))[0]>=target
                   for u,v in sliced_vertices(x,y,threshold))


    def run(self,kind,max_depth):
        if kind=="C3":
            self.mass()
            return
        edge = max(self.N+2,ceil(self.R/self.h))
        coverage = 0
        deepest = 0
        for j in range(edge):
            for i in range(j,edge):
                if kind=="C2" and (i+j)*self.h>OBSTACLE:
                    continue
                if kind in ("C1","C4") and (i+j)*self.h>=self.R:
                    if i+j>self.radial_support+4 or not any(v for row in self.local(i,j) for v in row):
                        continue
                stack = [(Fraction(i),Fraction(i+1),Fraction(j),Fraction(j+1),0)]
                while stack:
                    lx,hx,ly,hy,level=stack.pop()
                    if hx<=ly or (kind=="C2" and (lx+ly)*self.h>OBSTACLE):
                        continue
                    coverage += 1
                    deepest = max(deepest,level)
                    passed = (self.box_operator(i,j,(lx,hx),(ly,hy)) if kind=="C4"
                              else self.box_kernel(i,j,(lx,hx),(ly,hy),kind))
                    if passed:
                        continue
                    if level==max_depth:
                        raise Failure(f"{kind} unresolved {(i,j,lx,hx,ly,hy)} after {coverage} boxes")
                    if hx-lx>=hy-ly:
                        mx=(lx+hx)/2
                        stack.extend(((mx,hx,ly,hy,level+1),(lx,mx,ly,hy,level+1)))
                    else:
                        my=(ly+hy)/2
                        stack.extend(((lx,hx,my,hy,level+1),(lx,hx,ly,my,level+1)))
                if kind=="C4" and j==0 and i%8==7:
                    print(f"C4 progress j={j} i={i} boxes={coverage} depth={deepest}",flush=True)
            if kind=="C4" and (j<5 or j%5==4):
                print(f"C4 progress j={j} boxes={coverage} depth={deepest}",flush=True)
        print(f"{kind} PASS boxes={coverage} max_depth={deepest}",flush=True)


def main():
    p=argparse.ArgumentParser()
    p.add_argument("certificate")
    p.add_argument("--check",choices=("C1","C2","C3","C4"),action="append")
    p.add_argument("--max-depth",type=int,default=36)
    args=p.parse_args()
    start=monotonic()
    try:
        cert=Certificate(args.certificate)
        for condition in args.check or ("C3","C1","C2","C4"):
            t=monotonic()
            cert.run(condition,args.max_depth)
            print(f"{condition} seconds={monotonic()-t:.3f}",flush=True)
    except Failure as error:
        print(f"REJECT {error}",flush=True)
        return 1
    print(f"ACCEPT seconds={monotonic()-start:.3f}",flush=True)
    return 0


if __name__=="__main__":
    raise SystemExit(main())
