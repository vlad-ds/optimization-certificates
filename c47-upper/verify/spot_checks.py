#!/usr/bin/env python3
"""Compare closed forms with the original singular integral at fixed points."""
import argparse
from fractions import Fraction
import json
from pathlib import Path

from mpmath import mp

from verify_arb import Check, ctx


def exact(q):
    q=Fraction(q)
    return mp.mpf(q.numerator)/q.denominator


def basis(x):
    s=abs(x)
    if s<=1:
        return (4-6*s*s+3*s**3)/6
    return max(2-s,0)**3/6


def second(x):
    s=abs(x)
    if s<=1:
        return -2+3*s
    return max(0,2-s)


def third(x):
    s=abs(x)
    return mp.sign(x)*(3 if s<1 else -1 if s<2 else 0)


class Integrand:
    def __init__(self,data):
        self.a,self.R,self.h,self.c=(exact(data[key]) for key in ("alpha","R","h","c"))
        self.A={}
        for key,q in data["a"].items():
            i,j=map(int,key.split(","))
            v=exact(q)
            for x,y in ((i,j),(j,i)):
                for sx in (-1,1):
                    for sy in (-1,1):
                        self.A[sx*x,sy*y]=v
        self.N=max(abs(i) for i,j in self.A)

    def psi(self,r):
        return max(0,r**(-self.a)-self.R**(-self.a))

    def profile(self,y):
        return [(i,sum(self.A.get((i,j),0)*basis(y/self.h-j)
                       for j in range(int(mp.floor(y/self.h))-1,int(mp.floor(y/self.h))+3)))
                for i in range(-self.N,self.N+1)]

    def line_integral(self,x,y):
        a,R,h=self.a,self.R,self.h
        profile = [(i,w) for i,w in self.profile(y) if w]
        n=self.N+2
        breakpoints={abs(exact(k)*h-x) for k in range(-n,n+1)}
        breakpoints.add(x)
        if y<R:
            breakpoints.update((abs(R-y-x),abs(y-R-x)))
        T=max(breakpoints)+1
        bps=sorted(set(t for t in breakpoints if 0<t<T)|{T})
        r=x+y
        delta=bps[0]/2
        S0=sum(w*basis(x/h-i) for i,w in profile)
        P0=self.psi(r)
        v2=sum(w*second(x/h-i) for i,w in profile)/h**2
        v3=sum(w*(third((x+delta/2)/h-i)-third((x-delta/2)/h-i))
               for i,w in profile)/(6*h**3)

        weights=dict(profile)
        def kernel(z):
            w=z/h
            cell=int(mp.floor(w))
            return self.c*self.psi(abs(z)+y)+sum(weights[i]*basis(w-i)
                                                 for i in range(cell-1,cell+3) if i in weights)

        K0=self.c*P0+S0

        def near_zero(t):
            value=v2*t**2+v3*t**3
            if r<R:
                z=t*t/(r*r)
                # Cancel the constant in the even binomial sum before
                # evaluation. This avoids subtracting near-equal powers at 0.
                value += self.c*a*(a+1)*r**(-a)*z*mp.hyper(
                    [1,(a+2)/2,(a+3)/2],[mp.mpf("1.5"),2],z)
            return value

        def near_integral(z):
            if z==0:
                return mp.mpf(0)
            t=delta*z**8
            return near_zero(t)*8*t**(-a)/z

        def ordinary(t):
            return (kernel(x+t)+kernel(x-t)-2*K0)*t**(-1-a)

        local=mp.quad(near_integral,[0,1])
        finite=mp.quad(ordinary,[delta,*bps])
        far=-2*K0*T**(-a)/a
        return 2*(local+finite+far)

    def closed_spline(self,x,y):
        a,h=self.a,self.h
        p=3-a
        k=2/(a*(a-1)*(2-a)*(3-a)*h**a)
        def line(x,y):
            return sum(w*sum(coef*abs(x/h-i-j)**p
                             for j,coef in enumerate((1,-4,6,-4,1),-2))
                       for i,w in self.profile(y) if w)
        return k*(line(x,y)+line(y,x))


def main():
    p=argparse.ArgumentParser()
    p.add_argument("certificate",type=Path)
    args=p.parse_args()
    mp.dps=63
    ctx.prec=232
    data=json.loads(args.certificate.read_text())
    direct=Integrand(data)
    closed=Check(data)
    samples=[
        ("outside local minimum", "1.541724", "0.132603"),
        ("outside scan minimum", "869/1024", "837/1024"),
        ("inside scan minimum", "1393/1024", "177/1024"),
        ("near axis", "967/1024", "19/1024"),
        ("obstacle and spline knots", "19/32", "13/32"),
        ("near origin", "1/64", "1/128"),
        ("inside next to cutoff", "1", "649/1000"),
        ("outside next to cutoff", "1", "651/1000"),
        ("support edge", "9/4", "1/8"),
    ]
    error_limit=mp.mpf("1e-38")
    for tag,sx,sy in samples:
        u,v=Fraction(sx),Fraction(sy)
        x,y=exact(u),exact(v)
        r=u+v
        if r<closed.Rq:
            from verify_arb import scalar
            radial=closed.con*scalar(r)**(-2*closed.a)+4*closed.tail(closed.Rq-r,0)
            radial+=2*(closed.tail(closed.Rq+u-v,0)+closed.tail(closed.Rq+v-u,0))
        else:
            radial=closed.exterior_value(u,v)
        formula=direct.closed_spline(x,y)+direct.c*mp.mpf(radial.mid().str(69,radius=False))
        numeric=direct.line_integral(x,y)+direct.line_integral(y,x)
        difference=abs(formula-numeric)
        print(f"{tag} ({sx}, {sy}) AK={mp.nstr(formula,29)} absolute_difference={mp.nstr(difference,7)}",flush=True)
        if not difference<=error_limit*max(1,abs(formula)):
            raise RuntimeError(f"quadrature mismatch at {(sx,sy)}")
    print(f"QUADRATURE PASS points={len(samples)} tolerance=1e-38 relative_to_max(1,abs(AK))")


if __name__=="__main__":
    main()
