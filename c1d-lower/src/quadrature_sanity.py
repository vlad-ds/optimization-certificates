"""High-precision numerical check of the four-moment quadrature and its error-to-mass ratio."""
import mpmath as mp
mp.mp.dps=55
a=mp.mpf('-.24');step=mp.mpf(1)/32;b=a+step
za=mp.mpc('1.05','.6');zb=mp.mpc('2.2','-.5');other=mp.mpc('6.41','1.1')
kernel=lambda z,t:mp.exp(-2j*mp.pi*z*t)
def test(rho):
    J=lambda f:mp.quad(lambda t:rho(t)*f(t),[a,b])
    rhs=[J(lambda t:kernel(z,t)) for z in (za,zb)];mass=J(lambda t:1)
    def equations(x1,x2,v1,v2):
        d=[v1*kernel(z,x1)+v2*kernel(z,x2)-r for z,r in zip((za,zb),rhs)]
        return d[0].real,d[0].imag,d[1].real,d[1].imag
    mid=(a+b)/2
    x,y,p,q=mp.findroot(equations,(mid-step/(2*mp.sqrt(3)),mid+step/(2*mp.sqrt(3)),mass/2,mass/2),tol=mp.mpf('1e-45'))
    assert a<x<y<b and p>0 and q>0
    loss=mass-p-q
    assert loss>0 and max(abs(v) for v in equations(x,y,p,q))<mp.mpf('1e-40')
    vals=[-2j*mp.pi*z for z in (za,zb)];vals+=list(map(mp.conj,vals))
    B=sum(abs(v.imag) for v in vals);R=sum(abs(v.real) for v in vals)
    C=mp.cos(step*B/2);assert C>0
    A=mp.fprod(abs(v) for v in vals)*C*mp.exp(-step*R)/24
    bound=A*mass**5/10240
    ratio=mp.exp(mp.pi*abs(other.imag))*mp.fprod(abs(-2j*mp.pi*other-v)/abs(v) for v in vals)/C
    err=abs(J(lambda t:kernel(other,t))-p*kernel(other,x)-q*kernel(other,y))
    assert loss>=bound and err<=ratio*loss
    print('mass loss',mp.nstr(loss,12),'lower bound',mp.nstr(bound,12),'error/loss',mp.nstr(err/loss,12),'upper bound',mp.nstr(ratio,12))
test(lambda t:mp.mpf('.25'))
test(lambda t:mp.mpf('.5')+(t-a)/step)
