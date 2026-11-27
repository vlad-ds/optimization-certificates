#!/usr/bin/env python3
"""Negative controls: each corrupted input MUST be rejected by BOTH verifiers.
Usage: negative_controls.py bundle.json"""
import json, sys, os, copy
from fractions import Fraction as Fr
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
import certify_arb, verify_mpmath, check_coverage, infeas_check
B=json.load(open(sys.argv[1])); T=B['target']
bound_boxes=[c for c in B['boxes'] if c.get('type')!='infeasible']
inf_boxes=[c for c in B['boxes'] if c.get('type')=='infeasible']
# the tightest box
res=[(certify_arb.verify(c,None,32,verbose=False)[0]['bound_lower'],i) for i,c in enumerate(bound_boxes)]
lb,i0=min(res); c0=bound_boxes[i0]
print(f"tightest box: E={c0['box']['E']} A2={c0['modes']['2']['A']} B2={c0['modes']['2']['B']}  arb bound {lb:.8f}")
def both(c,t):
    r=[]
    for name,fn,sub in [('arb',certify_arb.verify,32),('iv',verify_mpmath.verify,24)]:
        try: _,ok=fn(c,t,sub,verbose=False); r.append(bool(ok))
        except Exception as e: r.append(f'error:{type(e).__name__}')
    return r
tests=[]
tests.append(('genuine certificate at target (control: must ACCEPT)',c0,T,True))
tests.append(('inflated target = certified bound + 1e-6',c0,repr(lb+1e-6),False))
tests.append(('inflated target 0.381 (above the 0.3808586 construction)',c0,'0.381',False))
c=copy.deepcopy(c0); k=len(c['u'])//2; c['u'][k]=repr(float(Fr(c['u'][k]))+0.05); tests.append(('psi bump +0.05 at x=0 (breaks kappa >= even psi)',c,T,False))
c=copy.deepcopy(c0); c['k0']=repr(float(Fr(c['k0']))-1e-3); tests.append(('k0 lowered by 1e-3: kappa no longer dominates, verifier must detect it and charge delta~1e-3 (bound unchanged; control: ACCEPT)',c,T,True))
c=copy.deepcopy(c0); c['lam']=repr(float(Fr(c['lam']))+2e-3); tests.append(('bathtub level lam shifted +2e-3',c,T,False))
c=copy.deepcopy(c0); c['bm']=repr(-abs(float(Fr(c['bm'])))-1e-3); tests.append(('negative secant multiplier bm',c,T,False))
c=copy.deepcopy(c0); c['modes']['2']['kp']=repr(float(Fr(c['modes']['2']['kp']))*1.5); tests.append(('kp scaled by 1.5 (inconsistent kappa/secant data)',c,T,False))
c=copy.deepcopy(c0); c['box']['E']=[c['box']['E'][0],repr(float(Fr(c['box']['E'][1]))+0.1)]; tests.append(('box enlarged in E by 0.1 (same multipliers)',c,T,False))
allok=True
for name,c,t,expect in tests:
    r=both(c,t); passed=all(x is expect for x in r) if expect else all(x is not True for x in r)
    allok&=passed
    print(f"[{'PASS' if passed else 'FAIL'}] {name}: arb={r[0]} iv={r[1]} (expected {'accept' if expect else 'reject'})")
ck=copy.deepcopy(c0); ck['k0']=repr(float(Fr(ck['k0']))-1e-3)
r0=certify_arb.verify(c0,None,32,verbose=False)[0]; r1=certify_arb.verify(ck,None,32,verbose=False)[0]
p=(r1['delta']>9e-4); allok&=p
print(f"[{'PASS' if p else 'FAIL'}] k0-1e-3 detection: delta {r0['delta']:.3e} -> {r1['delta']:.3e}; bound {r0['bound_lower']:.9f} -> {r1['bound_lower']:.9f}")
# coverage negative control: drop one box
bx=[c['box']['E']+c['modes']['2']['A']+c['modes']['2']['B'] for c in B['boxes']]
ok,msg=check_coverage.check(bx[1:],Fr(B['domain_a'])); p=(not ok); allok&=p
print(f"[{'PASS' if p else 'FAIL'}] coverage with one box removed must fail: {ok} ({msg})")
try: ok,msg=check_coverage.check(bx,Fr('0.6366'))
except AssertionError as e: ok,msg=False,'rejected: '+str(e)
p=(not ok); allok&=p
print(f"[{'PASS' if p else 'FAIL'}] coverage with domain bound a=0.6366<2/pi must fail: {ok} ({msg[:60]})")
if inf_boxes:
    c=copy.deepcopy(inf_boxes[0]); c['lam']=repr(float(Fr(c['lam']))+1.0)
    r1=infeas_check.check_arb(c)[0]; r2=infeas_check.check_iv(c)[0]; p=(not r1 and not r2); allok&=p
    print(f"[{'PASS' if p else 'FAIL'}] corrupted infeasibility certificate (lam+1) rejected: arb={r1} iv={r2}")
    # a feasible box disguised as infeasible: take tightest bound box's coordinates with the infeasibility multipliers
    c=copy.deepcopy(inf_boxes[0]); c['box']=c0['box']; c['modes']={'2':dict(A=c0['modes']['2']['A'],B=c0['modes']['2']['B'])}
    r1=infeas_check.check_arb(c)[0]; r2=infeas_check.check_iv(c)[0]; p=(not r1 and not r2); allok&=p
    print(f"[{'PASS' if p else 'FAIL'}] feasible (optimum-containing) box claimed infeasible rejected: arb={r1} iv={r2}")
print('ALL NEGATIVE CONTROLS BEHAVED CORRECTLY' if allok else 'NEGATIVE CONTROL FAILURE')
