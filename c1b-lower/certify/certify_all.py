#!/usr/bin/env python3
"""Verify a full C_1b certificate bundle:  certify_all.py bundle.json --verifier arb|iv [--target T] [--procs 6]
Checks (1) every box certificate with the chosen independent verifier against the target,
       (2) exact coverage of the reduced domain (check_coverage.py).
Prints CERTIFIED  C_1b >= target  only if everything passes."""
import json, sys, os, time
from fractions import Fraction as Fr
from multiprocessing import Pool
sys.path.insert(0,os.path.dirname(os.path.abspath(__file__)))
def one(args):
    c,which,target,sub=args
    try:
        if c.get('type')=='infeasible':
            import infeas_check
            ok,val=(infeas_check.check_arb(c) if which=='arb' else infeas_check.check_iv(c))
            return ok,('infeasible',val)
        if which=='arb':
            import certify_arb; r,ok=certify_arb.verify(c,target,sub,verbose=False)
        else:
            import verify_mpmath; r,ok=verify_mpmath.verify(c,target,sub,verbose=False)
        return bool(ok),('bound',r['bound_lower'])
    except Exception as e:
        return False,('error',repr(e))
if __name__=="__main__":
    a=sys.argv[1:]; bundle=json.load(open(a[0]))
    which=a[a.index('--verifier')+1] if '--verifier' in a else 'arb'
    target=a[a.index('--target')+1] if '--target' in a else bundle['target']
    procs=int(a[a.index('--procs')+1]) if '--procs' in a else 6
    sub=int(a[a.index('--sub')+1]) if '--sub' in a else (32 if which=='arb' else 24)
    t0=time.time(); boxes=bundle['boxes']
    with Pool(procs) as P: res=P.map(one,[(c,which,target,sub) for c in boxes])
    nbad=0; mn=None
    for c,(ok,info) in zip(boxes,res):
        if not ok:
            nbad+=1
            if nbad<=10: print('FAILED box',c['box']['E'],c['modes']['2']['A'],c['modes']['2']['B'],info)
        if info[0]=='bound': mn=info[1] if mn is None else min(mn,info[1])
    import check_coverage
    bx=[c['box']['E']+c['modes']['2']['A']+c['modes']['2']['B'] for c in boxes]
    cov,msg=check_coverage.check(bx,Fr(bundle['domain_a']))
    ninf=sum(1 for c in boxes if c.get('type')=='infeasible')
    print(f"[{which}] boxes: {len(boxes)} ({ninf} infeasibility certs), failed: {nbad}, min certified box bound: {mn}")
    print(f"[{which}] coverage: {cov} -- {msg}")
    print(f"[{which}] subdivision per cell: {sub}");print(f"[{which}] time {time.time()-t0:.1f}s")
    if nbad==0 and cov and Fr(target)<Fr('0.380856'):
        print(f"[{which}] CERTIFIED: C_1b >= {target}")
    else:
        print(f"[{which}] NOT CERTIFIED")
        sys.exit(1)
