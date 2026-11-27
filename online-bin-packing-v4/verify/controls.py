"""Mutate complete copies of the v4 specification and require the intended diagnostic."""
from fractions import Fraction as F
from pathlib import Path
from tempfile import TemporaryDirectory
import os, shutil, subprocess, sys
work,checker=map(Path,sys.argv[1:])
target=Path('results/certificates').read_text().splitlines()[-1].split()[4]
constant=int(Path('results/additive').read_text().splitlines()[-1].split()[1])
def read(p):return [r.split() for r in p.read_text().splitlines()]
def write(p,rows):p.write_text(''.join(' '.join(map(str,r))+'\n' for r in rows))
names=('unbalanced','overfull','missing-cut','matched-pair','huge-weight','ceiling','LP-mass','closure','band-order','anchor-rule','anchor-discount','additive','tiny-credit')
for name in names:
    with TemporaryDirectory(dir=work) as tmp:
        d=Path(tmp);shutil.copytree('certificate',d,dirs_exist_ok=True)
        cert=Path('results/fixed-table-lp');claim=target;extra=[];env=dict(os.environ)
        env["V4_REQUIRED"]="1"
        expected={}
        if name=='unbalanced':
            p=read(d/'proportions');p[-1][2]=F(p[-1][2])/2;write(d/'proportions',p);msg='reserve balance'
        elif name=='overfull':
            edges=[F(q) for _,q in read(d/'bounds')];j=edges.index(F(1,3))+1
            p=read(d/'proportions');next(row for row in p if int(row[0])==j)[1]=250;write(d/'proportions',p)
            msg='reservation exceeds capacity';expected['GMP']='container or share'
        elif name=='missing-cut':
            z=read(d/'duals');i=next(i for i,r in enumerate(z) if F(r[0])==F(1,4))
            z[i-1][1]=z[i][1];z.pop(i);write(d/'duals',z);msg='scenario coverage'
        elif name=='matched-pair':
            edges=[F(q) for _,q in read(d/'bounds')]
            shares={(int(j),int(i)):F(q) for j,i,q in read(d/'proportions')}
            z=read(d/'duals')
            for r in z:
                x=F(r[0])
                if not F(1,3)<=x<F(1,2):continue
                k=next(j for j,v in enumerate(edges) if v<=x);delta=shares[k,2]
                if delta<1:
                    r[2:]=[F(1,2),1-delta/2,1];break
            else:raise ValueError('no special class')
            write(d/'duals',z);msg='matched pair'
        elif name=='huge-weight':
            extra=['--alter-weight'];msg='target exceeded';expected['GMP']='knapsack exceeds target'
        elif name=='ceiling':
            claim=str(F(target)-F(1,10**9));env['VERIFY_FIRST']=str(cert);msg='target exceeded';expected['GMP']='knapsack exceeds target'
        elif name=='LP-mass':
            z=read(cert)
            for r in z[1:]:r[0]=F(r[0])/2
            cert=d/'bad-lower';write(cert,z);msg='LP conic combination';expected['GMP']='fixed-table LP objective mismatch'
        elif name=='closure':
            (d/'closure').write_text('overflow-after-insertion\n');msg='tiny closure mode'
        elif name=='band-order':
            lines=read(d/'bands');write(d/'bands',[lines[0],*lines]);msg='band order'
        elif name=='anchor-rule':
            (d/'global-anchors').write_text('unbounded-discount\n');msg='global anchor rule'
        elif name=='anchor-discount':
            (d/'global-anchors').write_text('width-scaled 100000000\n');msg='global anchor discount'
        elif name=='additive':
            env['CLAIM_C']=str(constant-1);msg='additive mismatch'
        elif name=='tiny-credit':
            lines=read(d/'tiny-weights');lines[0][2]=F(9,10);write(d/'tiny-weights',lines);msg='tiny factor'
        args=[str(d/f) for f in ('bounds','proportions','duals')]+[claim]
        for engine in ('Fraction','GMP'):
            if engine=='Fraction' and name=='LP-mass':
                cmd=[sys.executable,'verify/lp.py',str(cert),args[0],args[1],str(d/'bands'),args[2],claim]
            elif engine=='Fraction':
                cmd=[sys.executable,'verify/exact.py',*args,'--bands',str(d/'bands'),*extra]
            else:
                if name=='LP-mass':env['VERIFY_LOWER']=str(cert)
                cmd=[str(checker),*args,str(d/'bands'),*extra]
            p=subprocess.run(cmd,env=env,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
            why=expected.get(engine,msg)
            if p.returncode==0 or why not in p.stdout:raise RuntimeError(f'{engine} {name} expected {why}: {p.stdout}')
            print(f'{engine} rejected {name} ({why})',flush=True)
