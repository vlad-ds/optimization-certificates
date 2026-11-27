"""Every mutation must exit 1 with the same, specific diagnostic in both tools."""
from pathlib import Path
import subprocess
import sys
import tempfile

def main(c_binary):
    root=Path(__file__).resolve().parent
    def cert(target=80,lo=1,lo_den=100000,ell=0,mass=100,polys=('100 1 1 0',),den=100,end=16):
        return f"SSS1\n{den} {target} {lo} {lo_den} {end}\n{ell} 0 {mass}\n{len(polys)}\n"+'\n'.join(polys)+'\n'
    hat=('SSSH1\n4/5 1/100 8/1\n1\n1/1 1 1 0\n0/1 0/1\n'
         '3\n1/100\n1/8\n1/4\n1/2\n1/100\n')
    cases=[
        ('inflated','interior',cert(target=110)),
        ('negative-weight','weight',cert(polys=('-1 1 1 0',))),
        ('nonprimitive','primitive',cert(polys=('1 1 2 0',))),
        ('zero-leading','leading',cert(polys=('1 1 0 1',))),
        ('negative-leading','leading',cert(polys=('1 1 -1 1',))),
        ('duplicate','duplicate',cert(polys=('100 1 1 0','3 1 1 0'))),
        ('negative-L','L',cert(ell=-1)),
        ('wrong-mass','mass',cert(mass=99)),
        ('left-gap','left',cert(target=61,lo=9,lo_den=10,polys=('25 1 1 0',))),
        ('right-derivative','right',cert(target=-7600,polys=('3200 1 1 0',))),
        ('interior-grid-dip','interior',cert(target=70,polys=('200 1 1 0',))),
        ('trailing','trailing',cert()+'comment\n'),
        ('zero-denominator','denominator',cert(den=0)),
        ('negative-denominator','denominator',cert(lo_den=-1)),
        ('missing-x','missing-x',cert(polys=('100 1 1 -1',))),
        ('omitted-moment','format','SSS1 100 80 1 10000 16 0 3 100 2'),
        ('hat-root','roots',hat.replace('0/1 0/1','1/1 1/1')),
        ('hat-nodes','nodes',hat.replace('1/4\n1/2','1/8\n1/2')),
        ('hat-total','mass',hat.replace('3\n1/100','3\n1/99')),
        ('hat-negative','mass',hat[:-6]+'-1/100\n'),
        ('hat-trailing','trailing',hat+'0\n'),
        ('hat-inflated','interior',hat.replace('4/5','11/10')),
    ]
    with tempfile.TemporaryDirectory(dir=Path(c_binary).resolve().parent) as tmp:
        for name,reason,content in cases:
            path=Path(tmp)/'invalid.cert';path.write_text(content)
            for command in ([sys.executable,'-B',str(root/'verify_arb.py')],[c_binary]):
                check=subprocess.run(command+[str(path)],capture_output=True,text=True,timeout=90)
                if check.returncode!=1 or check.stdout.splitlines()[-1:]!=['REJECT '+reason]:
                    raise RuntimeError((name,command[0],check.returncode,check.stdout[-500:],check.stderr[-300:]))
            print('PASS control',name,reason,flush=True)
    print('PASS matched rejections',len(cases),'of',len(cases),'in each checker')
if __name__=='__main__': main(sys.argv[1])
