import json,glob,os,sys
from fractions import Fraction as Fr
d=sys.argv[1]; boxes=[]
for p in sorted(glob.glob(os.path.join(d,'box_*.json'))):
    c=json.load(open(p)); E=c['box']['E']; A=c['modes']['2']['A']; B=c['modes']['2']['B']
    boxes.append(dict(file=os.path.basename(p),type=c.get('type','bound'),b=[float(Fr(x)) for x in E+A+B],bs=E+A+B))
tg=None
for p in glob.glob(os.path.join(d,'box_*.json')):
    c=json.load(open(p)); tg=c.get('target',tg)
json.dump(dict(target=tg,boxes=boxes),open(os.path.join(d,'index.json'),'w'),indent=0)
print(len(boxes),'boxes indexed')
