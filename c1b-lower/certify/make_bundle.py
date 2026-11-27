import json,glob,os,sys
d=sys.argv[1]; out=sys.argv[2]; tgt=sys.argv[3]
boxes=[json.load(open(p)) for p in sorted(glob.glob(os.path.join(d,'box_*.json')))]
for c in boxes:
    c.pop('target',None); c.pop('bound',None)
a=repr(2/3.141592653589793+1e-9)
json.dump(dict(problem="C_1b (Erdos minimum overlap) lower bound",target=tgt,domain_a=a,
   domain="E in [0,1/2], A2=int f cos(pi t) in [0,a], B2=int f sin(pi t) in [-a,a]",boxes=boxes),open(out,'w'))
print('bundle',out,len(boxes),'boxes',os.path.getsize(out)/1e6,'MB')
