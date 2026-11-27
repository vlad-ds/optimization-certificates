#!/usr/bin/env python3
"""Convert the search's JSON summary line into an exact header for the verifiers."""
import json, sys
from fractions import Fraction
s = json.loads(open(sys.argv[1]).read().strip().splitlines()[-1])
tau = sys.argv[3] if len(sys.argv) > 3 else repr(s['tau'])
hdr = {
  "problem": "C13b lower bound: min hull area of disc + Reuleaux polygons (width 1)",
  "bodies": [int(x) for x in s['bodies'].split(',')],
  "KG": s['KG'], "MD": s['MD'],
  "tau": str(Fraction(tau)),
  "texcl": str(Fraction(s['texcl'])),
  "domain": [[str(Fraction(a)), str(Fraction(b))] for a, b in s['domain']],
  "param_order": "body0:(x,y); body b>0:(x,y,phi)",
  "search_stats": {k: s[k] for k in ('nodes','leaves','excluded','combo_leaves','tree_bytes','min_search_bound','maxdepth')},
}
json.dump(hdr, open(sys.argv[2], 'w'), indent=1)
print(json.dumps(hdr))
