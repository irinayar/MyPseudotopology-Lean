#!/usr/bin/env python3
"""Discovery-only weighted L1 basis improvement by exact unimodular row additions."""
from pathlib import Path
from fractions import Fraction as F
from math import prod
import hashlib,json,sys,time
import numpy as np
from verify_joint import det

sys.set_int_max_str_digits(0)
p=Path(sys.argv[1]);raw=p.read_bytes();c=json.loads(raw)
B=[row[:] for row in c['basis']];h=c['h'];Ns=[d['N'] for d in c['selected_digits']]
A=np.array(B,dtype=float)/np.array(Ns,dtype=float)[None,:]
ops=[];start=time.monotonic()
for sweep in range(100):
    changed=False
    for i in range(h):
        old=np.abs(A[i]).sum();best=(old,None,None)
        for sign in [-1,1]:
            scores=np.abs(A[i][None,:]+sign*A).sum(axis=1);scores[i]=np.inf
            j=int(np.argmin(scores));score=float(scores[j])
            if score<best[0]-1e-14:best=(score,j,sign)
        if best[1] is not None:
            _,j,sign=best
            B[i]=[x+sign*y for x,y in zip(B[i],B[j])]
            A[i]=np.array(B[i],dtype=float)/np.array(Ns,dtype=float)
            ops.append([i,j,sign]);changed=True
    if not changed:break
assert abs(det(B))==c['Q']
assert all(sum(x*w for x,w in zip(row,c['weights']))%c['Q']==0 for row in B)
widths=[sum(abs(B[i][j]) for i in range(h)) for j in range(h)]
alpha=[F(r-1,n) for r,n in zip(widths,Ns)]
low=prod(max(F(0),1-a) for a in alpha);up=prod(1+a for a in alpha);E=(up-1)*(1-low)
assert E<=F(*c['E'])
pair=lambda x:[x.numerator,x.denominator]
c.update(basis=B,widths=widths,alpha=[pair(a) for a in alpha],lower=pair(low),upper=pair(up),E=pair(E),
         E_approx=float(E),epsilon_approx=float(sum(alpha)),max_alpha_approx=float(max(alpha)),
         parent_certificate=p.name,parent_sha256=hashlib.sha256(raw).hexdigest(),
         exact_row_additions=ops,l1_refinement_seconds=time.monotonic()-start,
         generator=c['generator']+'; floating weighted-L1 selection, exact unimodular row additions')
dest=p.with_name(p.stem+'_l1.json');dest.write_text(json.dumps(c,indent=2)+'\n')
print(dest.name,'row additions',len(ops),'E',float(E),'epsilon',float(sum(alpha)))
