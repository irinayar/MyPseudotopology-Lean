#!/usr/bin/env python3
"""Verify mixed p/q congruence-lattice certificates using only exact stdlib arithmetic."""
from fractions import Fraction as F
from pathlib import Path
from math import prod
import argparse
import hashlib
import json
import sys

sys.set_int_max_str_digits(0)
HERE=Path(__file__).resolve().parent


def det(rows):
    a=[r[:] for r in rows]
    n=len(a); sign=1; previous=1
    for k in range(n-1):
        if not a[k][k]:
            j=next((j for j in range(k+1,n) if a[j][k]),None)
            if j is None:return 0
            a[k],a[j]=a[j],a[k];sign=-sign
        pivot=a[k][k]
        for i in range(k+1,n):
            for j in range(k+1,n):
                value=a[i][j]*pivot-a[i][k]*a[k][j]
                assert value%previous==0
                a[i][j]=value//previous
            a[i][k]=0
        previous=pivot
    return sign*a[-1][-1]


def logsmall(x):
    z=(F(x)-1)/(F(x)+1)
    a=2*sum((z**(2*k+1)/F(2*k+1) for k in range(80)),F(0))
    err=2*z**161/(F(161)*(1-z*z))
    return a,a+err


def verify(path):
    raw=path.read_bytes();c=json.loads(raw)
    D,s,t,h,Q=(c[k] for k in ['D','s','t','h','Q'])
    assert all(type(x) is int and x>0 for x in [D,s,t,h,Q])
    assert D>=100 and s>=2 and t>=2 and Q==3**(s*s)
    v=2**(t*t)
    assert v>=20*D*Q and D*D*v<min(3**((s+1)**2),2**((t+1)**2))
    for p in [2,3]:
        e=D
        while e%p==0:e//=p
        assert e!=1
    n=D;k=0
    while n%10==0:n//=10;k+=1
    assert n==1 and k>0
    l2,h2=logsmall(2);l54,h54=logsmall(F(5,4))
    Llo,Lhi=k*(3*l2+l54),k*(3*h2+h54)
    assert F(17,5)*Lhi*Lhi<Llo+t*t*l2
    assert Lhi+t*t*h2<6*Llo*Llo
    selected=c['selected_digits']
    assert len(selected)==h
    identifiers=[(d['prime'],d['j']) for d in selected]
    assert len(set(identifiers))==h
    Ns=[];weights=[]
    for d in selected:
        p,j,N=(d[k] for k in ['prime','j','N'])
        assert p in [2,3] and 1<=j<=(t if p==2 else s)
        assert N==2*(p**(2*j-1)//D)+1 and N>1
        Ns.append(N);weights.append(pow(p,(j-1)**2,Q))
    assert weights==c['weights']
    B=c['basis']
    assert len(B)==h and all(len(row)==h and all(type(v) is int for v in row) for row in B)
    if 'parent_certificate' in c:
        parent_raw=(path.parent/c['parent_certificate']).read_bytes()
        assert hashlib.sha256(parent_raw).hexdigest()==c['parent_sha256']
        prior=json.loads(parent_raw)['basis']
        for i,j,sign in c['exact_row_additions']:
            assert 0<=i<h and 0<=j<h and i!=j and sign in [-1,1]
            prior[i]=[x+sign*y for x,y in zip(prior[i],prior[j])]
        assert prior==B
    assert all(sum(v*w for v,w in zip(row,weights))%Q==0 for row in B)
    assert abs(det(B))==Q
    widths=[sum(abs(B[i][j]) for i in range(h)) for j in range(h)]
    assert widths==c['widths']
    alpha=[F(r-1,n) for r,n in zip(widths,Ns)]
    assert all(x>=0 for x in alpha)
    assert alpha==[F(*p) for p in c['alpha']]
    low=prod(max(F(0),1-x) for x in alpha)
    up=prod(1+x for x in alpha)
    E=(up-1)*(1-low)
    assert low==F(*c['lower']) and up==F(*c['upper']) and E==F(*c['E'])
    energy=F(4,3)*(1+F(5,D))*(1+E)
    return dict(file=path.name,sha256=hashlib.sha256(raw).hexdigest(),D=D,s=s,t=t,
                basis_dimension=h,determinant_abs_equals_u=True,all_memberships_checked=True,
                exact_width_and_variance_bound_checked=True,regular_admissible_height=True,
                window_3_4_to_6='PASS by independent rational logarithm enclosure',
                kappa_upper=[(1+E).numerator,(1+E).denominator],
                kappa_upper_below_1_7=E<F(7,10),
                energy_upper=[energy.numerator,energy.denominator],
                energy_upper_at_most_2_3=energy<=F(23,10),
                status='FULL ACTUAL FINITE ENERGY CERTIFICATE' if energy<=F(23,10) else 'VALID BUT INSUFFICIENT UPPER BOUND; NO REFUTATION')


def main():
    ap=argparse.ArgumentParser();ap.add_argument('files',nargs='*');args=ap.parse_args()
    paths=[Path(x) for x in args.files] if args.files else sorted(HERE.glob('joint*D*_s*_t*_h*.json'))
    assert paths
    results=[verify(p) for p in paths]
    out=dict(status='PASS: all listed integer bases and bounds independently verified',
             arithmetic='Python integers and Fraction only; no SymPy, GMP, floating arithmetic, or LLL used',cases=results)
    (HERE/'joint_verification.json').write_text(json.dumps(out,indent=2)+'\n')
    for r in results:
        print(r['file'],'PASS',r['status'])


if __name__=='__main__':main()
