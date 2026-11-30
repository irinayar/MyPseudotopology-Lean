#!/usr/bin/env python3
"""Joint p+q selected-digit lattice generator; output separately verifiable."""
from pathlib import Path
from fractions import Fraction as F
from math import prod
import argparse
import importlib.util
import json
import sys
import time

import subprocess

sys.set_int_max_str_digits(0)
HERE = Path(__file__).resolve().parent


def determinant(a):
    a = [row[:] for row in a]
    n = len(a)
    previous = 1
    sign = 1
    for k in range(n-1):
        if not a[k][k]:
            i = next((i for i in range(k+1, n) if a[i][k]), None)
            if i is None:
                return 0
            a[k], a[i] = a[i], a[k]
            sign = -sign
        pivot = a[k][k]
        for i in range(k+1, n):
            for j in range(k+1, n):
                v = a[i][j]*pivot-a[i][k]*a[k][j]
                assert v % previous == 0
                a[i][j] = v//previous
            a[i][k] = 0
        previous = pivot
    return sign*a[-1][-1]


def pair(x):
    return [x.numerator, x.denominator]


def main():
    ap = argparse.ArgumentParser()
    ap.add_argument('D', type=int)
    ap.add_argument('s', type=int)
    ap.add_argument('t', type=int)
    ap.add_argument('h', type=int)
    args = ap.parse_args()
    D, s, t, h = args.D, args.s, args.t, args.h
    u, v = 3**(s*s), 2**(t*t)
    assert v >= 20*D*u and D*D*v < min(3**((s+1)**2), 2**((t+1)**2))
    candidates = []
    for p, top in [(2,t), (3,s)]:
        for j in range(1,top+1):
            N=2*(p**(2*j-1)//D)+1
            if N>1:
                candidates.append((N,p,j))
    selected = sorted(sorted(candidates, reverse=True)[:h], key=lambda z:(z[1], z[2]))
    assert len(selected) == h and selected[0][1] == 2
    lengths=[x[0] for x in selected]
    weights=[pow(p,(j-1)**2,u) for _,p,j in selected]
    inv=pow(weights[0],-1,u)
    initial=[[u]+[0]*(h-1)]
    initial.extend([[(-weights[i]*inv)%u]+[int(i==j) for j in range(1,h)] for i in range(1,h)])
    scale=[(max(lengths)+n-1)//n for n in lengths]
    a=[[row[j]*scale[j] for j in range(h)] for row in initial]
    print('starting',D,s,t,h,'Qbits',u.bit_length(),flush=True)
    start=time.monotonic()
    binary=HERE/'gmp_float_lll'
    if not binary.exists():
        subprocess.run(['g++','-O3','-std=c++17',str(HERE/'gmp_float_lll.cpp'),'-lgmpxx','-lgmp','-o',str(binary)],check=True)
    source=str(h)+' 3 4\n'+'\n'.join(' '.join(str(x) for x in row) for row in a)+'\n'
    with (HERE/f'gmp_float_D{D}_s{s}_t{t}_h{h}.log').open('w') as logfile:
        result=subprocess.run([str(binary)],input=source,text=True,stdout=subprocess.PIPE,
                              stderr=logfile,check=True)
    lines=result.stdout.splitlines()
    assert int(lines[0])==h and len(lines)==h+1
    reduced=[list(map(int,line.split())) for line in lines[1:]]
    assert all(len(row)==h for row in reduced)
    elapsed=time.monotonic()-start
    assert all(int(reduced[i][j])%scale[j]==0 for i in range(h) for j in range(h))
    basis=[[int(reduced[i][j])//scale[j] for j in range(h)] for i in range(h)]
    print('LLL complete',elapsed,flush=True)
    assert abs(determinant(basis))==u
    assert all(sum(x*w for x,w in zip(row,weights))%u==0 for row in basis)
    widths=[sum(abs(basis[i][j]) for i in range(h)) for j in range(h)]
    alpha=[F(r-1,n) for r,n in zip(widths,lengths)]
    lower=prod(max(F(0),1-x) for x in alpha)
    upper=prod(1+x for x in alpha)
    E=(upper-1)*(1-lower)
    out=dict(D=D,s=s,t=t,h=h,Q=u,selected_digits=[dict(prime=p,j=j,N=N) for N,p,j in selected],
             weights=weights,scales=scale,basis=basis,widths=widths,alpha=[pair(x) for x in alpha],
             lower=pair(lower),upper=pair(upper),E=pair(E),E_approx=float(E),epsilon_approx=float(sum(alpha)),
             max_alpha_approx=float(max(alpha)),generator_seconds=elapsed,
             generator='C++ GMP high-precision floating GSO LLL, exact integer row operations; proof uses independent exact checks only',
             conclusion='This is an upper bound for the full actual unweighted kappa minus 1 via selected digit factors.')
    dest=HERE/f'joint_gmp_float_D{D}_s{s}_t{t}_h{h}.json'
    dest.write_text(json.dumps(out,indent=2)+'\n')
    print('result',str(dest),'E',float(E),'epsilon',float(sum(alpha)),'maxalpha',float(max(alpha)),flush=True)


if __name__=='__main__':main()
