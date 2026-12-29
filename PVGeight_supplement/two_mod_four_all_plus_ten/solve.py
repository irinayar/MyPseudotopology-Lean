# all positive integer block sizes for the matrices in found*.json / g*.json, exact arithmetic; then Q>=0 test
import json,sys,itertools
from fractions import Fraction as F
import numpy as np, sympy as sp
pre=sys.argv[1]; tot={}
for p in range(1,9):
    try: d=json.load(open(f"{pre}{p}.json"))
    except FileNotFoundError: print("no",pre,p); continue
    for ns,L in d.items():
        n=int(ns)
        for q,cd in L:
            s=[[1-2*((c>>i)&1) for c in cd] for i in range(p)]
            m=p+q; M=sp.zeros(m,m)
            for i in range(m): M[i,i]=2
            for i in range(p):
                for j in range(q): M[i,p+j]=M[p+j,i]=s[i][j]
            z=sp.symbols(f"z0:{m}"); sol=list(sp.linsolve((M,-3*sp.ones(m,1)),*z))
            if not sol: print("no exact solution?",n,p,q); continue
            sol=sol[0]; fr=sorted(set().union(*[e.free_symbols for e in sol]),key=str); sols=[]
            assert sp.expand(sum(sol)-n)==0
            if not fr: sols=[tuple(sol)] if all(e.is_integer and e>0 for e in sol) else []
            elif len(fr)<=3:
                f=[sp.lambdify(fr,e*sp.Integer(1),"numpy") for e in sol]
                lin=[[F(int(sp.nsimplify(e.coeff(v)).p),int(sp.nsimplify(e.coeff(v)).q)) for v in fr]+[F(int(sp.nsimplify(e.subs({v:0 for v in fr})).p),int(sp.nsimplify(e.subs({v:0 for v in fr})).q))] for e in sol]
                den=12
                for v in itertools.product(range(1,n),repeat=len(fr)) if n**len(fr)<3e5 else []:
                    t=[sum(a*b for a,b in zip(r,v))+r[-1] for r in lin]
                    if all(x.denominator==1 and x>0 for x in t): sols.append(tuple(int(x) for x in t))
                if n**len(fr)>=3e5: print("TOO MANY",n,p,q,len(fr))
            else: print("free",len(fr),n,p,q)
            e=4/(n-2)
            Mf=np.array(M.tolist(),float)
            for v in sols:
                v=[int(x) for x in v]; D=np.sqrt(np.array(v,float)); w=np.linalg.eigvalsh((2-2*e)*np.eye(m)+e*np.outer(D,D)+2*Mf*np.outer(D,D))
                key=(tuple(sorted(map(tuple,[(v[i],)+tuple(sorted(v[p+j] for j in range(q) if s[i][j]==1)) for i in range(p)]))),tuple(sorted(map(tuple,[(v[p+j],)+tuple(sorted(v[i] for i in range(p) if s[i][j]==1)) for j in range(q)]))))
                tot.setdefault(n,{})[(p,q,key)]=(w[0]>-1e-9,tuple(v),tuple(cd))
for n in sorted(tot):
    g=[k for k,v in tot[n].items() if v[0]]; print("n",n,"solutions",len(tot[n]),"with Q>=0",len(g))
    if n>=46:
        for k in tot[n]: print("   ",tot[n][k][0],k[0],"x",k[1],"A sizes",tot[n][k][1][:k[0]],"B sizes",tot[n][k][1][k[0]:],"cols",tot[n][k][2])
