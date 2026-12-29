"""Laws with 29 classes and a symmetry of order 3 with 7 orbits and 8 fixed classes, five or six 3-cycles of sites.
Exhaustive check on the level of signs, then of cube roots. Masses are in units of 1/170: orbit <= 24, fixed class <= 8.
A row is a cycle, a column is an orbit; an entry is 3s (constant on the cycle) or s (sum s=+-1), with a cube root of 1 for the odd site."""
import itertools,time
import numpy as np
from collections import Counter
from scipy.optimize import linprog
T0=time.time()
DIR=[v for v in itertools.product((1,-1),repeat=6) if sum(v)==0 and v[5]==1]; assert len(DIR)==10
pairs=list(itertools.combinations(range(6),2)); V2=np.array([[v[i]*v[j] for v in DIR] for i,j in pairs],float)
def lp(A,b,cap,obj=None):
    r=linprog(np.zeros(len(cap)) if obj is None else obj,A_eq=A,b_eq=b,bounds=cap,method='highs'); return r if r.status==0 else None
def feasible(t,lo,tau=None):
    """t: 6x7 array of sums on the six triples; masses M (7) and fixed weights w (10).  tau: odd site of the last triple, or None"""
    A=[];b=[]
    for n,(i,j) in enumerate(pairs): A.append(list(t[i]*t[j])+list(9*V2[n])); b.append(-90)       # E t_i t_j = -9/17
    for i in range(6): A.append(list(t[i]**2)+[9]*10); b.append(450)
    A.append([1]*17); b.append(170)
    if tau is not None:                                                                           # E x_r t_i is the same for the three sites r of the last triple
        for r in (1,2):
            for i in range(6): A.append([(tau[j]==r)*t[5][j]*t[i][j]-(tau[j]==0)*t[5][j]*t[i][j] for j in range(7)]+[0]*10); b.append(0)
        for r in range(3): A.append([float(tau[j]==r) for j in range(7)]+[0]*10); b.append(45)
    return A,b,[(lo,24)]*7+[(0,8)]*10
def supports(t,lo,tau=None):
    "can exactly 8 of the 10 fixed classes be used?  Yes only if for some two of them w=0 is possible with the others >0"
    A,b,cap=feasible(t,lo,tau); r=lp(A,b,cap)
    if r is None: return []
    out=[]
    for z in itertools.combinations(range(10),2):
        c=[(0,0) if n-7 in z else q for n,q in enumerate(cap)]
        # maximise the smallest of the other weights
        A2=[list(a)+[0] for a in A]; U=[];
        for n in range(10):
            if n not in z: u=[0]*18; u[7+n]=-1; u[17]=1; U.append(u)
        r=linprog([0]*17+[-1],A_eq=A2,b_eq=b,A_ub=U,b_ub=[0]*8,bounds=c+[(None,8)],method='highs')
        if r.status==0 and -r.fun>1e-7: out.append((z,r.x))
    return out
# ---- every orbit constant on no cycle: all entries +-1, columns are directions
def zero_case():
    print('no orbit is constant on a cycle')
    # five cycles: last triple is split too, three groups by the odd site, sizes 2,2,3 (each group has mass 45, each orbit at most 24)
    P2=list(itertools.combinations_with_replacement(range(10),2)); P3=list(itertools.combinations_with_replacement(range(10),3)); D=np.array(DIR,float); good=Counter(); n=0
    def groups(g,k):   # N = sum M_j v_j equal in the groups, mass 45 each
        cols=[(v,a) for a,G in enumerate(g) for v in G]; A=[];b=[]
        for a in range(len(g)): A.append([float(c[1]==a) for c in cols]); b.append(45)
        for a in range(1,len(g)):
            for i in range(6): A.append([D[c[0]][i]*((c[1]==a)-(c[1]==0)) for c in cols]); b.append(0)
        return A,b,[(0,24)]*len(cols),cols
    keep=[]
    for x,y in itertools.combinations_with_replacement(P2,2):
        A,b,cap,_=groups((x,y),2)
        if lp(A,b,cap) is not None: keep.append((x,y))
    print('  five cycles: pairs of groups',len(P2)*(len(P2)+1)//2,'possible',len(keep))
    res=[]
    for x,y in keep:
        for z in P3:
            A,b,cap,cols=groups((x,y,z),3); U=[[float(c[0]==v) for c in cols] for v in range(10)]
            r=linprog(np.zeros(7),A_eq=A,b_eq=b,A_ub=U,b_ub=[45]*10,bounds=cap,method='highs')
            if r.status==0: 
                rng=[ (linprog([float(k==q) for q in range(7)],A_eq=A,b_eq=b,A_ub=U,b_ub=[45]*10,bounds=cap,method='highs').fun, -linprog([-float(k==q) for q in range(7)],A_eq=A,b_eq=b,A_ub=U,b_ub=[45]*10,bounds=cap,method='highs').fun) for k in range(7)]
                if min(b for a,b in rng)>1e-7: res.append((x,y,z,rng))          # every mass must be positive
    print('  possible direction patterns',len(res),'; masses fixed at 22.5 for the four orbits of the small groups in all of them:',all(abs(a-22.5)+abs(b-22.5)<1e-6 for r in res for a,b in r[3][:4]))
    # cube roots: rows orthogonal with the masses.  Normalise row 0 to 1.  B+C=22.5 are the two free masses
    left=0
    for x,y,z,rng in res:
        fx=[abs(b-a)<1e-6 for a,b in rng]
        assert sum(fx)==5,([DIR[c] for c in list(x)+list(y)+list(z)],rng)
        cols=list(x)+list(y)+list(z); u=[k for k in range(7) if not fx[k]]; sg=np.array([DIR[c] for c in cols]).T; rows=[]
        for i in range(1,5):
            ok=[]
            for f in itertools.product(range(3),repeat=7):
                n0=np.zeros(3); n1=np.zeros(3)        # coefficients of 1,w,w^2 : n0 + beta*n1, beta = mass of u[0] / 22.5
                for k in range(7):
                    s=sg[0,k]*sg[i,k]
                    if fx[k]: n0[f[k]]+=s
                    elif k==u[0]: n1[f[k]]+=s
                    else: n0[f[k]]+=s; n1[f[k]]-=s
                a=n0-n0[0]; c=n1-n1[0]                # need a+beta c=0 with 0<beta<1
                nz=[q for q in range(3) if c[q]]
                if not nz: good_=not a.any()
                else: be=-a[nz[0]]/c[nz[0]]; good_=1e-9<be<1-1e-9 and np.allclose(a+be*c,0)
                if good_: ok.append((f[u[0]],f[u[1]]))
            rows.append(ok)
        # the two free orbits must differ in some row, or in direction, or in the odd site (they are in the same group)
        if cols[u[0]]!=cols[u[1]] or any(p!=q for ok in rows for p,q in ok) and all(rows): left+=1
    print('  patterns in which the two free orbits can be different:',left)
    # six cycles: M <= 22.5, a column of mass 22.5 is orthogonal to all others; two directions have mass 45
    print('  six cycles: x.y of two different directions, values mod 3:',sorted({(sum(p*q for p,q in zip(v,w)))%3 for v in DIR for w in DIR if v!=w}))
# ---- exactly one orbit constant on every cycle
def one_case(c):
    first=np.array([3]+[1]*6); R=[]
    for z in range(7):
        for s in itertools.product((1,-1),repeat=7): r=np.array(s); r[z]*=3; R.append(r)
    R=np.array(R); Sg=np.where(abs(R)==1,R,0)
    def comp(G): return np.isin(G,(0,3,-3,6,-6))      # a sum of +-(cube roots) can be 0 only if the signed count is divisible by 3
    ok=comp(Sg@np.where(abs(first)==1,first,0)); R=R[ok]; Sg=Sg[ok]; Ad=comp(Sg@Sg.T); N=len(R); cnt=[0,0,0]; found=[]
    Q=[0]*N
    for i in range(N): Q[i]=sum(1<<int(j) for j in np.nonzero(Ad[i])[0] if j>i)
    def rec(chosen,cand,s):
        left=c-1-len(chosen)
        if left==0:
            cnt[0]+=1
            if c==6:
                if not s.any(): cnt[1]+=1; found.append(list(chosen))
            elif sorted(abs(s))==[1]*6+[3]: cnt[1]+=1; found.append(list(chosen))
            return
        if (abs(s)>3*left+(3 if c==5 else 0)).any(): return
        while cand:
            b=cand&-cand; cand^=b; i=b.bit_length()-1; rec(chosen+[i],cand&Q[i],s+R[i])
    rec([],(1<<N)-1,first.copy())
    print('one orbit constant on every cycle,',c,'cycles: rows',N,', sets of rows',cnt[0],', with balanced columns',cnt[1])
    seen=set(); out=Counter()
    for ch in found:
        t=np.vstack([first]+[R[i] for i in ch])
        if c==5: t=np.vstack([t,-t.sum(0)])
        t=t*np.where(t[5]>0,1,-1)
        k0=t[:c][np.lexsort(np.sort(t[:c],1).T[::-1])]; t=np.vstack([k0]+([t[5]] if c==5 else [])); key=tuple(sorted(map(tuple,t.T)))
        if key in seen: continue
        seen.add(key); t=np.array(key).T; ze=tuple(sorted(int(v) for v in (abs(t[:c])==3).sum(0)))
        if c==6: f=supports(t,15); out[ze,bool(lp(*feasible(t,15)) is not None),len(f)>0]+=1
        else:
            o=[j for j in range(7) if abs(t[5][j])==3][0]; six=[j for j in range(7) if j!=o]; hit=False; any_=False
            for a in six[1:]:
                r1=[j for j in six[1:] if j!=a]
                for b in r1[1:]:
                    tau=[None]*7; tau[six[0]]=tau[a]=0; tau[r1[0]]=tau[b]=1
                    for j in r1[1:]:
                        if j!=b: tau[j]=2
                    if lp(*feasible(t,15,tau)) is not None: any_=True; hit|=len(supports(t,15,tau))>0
            out[ze,any_,hit]+=1
    print('  different cases',len(seen)); 
    for k,v in sorted(out.items()): print('  constants per orbit',k[0],'| moments possible',k[1],'| with exactly 8 fixed classes',k[2],':',v)
# control: the conditions on the moments accept a pattern that is known to satisfy them
v=[(1,1,-1,-1,-1,1),(-1,-1,1,1,-1,1)]; p=[(1,-1,1,-1,-1,1),(-1,1,-1,1,-1,1)]
t=np.array([v[0],v[1],v[0],v[1],p[0],p[1],p[1]]).T; assert lp(*feasible(t,1,[0,0,1,1,2,2,2])) is not None and lp(*feasible(t,1,[0,0,1,2,1,2,2])) is None; print('control passed')
zero_case(); one_case(5); print('  time',round(time.time()-T0)); one_case(6); print('time',round(time.time()-T0),'s')
