# python five30_exact.py FILES : the tables that five30.py leaves, with fractions
import sys,json,itertools as I
from fractions import Fraction as Q
def solve(A,B):                      # reduced row echelon form; returns (pivots, rows) or None
    M=[[Q(x) for x in r]+[Q(b)] for r,b in zip(A,B)]; n=len(A[0]); p=[]; r=0
    for c in range(n):
        i=next((i for i in range(r,len(M)) if M[i][c]!=0),None)
        if i is None: continue
        M[r],M[i]=M[i],M[r]; a=M[r][c]; M[r]=[x/a for x in M[r]]
        for i in range(len(M)):
            if i!=r and M[i][c]!=0: a=M[i][c]; M[i]=[x-a*y for x,y in zip(M[i],M[r])]
        p.append(c); r+=1
    if any(all(x==0 for x in m[:-1]) and m[-1]!=0 for m in M): return None
    return p,M[:r]
def equations(T,E,s):
    k,f=len(T),len(E); A=[]; B=[]; sg=lambda e,j:1 if j in e else -1
    for a in (1,2,3): A.append([int(t==a) for t in T]+[0]*f); B.append(15)
    A.append([3*(t==0) for t in T]+[1]*f); B.append(35)
    for j in range(5):
        A.append([3*(abs(x)==3) for x in s[j]]+[1]*f); B.append(35)
        for a in (1,2,3): A.append([(-1 if t==a else 1)*x for t,x in zip(T,s[j])]+[sg(e,j) for e in E]); B.append(-10)
        for l in range(j): A.append([x*y for x,y in zip(s[j],s[l])]+[3*sg(e,j)*sg(e,l) for e in E]); B.append(-30)
    return A,B
P=0; N=0; Z=0
for F in sys.argv[1:]:
    for (k,t,g),L in json.load(open(F)):
        T=sum(([i]*x for i,x in zip((1,2,3,0),t)),[]); E=[tuple(e) for e in g]; n=k+len(E)
        for s in L:
            N+=1; r=solve(*equations(T,E,s)); assert r is not None
            w={c:m[-1] for c,m in zip(*r) if all(m[d]==0 for d in range(n) if d not in r[0])}   # the weights that the equations determine
            if min(w.values())<=0: Z+=1; continue
            P+=1; assert len(w)==n; bad=0; ex=None
            for j,l in I.combinations(range(5),2):
                o=[i for i in range(k) if abs(s[j][i])==abs(s[l][i])==1]
                if sorted(w[i] for i in o)==[Q(15,4)]+[Q(15,2)]*(len(o)-1): bad+=1; ex=ex or (j,l)
            assert bad; print('types',T,'edges',E,'sums',s,'weights',' '.join(str(w[i]) for i in range(n)),'pairs of cycles with exactly one 15/4:',bad,'first',ex)
print('tables',N,'a determined weight is not positive',Z,'all weights positive, but the sums for two cycles cannot be equal',P)
