# the uniform law on all balanced patterns satisfies all equations of four30.c (coefficients read from the compiled program with one column)
# python four30_equations.py CLANG
import ctypes as ct,itertools as I
from fractions import Fraction as Q
from math import comb
t=open('four30.c').read()+'''
EX int coef(int t,const int*x,int*a,int*b,int*cells){k=1;T[0]=t;lo=0;hi=35;fixedclasses(0,0);for(int j=0;j<R;j++)s[j][0]=x[j];build(R);for(int r=0;r<m;r++){for(int i=0;i<n;i++)a[r*N+i]=A[r][i];b[r]=B[r];}for(int c=0;c<nc[R];c++)for(int j=0;j<=R;j++)cells[c*8+j]=P[cell0[R][c]][j];return m*1000+nc[R];}
'''
open('eqt.c','w').write(t)
import subprocess,os,sys
subprocess.run([sys.argv[1]]+'-O2 -march=native -fno-builtin -mno-stack-arg-probe -shared -nostdlib eqt.c -o eqt.dll'.split(),capture_output=True)
D=ct.CDLL(os.path.abspath('eqt.dll')); mv={}; fx={}
# sites 0-2, cycles 3-5 6-8 9-11 12-14, sites 15-17; patterns up to the sign: the majority on 0-2 is +
for c in I.combinations(range(18),9):
    x=[-1]*18
    for i in c: x[i]=1
    if sum(x[:3])<0: continue
    T=0 if x[0]==x[1]==x[2] else 1+x.index(-1); y=(T,)+tuple(sum(x[3+3*j:6+3*j]) for j in range(4))+tuple(x[15:])
    if all(abs(z)==3 for z in y[1:5]): fx[(T,)+tuple(z//3 for z in y[1:5])+y[5:]]=1
    else: mv[y]=mv.get(y,0)+1
C=comb(18,9)//2; w=Q(170,C); tot=None
print('moving',len(mv),'sum',sum(mv.values()),'fixed',len(fx),C)
def coef(y):
    a=(ct.c_int*(64*80))(); b=(ct.c_int*64)(); ce=(ct.c_int*(64*8))(); r=D.coef(y[0],(ct.c_int*7)(*y[1:]),a,b,ce); return r//1000,r%1000,a,b,ce
for y,num in mv.items():
    m,nc,a,b,ce=coef(y)
    if tot is None: tot=[Q(0)]*m
    assert num%3==0
    for r in range(m): tot[r]+=Q(num,3)*w*a[r*80]
cells=[tuple(ce[c*8:c*8+8]) for c in range(nc)]; assert sorted(cells)==sorted(fx) and nc==64
for r in range(m-1): tot[r]+=w*sum(a[r*80+1+c] for c in range(nc))
print('equations',m-1,'all satisfied',all(tot[r]==b[r] for r in range(m-1)))
