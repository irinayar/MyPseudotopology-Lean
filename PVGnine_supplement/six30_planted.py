# python six30_planted.py CLANG PROCESSES FIRST LAST
# planted test of six30.c: choose a table of sums, masses and fixed classes, replace the right sides by the values of this table, switch off the sorting of rows,
# and go down only from the rows of this table (all rows are tried and tested as in the search). The table must be found.
import ctypes as ct,os,sys,random,subprocess,time,itertools
from multiprocessing import Pool
from six30_supports import E
t=open('six30.c').read()
def rep(a,b):
    global t
    assert t.count(a)==1,a; t=t.replace(a,b)
rep('#define END(b) B[m++]=b;','#define END(b) B[m]=pb[m];m++;'); rep('static int A[M][N]','static int pb[M],want[R*12];static int A[M][N]')
rep('ok[r]++;if(r==R-1)','{int e=1;for(int i=0;i<k;i++)e&=s[r][i]==want[r*k+i];if(!e){ok[r]++;return;}}ok[r]++;if(r==R-1)'); rep('if(r==1&&idx++%parts!=part)return;','')
t+='''
EX void setb(const int*b,const int*x,int nx){for(int i=0;i<nx;i++)want[i]=x[i];for(int i=0;i<M;i++)pb[i]=b[i];}
EX void plant(int kk,const int*types,const int*x,const int*v,const int*u,int g,const int*gp,int h,int*b){k=kk;lo=0;hi=h;for(int i=0;i<k;i++)T[i]=types[i];fixedclasses(g,gp);for(int j=0;j<R;j++)for(int i=0;i<k;i++)s[j][i]=x[j*k+i];build(R);for(int r=0;r<m;r++){b[r]=0;for(int i=0;i<k;i++)b[r]+=A[r][i]*v[i];for(int c=0;c<nc[R];c++)b[r]+=A[r][k+c]*u[cell0[R][c]];}}
'''
if __name__=='__main__':
    open('pl.c','w').write(t); subprocess.run([sys.argv[1]]+'-O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib pl.c -o pl.dll'.split(),check=True,stderr=subprocess.DEVNULL)
V=[s for s in itertools.product((-3,-1,1,3),repeat=6) if sum(s)==0 and s[0]>0 and sum(abs(x)==1 for x in s)>1]; CAP={2:4,3:6,4:8,5:8,6:6}; H={7:35,8:32,9:20,10:0}
def make(seed):
    r=random.Random(seed); k=7+seed%4; c=sorted(r.choice(V) for _ in range(k)); f=30-3*k; F=r.sample(E,f)
    v=[r.randint(1,CAP[sum(abs(z)==1 for z in x)]) for x in c]; u=[r.randint(1,3 if k==7 else 5) for _ in F]; assert sum(u)<=H[k]
    gp=[sum((e[j+1]>0)<<j for j in range(5)) for e in F]; x=[y[j] for j in range(1,6) for y in c]; I=lambda w:(ct.c_int*max(1,len(w)))(*w); b=(ct.c_int*64)()
    D=ct.CDLL(os.path.abspath('pl.dll')); D.plant(k,I([y[0] for y in c]),I(x),I(v),I(u),f,I(gp),H[k],b); return k,[y[0] for y in c],list(b),f,gp,x
def job(seed):
    k,ty,b,f,gp,x=make(seed); I=lambda w:(ct.c_int*max(1,len(w)))(*w); D=ct.CDLL(os.path.abspath('pl.dll')); D.run.restype=ct.c_longlong; D.setb(I(b),I(x),len(x)); o=(ct.c_int*(5*k*10))(); st=(ct.c_longlong*15)()
    n=D.run(k,I(ty),0,H[k],f,I(gp),(ct.c_int*5)(),(ct.c_int*5)(),0,1,o,ct.c_longlong(5*k*10),st); return k,int(n==1 and list(o[:5*k])==x),st[14]
if __name__=='__main__':
    z=time.time(); tot={}
    with Pool(int(sys.argv[2])) as q:
        for k,f,c in q.imap_unordered(job,range(int(sys.argv[3]),int(sys.argv[4]))): a=tot.setdefault(k,[0,0,0]); a[0]+=1; a[1]+=f; a[2]+=c
    for k in sorted(tot): print('orbits',k,'tests',tot[k][0],'found',tot[k][1],'certificates used',tot[k][2])
    print(f'{time.time()-z:.0f} s')
