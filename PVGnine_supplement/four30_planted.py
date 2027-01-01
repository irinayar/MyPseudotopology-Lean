# python four30_planted.py CLANG PROCESSES FIRST LAST
# planted test of four30.c: choose a table and weights, replace the right sides by the values of this table, switch off the sorting of rows, and go down only
# from the rows of this table (all rows are tried and tested as in the search). The table must be found.
import ctypes as ct,os,sys,random,subprocess,time
from multiprocessing import Pool
t=open('four30.c').read()
def rep(a,b):
    global t
    assert t.count(a)==1,a; t=t.replace(a,b)
rep('#define END(b) B[m++]=b;','#define END(b) B[m]=pb[m];m++;'); rep('static int A[M][N]','static int pb[M];static int A[M][N]')
rep('ok[r]++;if(r==R-1)','{int e=1;for(int i=0;i<k;i++)e&=s[r][i]==want[r*k+i];if(!e){ok[r]++;return;}}ok[r]++;if(r==R-1)'); rep('if(r==1&&idx++%parts!=part)return;',''); rep('static int pb[M];','static int pb[M],want[R*12];')
t+='''
EX void setb(const int*b,const int*x,int nx){for(int i=0;i<nx;i++)want[i]=x[i];for(int i=0;i<M;i++)pb[i]=b[i];}
EX int plant(int kk,const int*types,const int*x,const int*v,const int*u,int g,const int*gp,int h,int*b){k=kk;lo=0;hi=h;for(int i=0;i<k;i++)T[i]=types[i];fixedclasses(g,gp);for(int j=0;j<R;j++)for(int i=0;i<k;i++)s[j][i]=x[j*k+i];build(R);for(int r=0;r<m;r++){b[r]=0;for(int i=0;i<k;i++)b[r]+=A[r][i]*v[i];for(int c=0;c<nc[R];c++)b[r]+=A[r][k+c]*u[c];}return nc[R];}
'''
if __name__=='__main__':
    open('pl.c','w').write(t); subprocess.run([sys.argv[1]]+'-O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib pl.c -o pl.dll'.split(),check=True,stderr=subprocess.DEVNULL)
def job(a):
    seed=a; k,ty,b,l,h,G,x=make(seed); z=time.time(); D=ct.CDLL(os.path.abspath('pl.dll')); D.run.restype=ct.c_longlong; D.setb((ct.c_int*64)(*b),(ct.c_int*len(x))(*x),len(x)); o=(ct.c_int*(7*k*10))(); st=(ct.c_longlong*15)()
    n=D.run(k,(ct.c_int*k)(*ty),l,h,len(G)//8,(ct.c_int*max(1,len(G)))(*G),(ct.c_int*7)(),0,1,o,ct.c_longlong(7*k*10),st)
    return seed,k,int(n==1 and list(o[:7*k])==x),st[14]
import itertools as I
from four30_orbits import patterns as pats
cols={}
for t0 in range(4):
    for s in I.product((-3,-1,1,3),repeat=4):
        for o in I.product((-1,1),repeat=3):
            if (1 if t0 else 3)+sum(s)+sum(o)==0 and any(abs(z)==1 for z in s): cols.setdefault(t0,[]).append(s+o)
def make(seed):
    R=random.Random(seed); k=7+seed%4; ty=sorted([1,2,3]+[R.choice([1,2,3,0]) for _ in range(k-3)],key=lambda a:(a==0,a)); c=[R.choice(cols[a]) for a in ty]
    c=[x for a in (1,2,3,0) for x in sorted(y for y,b in zip(c,ty) if b==a)]
    cap={0:8,1:6,2:4,3:3}; v=[R.randint(1,cap[sum(abs(z)==3 for z in x[:4])]) for x in c]; u=[0]*64; G=[]; F=pats(); l,h={7:(24,35),8:(12,35),9:(0,24),10:(0,0)}[k]
    if k<9:
        for i in R.sample(range(64),30-3*k): u[i]=3 if k==7 else R.randint(2,5)
    elif k==9: u=[R.randint(1,8) for _ in range(3)]; G=sum(map(list,R.sample(F,3)),[])
    assert l<=sum(u)<=h
    x=[z for r in range(7) for z in (y[r] for y in c)]; D=ct.CDLL(os.path.abspath('pl.dll')); b=(ct.c_int*64)()
    D.plant(k,(ct.c_int*k)(*ty),(ct.c_int*(7*k))(*x),(ct.c_int*k)(*v),(ct.c_int*64)(*u),len(G)//8,(ct.c_int*max(1,len(G)))(*G),h,b); return k,ty,list(b),l,h,G,x
if __name__=='__main__':
    S=range(int(sys.argv[3]),int(sys.argv[4])); z=time.time(); tot={}
    with Pool(int(sys.argv[2])) as q:
        for seed,k,f,st in q.imap_unordered(job,S): a=tot.setdefault(k,[0,0,0]); a[0]+=1; a[1]+=f; a[2]+=st
    for k in sorted(tot): print('orbits',k,'tests',tot[k][0],'found',tot[k][1],'certificates used',tot[k][2])
    print(f'{time.time()-z:.0f} s')
