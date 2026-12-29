/* Row generator and canonical forms for search29.py.
   Windows: clang -O3 -fno-builtin -shared -nostdlib -o search29.dll search29.c ;  others: cc -O3 -shared -fPIC -o search29.so search29.c */
/* Symbols: 0..5 = zeta^e (orbit not constant on the cycle, sign (-1)^e), 6 = constant +, 7 = constant -.
   Columns 0..a-1 orbits of three classes, a..a+b-1 fixed classes (only 6,7).  gam[l]: entry of C inside cycle l. */
typedef unsigned long long u64;
#ifdef _WIN32
#define API __declspec(dllexport)
int _fltused=0;
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
void*memset(void*d,int c,u64 n){volatile char*p=d; while(n--)*p++=(char)c; return d;}
void*memcpy(void*d,const void*s,u64 n){volatile char*p=d; const char*q=s; while(n--)*p++=*q++; return d;}
#else
#define API
#endif
static signed char T[8][8][3];             /* contribution of an orbit column to the three entries */
static void init(void){ for(int e=0;e<8;e++)for(int p=0;p<8;p++)for(int k=0;k<3;k++){ int se=e<6?(e&1?-1:1):(e==6?1:-1), sp=p<6?(p&1?-1:1):(p==6?1:-1); int t=se*sp;
   T[e][p][k]= (e<6&&p<6)? t*(-1+4*(((e-p+6)*2)%3==k)) : (e>=6&&p>=6)? 3*t : t; } }
typedef struct{int a,b,w,r,k,g,cap,n; const signed char*P; const int*gam; signed char*out; signed char x[24]; int c[8][3]; int same[24]; int kk[9]; const double*lo,*hi; double rl[25],rh[25]; double cl[8][3],ch[8][3],tl,th;} S;
static int okrow(S*s){ int part[8];
  for(int l=0;l<s->r;l++){ int*c=s->c[l]; int m=((c[0]%4)+4)%4; int sm=(m==1), dm=(m==3); if(!sm&&!dm) return 0;
    { int x=c[0]-c[1],y=c[1]-c[2],z=c[2]-c[0]; /* |G|^2<=(d-45/8)(d'-45/8), d=3(a+b)/4-gam/4-b... in eighths */
      int d1=8*s->a-8*s->kk[l]-45,d2=8*s->a-8*s->kk[s->r]-45; if(2*(x*x+y*y+z*z)>d1*d2) return 0; }
    int n5=0,neg=0; for(int k=0;k<3;k++){ if(sm){ if(c[k]!=5&&c[k]!=1&&c[k]!=-3) return 0; n5+=c[k]==5; } else { if(c[k]!=3&&c[k]!=-1&&c[k]!=-5) return 0; neg+=c[k]==-5; } }
    if(sm&&n5){ if(s->gam[l]!=s->g) return 0; int o=0; for(int k=0;k<3;k++) o+=(c[k]==s->g); if(s->g==5? o!=3 : (n5!=1||o!=2)) return 0; }
    if(dm&&neg>1&&(s->gam[l]==-3||s->g==-3)) return 0;
    part[l]=sm; }
  return 1; }
static void go(S*s,int j,int k){
  if(j<=s->a&&s->a-j<k) return;
  int R=j<s->a?3*(s->a-j)+s->b:s->w-j;
  for(int l=0;l<s->r;l++)for(int q=0;q<3;q++) if(s->c[l][q]>5+R||s->c[l][q]<-5-R) return;
  if(s->lo){ double e=1e-5; /* weighted sums: every entry -10, constants 35 */
    double Q=j<s->a?s->rh[j]+s->rh[24]:s->rh[j]; if(s->tl>35+e||s->th+Q<35-e) return;
    for(int l=0;l<s->r;l++)for(int q=0;q<3;q++) if(s->cl[l][q]-Q>-10+e||s->ch[l][q]+Q<-10-e) return; }
  if(j==s->w){ if(!okrow(s)) return; if(s->n<s->cap) for(int i=0;i<s->w;i++) s->out[(long long)s->n*s->w+i]=s->x[i]; s->n++; return; }
  int fx=j>=s->a, lo=s->same[j]?s->x[j-1]:0; if(fx&&lo<6)lo=6;
  for(int e=lo;e<8;e++){ if(!fx&&e>=6&&k==0) break; if(j==0&&e>1&&e<6) continue; /* cube root on the new row */ s->x[j]=e;
    for(int l=0;l<s->r;l++){ int p=s->P[l*s->w+j]; if(fx){int t=e==p?1:-1; for(int q=0;q<3;q++)s->c[l][q]+=t;} else for(int q=0;q<3;q++)s->c[l][q]+=T[e][p][q]; }
    double sv[8][6],tl=s->tl,th=s->th; int W=s->lo!=0;
    if(W){ double L=s->lo[j],H=s->hi[j]; if(fx){s->tl+=L;s->th+=H;} else if(e>=6){s->tl+=3*L;s->th+=3*H;}
      for(int l=0;l<s->r;l++){ int p=s->P[l*s->w+j]; for(int q=0;q<3;q++){ sv[l][q]=s->cl[l][q]; sv[l][3+q]=s->ch[l][q]; int t=fx?(e==p?1:-1):T[e][p][q]; if(t>0){s->cl[l][q]+=t*L;s->ch[l][q]+=t*H;} else {s->cl[l][q]+=t*H;s->ch[l][q]+=t*L;} } } }
    go(s,j+1,k-(!fx&&e>=6));
    if(W){ s->tl=tl;s->th=th; for(int l=0;l<s->r;l++)for(int q=0;q<3;q++){s->cl[l][q]=sv[l][q];s->ch[l][q]=sv[l][3+q];} }
    for(int l=0;l<s->r;l++){ int p=s->P[l*s->w+j]; if(fx){int t=e==p?1:-1; for(int q=0;q<3;q++)s->c[l][q]-=t;} else for(int q=0;q<3;q++)s->c[l][q]-=T[e][p][q]; } } }
API int nextw(const signed char*P,int r,int a,int b,int k,const int*gam,signed char*out,int cap,const double*lo,const double*hi){
  init(); S s; s.a=a;s.b=b;s.w=a+b;s.r=r;s.k=k;s.g=gam[r];s.cap=cap;s.n=0;s.P=P;s.gam=gam;s.out=out;
  for(int l=0;l<8;l++)for(int q=0;q<3;q++)s.c[l][q]=0;
  for(int l=0;l<=r;l++) s.kk[l]=(gam[l]+a-b)/4;
  for(int j=0;j<s.w;j++){ s.same[j]=j>0&&j!=a; for(int l=0;l<r&&j;l++) if(P[l*s.w+j]!=P[l*s.w+j-1]) s.same[j]=0; }
  s.lo=lo; s.hi=hi; s.tl=s.th=0; for(int l=0;l<8;l++)for(int q=0;q<3;q++)s.cl[l][q]=s.ch[l][q]=0;
  if(lo){ /* rh[j]: what columns j.. can still add to one entry; the orbits' part up to a, the fixed classes in rh[24] and rh[j], j>=a */
    s.rh[s.w]=0; for(int j=s.w-1;j>=a;j--) s.rh[j]=s.rh[j+1]+hi[j]; s.rh[24]=s.rh[a]; double f=s.rh[a],u=0; for(int j=a-1;j>=0;j--){u+=3*hi[j]; s.rl[j]=u;} for(int j=0;j<a;j++) s.rh[j]=s.rl[j]; s.rl[24]=f; }
  go(&s,0,k); return s.n; }
static int nextperm(int*p,int n){int i=n-2; while(i>=0&&p[i]>p[i+1])i--; if(i<0)return 0; int j=n-1; while(p[j]<p[i])j--; int t=p[i];p[i]=p[j];p[j]=t; for(int x=i+1,y=n-1;x<y;x++,y--){t=p[x];p[x]=p[y];p[y]=t;} return 1;}
/* canonical form: row order, cube roots on rows, conjugation, column order, sign and cube root of columns */
API void canon(const signed char*P,int r,int a,int b,int*best){
  int p[8],w=a+b; for(int i=0;i<r;i++)p[i]=i; best[0]=1<<30; int N=1; for(int i=1;i<r;i++)N*=3;
  do for(int g=0;g<2;g++) for(int s=0;s<N;s++){ int sh[8],q=s; sh[0]=0; for(int i=1;i<r;i++){sh[i]=2*(q%3);q/=3;}
    int c[24]; for(int j=0;j<w;j++){ int v=0,base=-1,sg=0; for(int i=0;i<r;i++){ int e=P[p[i]*w+j]; 
          if(i==0) sg=e<6?(e&1):(e==7);
          if(e<6){ if(g)e=(6-e)%6; e=(e+sh[i]+3*sg)%6; if(base<0)base=e&~1; e=(e-base+6)%6; } else e=6+((e-6)^sg); v=v*8+e;}
      int u=j,lo=j<a?0:a; while(u>lo&&c[u-1]>v){c[u]=c[u-1];u--;} c[u]=v; }
    int lt=0; for(int j=0;j<w;j++){ if(c[j]<best[j]){lt=1;break;} if(c[j]>best[j])break; }
    if(lt) for(int j=0;j<w;j++)best[j]=c[j]; } while(nextperm(p,r)); }
