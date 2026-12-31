// clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib classes.c -o classes.dll      (the clang of a Lean toolchain works)
// the search of classes.py (twelve CLASSES with x_i=x_j, normalised to x_i=1): linear programs with inequalities found by enumeration of lattice points, and the log of all exclusions
#define EX __declspec(dllexport)
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
void*memcpy(void*d,const void*s,unsigned long long k){char*a=d;const char*b=s;while(k--)*a++=*b++;return d;}
void*memset(void*d,int c,unsigned long long k){char*a=d;while(k--)*a++=(char)c;return d;}
#include "../twelve_lattice.h"
#define N 12
#define MR 120
#define EPS 1e-7
/* unknowns d_x = 8 - v_x in [0,8].  Constraint k: r + a.d >= 0 (or = 0 if eq), integers */
/* kind: 0 bound, 1 group p[0], 2 special site p[0], 3 column p[0], 4 inequality with F = sum o6*(i,j,k1..k4) + sum uc*(column u) - k, 5 pair p[0],p[1] */
typedef struct { int kind,k,nu; int p[2]; int o6[6]; int u[12],uc[12]; } Src;
typedef struct { int a[N]; int r; int eq; Src s; } Con;
static Src CS; static long long lam[13]; static int lrow[13],nlam;
typedef struct { int m; Con c[MR]; double t[MR][N+1]; int nb[N]; int inb[MR]; double cost[N]; int bad; } Lp;
#define IX(i) ((i)?(i)+1:0)
#define HF(s,q,k) (45*((s)*(s)+(q))-90*(2*(k)+1)*(s)+170*(k)*((k)+1))
static ll npiv,ncert,nfail,nsep;
static void lpinit(Lp*L){ L->m=2*N; L->bad=0; for(int i=0;i<2*N;i++){ Con*c=&L->c[i]; for(int x=0;x<N;x++) c->a[x]=0; c->eq=0; c->s.kind=0; if(i<N){c->a[i]=1;c->r=0;} else {c->a[i-N]=-1;c->r=8;} for(int x=0;x<N;x++) L->t[i][x]=c->a[x]; L->t[i][N]=c->r; L->inb[i]=i<N?i:-1; }
  for(int j=0;j<N;j++){ L->nb[j]=j; L->cost[j]=1+0.37*((j*7)%12)/12.0+0.013*j; } }
static int certify1(Lp*L,const double*w0,int row,double sg,double SC){ /* sg*slack(row) = beta + sum alpha t */
  ll A[N],R=0; for(int x=0;x<N;x++) A[x]=0; ll l=(ll)(sg*SC); Con*c=&L->c[row]; if(sg<0&&!c->eq) return 0; for(int x=0;x<N;x++) A[x]+=l*c->a[x]; R+=l*c->r; nlam=0; if(c->s.kind){ lam[nlam]=l; lrow[nlam++]=row; }
  for(int j=0;j<N;j++){ double q=-w0[j]*SC; if(q>1e13||q<-1e13) return 0; l=(ll)rnd(q); c=&L->c[L->nb[j]]; if(l<0&&!c->eq) l=0; if(!l) continue; if(c->s.kind){ lam[nlam]=l; lrow[nlam++]=L->nb[j]; } for(int x=0;x<N;x++) A[x]+=l*c->a[x]; R+=l*c->r; }
  for(int x=0;x<N;x++) if(A[x]>0) R+=8*A[x]; return R<0; }
static int certify(Lp*L,const double*w0,int row,double sg){ static const double Z[4]={1048576.0,1073741824.0,4096.0,16.0}; for(int i=0;i<4;i++) if(certify1(L,w0,row,sg,Z[i])) return 1; return 0; }
static void pivot(Lp*L,int r,int j){ double p=L->t[r][j],q[N+1]; npiv++; /* s_r = b + sum a t -> t_j = (s_r - b - ...)/p */
  for(int k=0;k<=N;k++) q[k]=-L->t[r][k]/p; q[j]=1/p; double cj=L->cost[j]; for(int k=0;k<N;k++) if(k!=j){ L->cost[k]+=cj*q[k]; if(L->cost[k]<0&&!L->c[L->nb[k]].eq) L->cost[k]=0; } L->cost[j]=cj*q[j];
  int old=L->nb[j]; for(int i=0;i<L->m;i++){ if(i==r) continue; double f=L->t[i][j]; if(f==0) continue; L->t[i][j]=0; for(int k=0;k<=N;k++) L->t[i][k]+=f*q[k]; }
  for(int k=0;k<=N;k++) L->t[r][k]=0; L->t[r][j]=1; L->nb[j]=r; L->inb[r]=j; L->inb[old]=-1; for(int k=0;k<=N;k++) if(L->inb[old]>=0){} }
/* 1 feasible, 0 proved infeasible, 2 gave up */
static int lpsolve(Lp*L){ char sk[MR]; for(int i=0;i<MR;i++) sk[i]=0; for(int it=0;it<400;it++){ int r=-1; double best=-EPS; for(int i=0;i<L->m;i++) if(L->inb[i]<0&&!sk[i]){ double b=L->t[i][N],s=0; if(L->c[i].eq){ if(b>0) b=-b; if(b<-EPS){ r=i; break; } continue; } if(b<-EPS){ for(int k=0;k<N;k++) s+=L->t[i][k]*L->t[i][k]; b/=__builtin_sqrt(s+1e-9); if(b<best){best=b;r=i;} } }
    if(r<0) return 1; double sg=(L->c[r].eq&&L->t[r][N]>0)?-1:1; int j=-1; double rt=1e300; for(int k=0;k<N;k++) if(!L->c[L->nb[k]].eq){ double a=sg*L->t[r][k]; if(a>1e-6){ double z=L->cost[k]/a; if(z<rt-1e-12||(z<rt+1e-12&&a>__builtin_fabs(L->t[r][j]))){rt=z;j=k;} } }
    if(j<0){ double w[N]; for(int k=0;k<N;k++) w[k]=sg*L->t[r][k]; if(certify(L,w,r,sg)){ncert++;return 0;} nfail++; sk[r]=1; continue; }
    pivot(L,r,j); } nfail++; return 2; }
static void drop(Lp*L){ /* remove loose rows */ int m=2*N; for(int i=2*N;i<L->m;i++){ if(L->c[i].eq||L->inb[i]>=0||L->t[i][N]<0){ if(m!=i){ L->c[m]=L->c[i]; for(int k=0;k<=N;k++) L->t[m][k]=L->t[i][k]; L->inb[m]=L->inb[i]; if(L->inb[m]>=0) L->nb[L->inb[m]]=m; } m++; } } L->m=m; }
static int addcon(Lp*L,const int*a,int r,int eq){ if(L->m>=MR){ drop(L); if(L->m>=MR) return 0; } int i=L->m++; Con*c=&L->c[i]; for(int x=0;x<N;x++) c->a[x]=a[x]; c->r=r; c->eq=eq; c->s=CS; L->inb[i]=-1; double*t=L->t[i]; for(int k=0;k<=N;k++) t[k]=0; t[N]=r; for(int x=0;x<N;x++) if(a[x]){ if(L->inb[x]>=0) t[L->inb[x]]+=a[x]; else for(int k=0;k<=N;k++) t[k]+=a[x]*L->t[x][k]; } return 1; }
static void getd(Lp*L,double*d){ for(int x=0;x<N;x++) d[x]=L->inb[x]>=0?0:L->t[x][N]; }
static ll nreb;
static int rebuild(Lp*L){ static Lp X; X.m=L->m; for(int i=0;i<L->m;i++) X.c[i]=L->c[i]; int m=X.m; lpinit(L); nreb++; Src sv=CS; for(int e=1;e>=0;e--) for(int i=2*N;i<m;i++) if(X.c[i].eq==e){ int dup=0; for(int k=2*N;k<L->m&&!dup;k++){ Con*c=&L->c[k]; if(c->eq!=e||c->r!=X.c[i].r) continue; int x=0; while(x<N&&c->a[x]==X.c[i].a[x]) x++; dup=x==N; } if(dup) continue; CS=X.c[i].s; addcon(L,X.c[i].a,X.c[i].r,e); if(e){ int s=lpsolve(L); if(s!=1){ CS=sv; return s; } } } CS=sv; return lpsolve(L); }
/* memory of inequalities found for a column T; an inequality is used again only if all its other ordinary columns are present */
#ifndef MEM
#define MEM 64
#endif
typedef struct { int a[N]; int r; Src s; } Cut;
static Cut CM[4096][MEM]; static int cn[4096],cp[4096]; static int curT=-1; static int colT[13]; static int present[4096]; static ll nmem;
/* columns: actual bits */
static int bits[18][N]; static int nc;
static int HMUL=1; static int MC=24; static ll CAP=3000;
static int separate(Lp*L){ int n0=(nc>17?17:nc)-1,n1=n0+1; double d[N],v[N]; getd(L,d); for(int x=0;x<N;x++) v[x]=8-d[x]; static double M[NM*NM],K[NM*NM],t[NM]; nsep++;
  for(int i=0;i<n1;i++)for(int j=0;j<n1;j++){ double e=i==n0&&j==n0?170:(i==n0||j==n0)?-90:i==j?90:45; for(int x=0;x<N;x++){ int bi=i==n0?-1:bits[IX(i)][x],bj=j==n0?-1:bits[IX(j)][x]; e-=v[x]*bi*bj; } M[i*n1+j]=e; }
  for(int i=0;i<n1;i++) t[i]=0; t[n0]=0.5; static int O_[64*NM]; static double V_[64]; ll nd; int r=-1; double sv=0; for(int x=0;x<N;x++) sv+=v[x]; double Q=(170-sv)/4; if(HMUL>1){ for(int i=0;i<n1;i++)for(int j=0;j<n1;j++) M[i*n1+j]+=(HMUL-1)*(i==n0&&j==n0?170.:(i==n0||j==n0)?-90.:i==j?90.:45.); Q=(170*HMUL-sv)/4; } static const double DE[8]={1e-3,.3,1.5,6,20,60,150,400}; int e; for(e=0;e<8;e++){ for(int i=0;i<n1*n1;i++) K[i]=M[i]; for(int i=0;i<n1;i++) K[i*n1+i]+=DE[e]; r=enumerate(n1,K,t,Q+(e?DE[e]*8:0),O_,V_,MC,CAP,&nd); if(r>=0) break; }
  if(r<=0) return 0; int ad=0; for(int q=0;q<r;q++){ int*o=O_+q*n1; ll s=0,sq=0,k=o[n0]; int big=0; for(int i=0;i<n1;i++) if(o[i]>200||o[i]<-200) big=1; if(big) continue; for(int i=0;i<n0;i++){ s+=o[i]; sq+=(ll)o[i]*o[i]; } ll H=HF(s,sq,k); int a[N]; ll R=H*HMUL; double sl; for(int x=0;x<N;x++){ ll F=-k; for(int i=0;i<n0;i++) F+=o[i]*bits[IX(i)][x]; ll T=F*(F-1); if(T>1000000) {big=1;break;} a[x]=(int)T; R-=8*T; } if(big||R>1000000000||R<-1000000000) continue; sl=(double)R; for(int x=0;x<N;x++) sl+=a[x]*d[x]; if(sl<-1e-4){ CS.kind=4; CS.k=(int)k; CS.nu=0; CS.o6[0]=o[0]; CS.o6[1]=0; for(int i=1;i<5;i++) CS.o6[i+1]=o[i]; for(int i=5;i<n0;i++) if(o[i]){ CS.u[CS.nu]=colT[i-5]; CS.uc[CS.nu++]=o[i]; } if(addcon(L,a,(int)R,0)) ad++;
      } }
  return ad; }
/* inequalities (d) from the eigenvectors with negative eigenvalues of the matrix of the other patterns: multiples of the vector are rounded to integers */
static int EI=0; static ll neig;
static int eigcut(Lp*L){ int n0=nc-1,n1=nc; if(n1>18) return 0; double d[N],v[N]; getd(L,d); for(int x=0;x<N;x++) v[x]=8-d[x]; static double M[19][19],V[19][19];
  for(int i=0;i<n1;i++)for(int j=0;j<n1;j++){ double e=HMUL*(i==n0&&j==n0?170:(i==n0||j==n0)?-90:i==j?90:45); for(int x=0;x<N;x++){ int bi=i==n0?-1:bits[IX(i)][x],bj=j==n0?-1:bits[IX(j)][x]; e-=v[x]*bi*bj; } M[i][j]=e; V[i][j]=i==j; }
  for(int sw=0;sw<12;sw++){ double of=0; for(int p=0;p<n1;p++) for(int q=p+1;q<n1;q++) of+=M[p][q]*M[p][q]; if(of<1e-3) break; for(int p=0;p<n1;p++) for(int q=p+1;q<n1;q++){ double a=M[p][q]; if(a<1e-9&&a>-1e-9) continue; double th=(M[q][q]-M[p][p])/(2*a),t=(th>=0?1:-1)/(__builtin_fabs(th)+__builtin_sqrt(th*th+1)),c=1/__builtin_sqrt(t*t+1),s=t*c;
      for(int k=0;k<n1;k++){ double x=M[k][p],y=M[k][q]; M[k][p]=c*x-s*y; M[k][q]=s*x+c*y; } for(int k=0;k<n1;k++){ double x=M[p][k],y=M[q][k]; M[p][k]=c*x-s*y; M[q][k]=s*x+c*y; } for(int k=0;k<n1;k++){ double x=V[p][k],y=V[q][k]; V[p][k]=c*x-s*y; V[q][k]=s*x+c*y; } } }
  int ad=0; static const double SC[9]={1.5,2.2,3.2,4.5,6.5,9.5,14,24,45}; for(int e=0;e<n1;e++) if(M[e][e]<-0.05){ double bv=-1e-3; int bo[19],bk=0,ok=0; for(int q=0;q<9;q++) for(int sg=-1;sg<2;sg+=2){ int o[19]; ll s=0,sq=0; for(int i=0;i<n0;i++){ o[i]=(int)rnd(sg*SC[q]*V[e][i]); s+=o[i]; sq+=(ll)o[i]*o[i]; } if(!sq) continue; ll k0=(ll)rnd(sg*SC[q]*V[e][n0]);
        for(ll k=k0-1;k<=k0+1;k++){ double sl=(double)HMUL*HF(s,sq,k); for(int x=0;x<N;x++){ ll F=-k; for(int i=0;i<n0;i++) F+=o[i]*bits[IX(i)][x]; sl-=v[x]*(double)(F*(F-1)); } sl/=(sq+1); if(sl<bv-1e-9){ bv=sl; bk=(int)k; ok=1; for(int i=0;i<n0;i++) bo[i]=o[i]; } } }
      if(!ok) continue; ll s=0,sq=0,k=bk; for(int i=0;i<n0;i++){ s+=bo[i]; sq+=(ll)bo[i]*bo[i]; } ll R=HMUL*HF(s,sq,k); int a[N],big=0; for(int x=0;x<N;x++){ ll F=-k; for(int i=0;i<n0;i++) F+=bo[i]*bits[IX(i)][x]; ll T=F*(F-1); if(T>1000000){big=1;break;} a[x]=(int)T; R-=8*T; } if(big||R>1000000000||R<-1000000000) continue;
      CS.kind=4; CS.k=bk; CS.nu=0; CS.o6[0]=bo[0]; CS.o6[1]=0; for(int i=1;i<5;i++) CS.o6[i+1]=bo[i]; for(int i=5;i<n0;i++) if(bo[i]){ CS.u[CS.nu]=colT[i-5]; CS.uc[CS.nu++]=bo[i]; } if(addcon(L,a,(int)R,0)) ad++; }
  neig+=ad; return ad; }
static int recall(Lp*L,int T){ double d[N]; getd(L,d); int ad=0; for(int q=0;q<cn[T];q++){ Cut*c=&CM[T][q]; double s=c->r; for(int x=0;x<N;x++) s+=c->a[x]*d[x]; if(s>-1e-4) continue; int ok=1; for(int i=0;i<c->s.nu;i++){ int k=0; for(int j=0;j<=i;j++) k+=c->s.u[j]==c->s.u[i]; if(present[c->s.u[i]]<k) {ok=0;break;} } if(ok){ CS=c->s; } if(ok&&addcon(L,c->a,c->r,0)){ad++;nmem++;} } return ad; }
static int G_[N]; /* group */
/* (e) for incomplete sets: R columns are still to come and row x is in r[x] of them.  Rows x,y are together in c of them, max(0,r[x]+r[y]-R)<=c<=min(r[x],r[y]).
   So u lies between two bounds.  v>=0, so (5+u)(v_x+v_y)<=90 holds with the lower bound for u, and sum v_y W(x,y)<=80 holds with the smallest W for u between the bounds */
static int HM=1; static ll nearly; static int EON=1; static int rest0[12];
static int ecuts(Lp*L){ int k=nc-6,R=12-k; if(k<1||!EON) return 0; int r[N],m[N]; for(int x=0;x<N;x++){ r[x]=rest0[x]; m[x]=0; for(int i=0;i<k;i++) r[x]-=colT[i]>>x&1; for(int i=0;i<nc;i++) m[x]|=bits[i][x]<<i; if(r[x]<0||r[x]>R) return 0; }
  double d[N]; getd(L,d); int W[N][N],ad=0; for(int x=0;x<N;x++) for(int y=0;y<=x;y++){ int e=nc-__builtin_popcount(m[x]^m[y]),lo,hi,s=r[x]+r[y]; if(x==y){ W[x][y]=10; continue; } int cl=s>R?s-R:0,ch=r[x]<r[y]?r[x]:r[y]; if(G_[x]==G_[y]){ lo=e+R-s+2*cl; hi=e+R-s+2*ch; } else { lo=e+s-2*ch; hi=e+s-2*cl; }
      int a=(lo-8)/2,b=(hi-8)/2; W[x][y]=W[y][x]=a>1?a*(a-1)/2:b<0?b*(b-1)/2:0; int f=a>=1?4+a:b<=0?5-b:0; if(f>5&&90*HM-f*(16-d[x]-d[y])<-1e-4){ int q[N]; for(int z=0;z<N;z++) q[z]=z==x||z==y?f:0; CS.kind=5; CS.k=f; CS.p[0]=x; CS.p[1]=y; ad+=addcon(L,q,90*HM-16*f,0); } }
  for(int x=0;x<N;x++){ int q=80*HM; double z=0; for(int y=0;y<N;y++){ q-=8*W[x][y]; z+=W[x][y]*d[y]; } if(q+z<-1e-4){ CS.kind=6; CS.p[0]=x; CS.p[1]=0; for(int y=0;y<N;y++) CS.uc[y]=W[x][y]; ad+=addcon(L,W[x],q,0); } }
  nearly+=ad; return ad; }
static int settle(Lp*L,int it){ /* 0 = excluded */ int ei=nc>6?EI:0; for(;;){ int s=lpsolve(L); if(s==2) s=rebuild(L); if(s==0) return 0; if(s==2) return 1; if(curT>=0&&recall(L,curT)) continue; if(ecuts(L)) continue; if(ei>0){ ei--; if(eigcut(L)) continue; } if(it--<=0) return 1; if(!separate(L)) return 1; } }
static int popc(int x){return __builtin_popcount(x);}
static Lp LS[14]; static Lp TMP; static int CL[14][800]; static int CN[14]; static int REM[14][N]; static ll lev[14],budget,used; static int ITER=30,ITF=0,FD=2;
static int sol[64][13]; static int nsol; static int colm[13];
static void setcol(int c,int T){ for(int x=0;x<N;x++) bits[c][x]=((T>>x&1)?1:0)^(G_[x]?0:1); }
static int addT(Lp*L,int T){ int a[N]; for(int x=0;x<N;x++) a[x]=T>>x&1; CS.kind=3; CS.p[0]=T; return addcon(L,a,-11,1); }
static void cpy(Lp*a,const Lp*b){ a->m=b->m; a->bad=b->bad; for(int i=0;i<b->m;i++){ a->c[i]=b->c[i]; a->inb[i]=b->inb[i]; for(int k=0;k<=N;k++) a->t[i][k]=b->t[i][k]; } for(int k=0;k<N;k++){ a->nb[k]=b->nb[k]; a->cost[k]=b->cost[k]; } }
static void remember(Lp*L,int T,int ex){ int n=ex?nlam:N; for(int q=0;q<n;q++){ Con*c=&L->c[ex?lrow[q]:L->nb[q]]; if(c->s.kind!=4) continue; int dup=0; for(int w=0;w<cn[T]&&!dup;w++){ Cut*e=&CM[T][w]; if(e->r!=c->r) continue; int x=0; while(x<N&&e->a[x]==c->a[x]) x++; if(x<N||e->s.nu!=c->s.nu) continue; int k=0; while(k<c->s.nu&&e->s.u[k]==c->s.u[k]) k++; if(k==c->s.nu) dup=1; } if(dup) continue; int w=cp[T]; cp[T]=(w+1)%MEM; if(cn[T]<MEM) cn[T]++; Cut*e=&CM[T][w]; for(int x=0;x<N;x++) e->a[x]=c->a[x]; e->r=c->r; e->s=c->s; } }
static int tryT(Lp*from,Lp*to,int dep,int T){ cpy(to,from); colT[dep]=T; if(!addT(to,T)) return 1; int s=lpsolve(to); if(s==2) s=rebuild(to); if(s==0) return 0; setcol(6+dep,T); colT[dep]=T; nc=7+dep; curT=T; present[T]++; int q=settle(to,ITER); present[T]--; curT=-1; remember(to,T,!q); return q; }
/* proof log: events (code,column,number of constraints): 1 X excluded, 2 B branch, 3 E end of a node, 4 P pair, 5 R root excluded, 6 S solution.  constraint: kind,k,lambda(lo,hi),6+12 coefficients at the places of the columns, or p */
static int*EB; static int*CB; static int ne,nk; static int LOG; static int (*FL)(int,int); static int CUTM=8000;
EX void setlog(int*e,int*c,void*f){ EB=e;CB=c;FL=(int(*)(int,int))f;LOG=e!=0;ne=nk=0; }
static void flush(void){ if(LOG&&ne) FL(ne,nk); ne=nk=0; }
static void ev(int code,int T,Lp*L,int ncol){ if(!LOG) return; if(ne+2>CUTM) flush(); int*e=EB+3*ne++; e[0]=code;e[1]=T;e[2]=L?nlam:0; if(!L) return; for(int i=0;i<nlam;i++){ Src*s=&L->c[lrow[i]].s; int*c=CB+22*nk++; for(int k=0;k<22;k++) c[k]=0; c[0]=s->kind; c[2]=(int)(lam[i]&0x7fffffff); c[3]=(int)(lam[i]>>31); if(s->kind==4){ c[1]=s->k; for(int k=0;k<6;k++) c[4+k]=s->o6[k]; } else if(s->kind!=3){ c[4]=s->p[0]; c[5]=s->p[1]; if(s->kind==5) c[1]=s->k; if(s->kind==6) for(int k=0;k<12;k++) c[10+k]=s->uc[k]; }
    int us=0; int m=s->kind==4?s->nu:s->kind==3?1:0; for(int q=0;q<m;q++){ int t=s->kind==3?s->p[0]:s->u[q],w=s->kind==3?1:s->uc[q]; int j; for(j=0;j<ncol;j++) if(!(us>>j&1)&&colT[j]==t) break; us|=1<<j; if(j<12) c[10+j]=w; else c[0]=99; } } }
static int LEAF=60; static ll nleaf; static ll npair; /* all 18 sites known: (5+u)(v_x+v_y)<=90 with x.y=4u-2 */
static int pairs(Lp*L){ cpy(&TMP,L); for(int x=0;x<N;x++) for(int y=0;y<x;y++){ int e=0; for(int i=0;i<18;i++) e+=bits[i][x]==bits[i][y]; int u=(2*e-16)/4,f=u>=1?4+u:5-u; if(f<6) continue; int a[N]; for(int z=0;z<N;z++) a[z]=(z==x||z==y)?f:0; CS.kind=5; CS.k=f; CS.p[0]=x; CS.p[1]=y; addcon(&TMP,a,90*HM-16*f,0); }
  for(int x=0;x<N;x++){ int a[N],r=80*HM; for(int y=0;y<N;y++){ int e=0; for(int i=0;i<18;i++) e+=bits[i][x]==bits[i][y]; int u=(2*e-18+2)/4; a[y]=u*(u-1)/2; r-=8*a[y]; CS.uc[y]=a[y]; } CS.kind=6; CS.p[0]=x; CS.p[1]=0; addcon(&TMP,a,r,0); }
  int s=lpsolve(&TMP); if(s==2) s=rebuild(&TMP); if(s==0){ npair++; ev(4,0,&TMP,12);} return s; }

/* the R columns still to come are allowed columns and have the sum r: if r/R is not a convex combination of allowed columns there is an integer vector y with R*max(y.T) < y.r */
static int HY[N]; static ll nhull,nhc; static int HON=3;
static int hull(const int*C,int n,const int*r,int R){ nhc++; if(!n) return 0; double b[N+1],w[N+1],x[N+1]; int P[N+1],np=0; double Q[N+1][N+2]; char in[800]; for(int i=0;i<n;i++) in[i]=0; double S0=1.0; for(int k=0;k<N;k++) b[k]=r[k]/(double)R; b[N]=S0; for(int k=0;k<=N;k++) w[k]=b[k];
  for(int it=0;it<200;it++){ double best=1e-9; int bi=-1; for(int i=0;i<n;i++) if(!in[i]){ int T=C[i]; double g=w[N]; for(int t=T;t;t&=t-1) g+=w[__builtin_ctz(t)]; if(g>best){best=g;bi=i;} }
    double ww=0; for(int k=0;k<=N;k++) ww+=w[k]*w[k]; if(ww<1e-9) return 0; if(bi<0) break; if(np>N) return 0; P[np]=bi; x[np++]=0; in[bi]=1;
    for(;;){ /* least squares on P by normal equations */ for(int i=0;i<np;i++){ for(int j=0;j<np;j++) Q[i][j]=popc(C[P[i]]&C[P[j]])+S0*S0; double q=S0*b[N]; for(int t=C[P[i]];t;t&=t-1) q+=b[__builtin_ctz(t)]; Q[i][np]=q; }
      double z[N+1]; int bad=0; for(int i=0;i<np;i++){ if(Q[i][i]<1e-8){bad=1;break;} for(int j=i+1;j<np;j++){ double f=Q[j][i]/Q[i][i]; if(f!=0) for(int k=i;k<=np;k++) Q[j][k]-=f*Q[i][k]; } } if(bad) return 0; for(int i=np-1;i>=0;i--){ double q=Q[i][np]; for(int k=i+1;k<np;k++) q-=Q[i][k]*z[k]; z[i]=q/Q[i][i]; }
      double al=2; for(int i=0;i<np;i++) if(z[i]<=1e-12){ double a=x[i]/(x[i]-z[i]+1e-300); if(a<al) al=a; } if(al>1){ for(int i=0;i<np;i++) x[i]=z[i]; break; }
      int m=0; for(int i=0;i<np;i++){ x[i]+=al*(z[i]-x[i]); if(x[i]>1e-12){ P[m]=P[i]; x[m++]=x[i]; } else in[P[i]]=0; } np=m; if(!np) break; }
    for(int k=0;k<=N;k++) w[k]=b[k]; for(int i=0;i<np;i++){ w[N]-=x[i]*S0; for(int t=C[P[i]];t;t&=t-1) w[__builtin_ctz(t)]-=x[i]; } }
  double mx=0; for(int k=0;k<N;k++){ double a=w[k]<0?-w[k]:w[k]; if(a>mx) mx=a; } if(mx<1e-9) return 0; static const int SC[3]={60,1000,100000}; for(int q=0;q<3;q++){ ll v=0,m=-(1LL<<60); for(int k=0;k<N;k++){ HY[k]=(int)rnd(w[k]/mx*SC[q]); v+=(ll)HY[k]*r[k]; } for(int i=0;i<n;i++){ ll g=0; for(int t=C[i];t;t&=t-1) g+=HY[__builtin_ctz(t)]; if(g>m) m=g; } if(R*m<v){ nhull++; return 1; } } return 0; }
static void evh(void){ if(!LOG) return; if(ne+2>CUTM) flush(); int*e=EB+3*ne++; e[0]=7;e[1]=0;e[2]=1; int*c=CB+22*nk++; for(int k=0;k<22;k++) c[k]=0; c[0]=7; c[2]=1; for(int k=0;k<12;k++) c[10+k]=HY[k]; }
static void dfs0(int dep);
static void dfs(int dep){ dfs0(dep); ev(3,0,0,0); }
static int KD=99; EX void later(int k){ KD=k; } /* nodes with KD columns are not searched but written to the log (event 9); part() searches one of them */
static ll nsum[14]; static void dfs0(int dep){ lev[dep]++; if(++used>budget) return; int R=12-dep; if(R==0){ if(!pairs(&LS[dep])) return; cpy(&TMP,&LS[dep]); nc=18; curT=colT[11]; { int e0=EI; EI=100; int q=settle(&TMP,LEAF); EI=e0; curT=-1; nleaf++; if(!q){ remember(&TMP,colT[11],1); ev(4,0,&TMP,12); return; } } if(nsol<64){ for(int i=0;i<12;i++) sol[nsol][i]=colm[i]; } nsol++; ev(6,0,0,0); return; }
  int*r=REM[dep]; int full=0,zero=0; for(int x=0;x<N;x++){ if(r[x]>R||r[x]<0) return; if(r[x]==R) full|=1<<x; if(!r[x]) zero|=1<<x; }
  { int m=0; for(int i=0;i<CN[dep];i++){ int T=CL[dep][i]; if(!((T&zero)||(full&~T))) CL[dep][m++]=T; } CN[dep]=m; if((HON&1)&&hull(CL[dep],m,r,R)){ evh(); return; } }
  if(dep==KD){ ev(9,0,0,0); return; }
  int n=0; for(int i=0;i<CN[dep];i++){ int T=CL[dep][i]; if((T&zero)||(full&~T)) continue; int sv=ITER; if(dep>=FD) ITER=ITF; int q=tryT(&LS[dep],&TMP,dep,T); ITER=sv; if(!q){ ev(1,T,&TMP,dep+1); continue; } CL[dep][n++]=T; } CN[dep]=n; if(!n) return; if((HON&2)&&hull(CL[dep],n,r,R)){ evh(); return; } nsum[dep]+=n;
  int bx=-1,bn=1<<30; for(int x=0;x<N;x++) if(r[x]){ int k=0; for(int i=0;i<n;i++) k+=CL[dep][i]>>x&1; if(k<bn){bn=k;bx=x;} } if(!bn) return;
  /* every row must be reachable */
  for(int i=0;i<n;){ int T=CL[dep][i]; if(!(T>>bx&1)){i++;continue;} if(tryT(&LS[dep],&LS[dep+1],dep,T)){ for(int x=0;x<N;x++) REM[dep+1][x]=r[x]-(T>>x&1); for(int k=0;k<n;k++) CL[dep+1][k]=CL[dep][k]; CN[dep+1]=n; colm[dep]=T; setcol(6+dep,T); colT[dep]=T; present[T]++; ev(2,T,0,0); dfs(dep+1); present[T]--; if(used>budget) return; } else ev(1,T,&LS[dep+1],dep+1); CL[dep][i]=CL[dep][--n]; } }
static int typ[N];
static int key(int T){ /* number of members of T in each class of equal rows */ int k=0; for(int x=0;x<N;){ int y=x,c=0; while(y<N&&typ[y]==typ[x]){ c+=T>>y&1; y++; } k=k*(y-x+1)+c; x=y; } return k; }
/* rows sorted by type: typ = 16*group+mask, mask bit r: the value at k_r differs.  returns number of solutions; -1 if budget was used up; -2 excluded at the root */
static const unsigned char*AL; EX void control(int h,const unsigned char*al){ HMUL=HM=h; AL=al; }
EX void tune(int f,int d){ ITF=f; FD=d; }
EX void hon(int h){ HON=h; }
EX void eon(int h){ EON=h; }
EX void eig(int h){ EI=h; }
EX void sums(ll*o){ for(int i=0;i<14;i++){o[i]=nsum[i];nsum[i]=0;} o[14]=nhull;o[15]=nreb; nreb=0;nhull=nhc=0; }
EX int run(const int*ty,ll bud,int iter,ll cap_,ll*info,int*out){ budget=bud;used=0;nsol=0;ITER=iter;CAP=cap_; npair=npiv=ncert=nfail=nsep=nmem=0; curT=-1; for(int i=0;i<4096;i++) cn[i]=cp[i]=present[i]=0; for(int i=0;i<14;i++) lev[i]=0; int m[N]; for(int x=0;x<N;x++){ typ[x]=ty[x]; G_[x]=ty[x]>>4; m[x]=popc(ty[x]&15); bits[0][x]=bits[1][x]=!G_[x]; for(int r=0;r<4;r++) bits[2+r][x]=(ty[x]>>r&1)^(G_[x]?0:1); REM[0][x]=rest0[x]=9-m[x]; }
  Lp*L=&LS[0]; lpinit(L); int a[N]; for(int x=0;x<N;x++) a[x]=1; CS.kind=1; CS.p[0]=0; addcon(L,a,-16,1); for(int r=0;r<4;r++){ for(int x=0;x<N;x++) a[x]=ty[x]>>r&1; CS.kind=2; CS.p[0]=r; addcon(L,a,-3,1); } nc=6; int res=0;
  if(!settle(L,60)){ ev(5,0,L,0); res=-2; } else {
    static int OR[800][2]; int n=0,no_=0; static int al[800]; for(int T=0;T<4096;T++) if(popc(T)==7&&(!AL||AL[T])) { int k=key(T),q; for(q=0;q<no_;q++) if(OR[q][0]==k) break; if(q==no_){ OR[no_][0]=k; OR[no_][1]=tryT(L,&TMP,0,T); if(!OR[no_][1]) ev(1,T,&TMP,1); no_++; } if(OR[q][1]) al[n++]=T; }
    info[8]=n; info[9]=no_; int bx=-1,bn=1<<30; for(int x=0;x<N;x++) if(REM[0][x]){ int k=0; for(int i=0;i<n;i++) k+=al[i]>>x&1; if(k<bn){bn=k;bx=x;} }
    if(HON&&hull(al,n,REM[0],12)){ evh(); bn=0; } if(bn) for(;;){ int T=-1; for(int i=0;i<n;i++) if(al[i]>>bx&1){T=al[i];break;} if(T<0) break; if(tryT(L,&LS[1],0,T)){ for(int x=0;x<N;x++) REM[1][x]=REM[0][x]-(T>>x&1); for(int i=0;i<n;i++) CL[1][i]=al[i]; CN[1]=n; colm[0]=T; setcol(6,T); colT[0]=T; present[T]++; ev(2,T,0,0); dfs(1); present[T]--; if(used>budget){res=-1;break;} } else ev(1,T,&LS[1],1); int k=key(T),w=0; for(int i=0;i<n;i++) if(key(al[i])!=k) al[w++]=al[i]; n=w; } }
  ev(3,0,0,0); flush(); info[0]=used;info[1]=npiv;info[2]=ncert;info[3]=nfail;info[4]=nsep;info[5]=nmem;info[6]=npair; for(int i=0;i<13;i++) info[10+i]=lev[i]; for(int i=0;i<(nsol<64?nsol:64);i++) for(int k=0;k<12;k++) out[i*12+k]=sol[i][k]; return res<0?res:nsol; }
/* the part of the search below the columns pre[0..np-1], with the allowed columns al */
EX int part(const int*ty,int np,const int*pre,int nal,const int*al,ll bud,int iter,ll cap_,ll*info,int*out){ KD=99; budget=bud;used=0;nsol=0;ITER=iter;CAP=cap_; npair=npiv=ncert=nfail=nsep=nmem=0; curT=-1; for(int i=0;i<4096;i++) cn[i]=cp[i]=present[i]=0; for(int i=0;i<14;i++) lev[i]=0; int m[N]; for(int x=0;x<N;x++){ typ[x]=ty[x]; G_[x]=ty[x]>>4; m[x]=popc(ty[x]&15); bits[0][x]=bits[1][x]=!G_[x]; for(int r=0;r<4;r++) bits[2+r][x]=(ty[x]>>r&1)^(G_[x]?0:1); REM[0][x]=rest0[x]=9-m[x]; }
  Lp*L=&LS[0]; lpinit(L); int a[N]; for(int x=0;x<N;x++) a[x]=1; CS.kind=1; CS.p[0]=0; addcon(L,a,-16,1); for(int r=0;r<4;r++){ for(int x=0;x<N;x++) a[x]=ty[x]>>r&1; CS.kind=2; CS.p[0]=r; addcon(L,a,-3,1); } nc=6; int d=0;
  if(!settle(L,60)){ ev(5,0,L,0); d=-1; } else for(;d<np;d++){ int T=pre[d]; if(!tryT(&LS[d],&LS[d+1],d,T)){ ev(5,0,&LS[d+1],d+1); d=-1; break; } for(int x=0;x<N;x++) REM[d+1][x]=REM[d][x]-(T>>x&1); colm[d]=T; setcol(6+d,T); colT[d]=T; present[T]++; }
  if(d<0) ev(3,0,0,0); else { for(int i=0;i<nal;i++) CL[np][i]=al[i]; CN[np]=nal; dfs(np); } flush(); info[0]=used; for(int i=0;i<13;i++) info[10+i]=lev[i]; for(int i=0;i<(nsol<64?nsol:64);i++) for(int k=0;k<12;k++) out[i*12+k]=sol[i][k]; return used>budget?-1:nsol; }
/* root step only: 0 = excluded by integers */
EX int root(const int*ty){ HMUL=HM=1; AL=0; ITER=30; CAP=3000; curT=-1; for(int x=0;x<N;x++){ typ[x]=ty[x]; G_[x]=ty[x]>>4; bits[0][x]=bits[1][x]=!G_[x]; for(int r=0;r<4;r++) bits[2+r][x]=(ty[x]>>r&1)^(G_[x]?0:1); }
  Lp*L=&LS[0]; lpinit(L); int a[N]; for(int x=0;x<N;x++) a[x]=1; CS.kind=1; CS.p[0]=0; addcon(L,a,-16,1); for(int r=0;r<4;r++){ for(int x=0;x<N;x++) a[x]=ty[x]>>r&1; CS.kind=2; CS.p[0]=r; addcon(L,a,-3,1); } nc=6; return settle(L,60); }
