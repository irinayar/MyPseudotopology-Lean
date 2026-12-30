#ifdef _WIN32
#define EX __declspec(dllexport)
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
#else
#define EX
#endif
/* used by sitesets.py.  Compile: clang -O3 -fPIC -shared closest.c -o closest.so -lm.  On Windows this command was used: clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib closest.c -o closest.dll
   Floating point; it only proposes inequalities. */
/* integer points c in Z^n with (c+t)^T M (c+t) < R, by LLL reduction and enumeration.  n<=20 */
typedef long long ll;
#define NM 20
static double fl(double x){ ll k=(ll)x; double y=(double)k; return y>x?y-1:y; }
static double rnd(double x){ return fl(x+0.5); }
static int n; static double G[NM][NM],mu[NM][NM],D[NM]; static ll U[NM][NM];
static int gso(int upto){ for(int i=0;i<=upto;i++){ for(int j=0;j<=i;j++){ double s=G[i][j]; for(int k=0;k<j;k++) s-=mu[i][k]*mu[j][k]*D[k]; if(j<i) mu[i][j]=s/D[j]; else D[i]=s; } if(!(D[i]>1e-12)) return 0; } return 1; }
static void addrow(int i,int j,double q){ /* b_i -= q b_j */ for(int k=0;k<n;k++) U[i][k]-=(ll)q*U[j][k]; for(int k=0;k<n;k++) G[i][k]-=q*G[j][k]; for(int k=0;k<n;k++) G[k][i]-=q*G[k][j]; }
static void swp(int i,int j){ for(int k=0;k<n;k++){ ll a=U[i][k];U[i][k]=U[j][k];U[j][k]=a; } for(int k=0;k<n;k++){double a=G[i][k];G[i][k]=G[j][k];G[j][k]=a;} for(int k=0;k<n;k++){double a=G[k][i];G[k][i]=G[k][j];G[k][j]=a;} }
static ll nodes,cap; static double x[NM],tt[NM],Rad; static int*O; static double*V; static int no,mo;
static void en(int i,double left){
  if(++nodes>cap) return;
  if(i<0){ /* store */ double val=Rad-left; int p; if(no<mo) p=no++; else { p=0; for(int k=1;k<mo;k++) if(V[k]>V[p]) p=k; if(V[p]<=val) return; } V[p]=val; for(int k=0;k<n;k++){ double s=0; for(int j=0;j<n;j++) s+=(x[j]-tt[j])*(double)U[j][k]; O[p*n+k]=(int)rnd(s);} return; }
  double c=0; for(int j=i+1;j<n;j++) c+=mu[j][i]*x[j];
  double w=__builtin_sqrt(left/D[i]); double lo=-fl(-( -c-w-tt[i])),hi=fl(-c+w-tt[i]); double mid=rnd(-c-tt[i]);
  for(int s=0;;s++){ double z=mid+((s&1)?(s+1)/2:-(s/2)); double z2=mid-((s+1)/2); if(mid+(s+1)/2>hi&&z2<lo) { if(z>hi||z<lo) break; } if(z>hi||z<lo) continue; x[i]=z+tt[i]; double e=x[i]+c; double l=left-D[i]*e*e; if(l>0) en(i-1,l); if(nodes>cap) return; }
}
EX int enumerate(int n_,const double*M,const double*t,double R,int*o,double*v,int m,ll cap_,ll*nd){
  n=n_; for(int i=0;i<n;i++)for(int j=0;j<n;j++){G[i][j]=M[i*n+j];U[i][j]=(i==j);}
  if(!gso(n-1)) return -1; int k=1,it=0;
  while(k<n&&it++<20000){ for(int j=k-1;j>=0;j--){ if(!gso(k)) return -2; double q=rnd(mu[k][j]); if(q!=0) addrow(k,j,q);} if(!gso(k)) return -2; if(D[k]>=(0.9-mu[k][k-1]*mu[k][k-1])*D[k-1]) k++; else { swp(k,k-1); k=k>1?k-1:1; } }
  if(!gso(n-1)) return -3;
  /* t in the new basis: t = sum tt_j U_j ; solve U^T tt = t */ static double A[NM][NM+1]; for(int i=0;i<n;i++){ for(int j=0;j<n;j++) A[i][j]=(double)U[j][i]; A[i][n]=t[i]; }
  for(int c=0;c<n;c++){ int p=c; for(int i=c;i<n;i++) if(__builtin_fabs(A[i][c])>__builtin_fabs(A[p][c])) p=i; if(p!=c) for(int j=0;j<=n;j++){double a=A[p][j];A[p][j]=A[c][j];A[c][j]=a;} for(int i=0;i<n;i++) if(i!=c){ double f=A[i][c]/A[c][c]; if(f!=0) for(int j=c;j<=n;j++) A[i][j]-=f*A[c][j]; } }
  for(int i=0;i<n;i++) tt[i]=A[i][n]/A[i][i];
  for(int i=0;i<n;i++) tt[i]=rnd(tt[i]*4)/4; /* t has halves only, U unimodular */
  Rad=R;O=o;V=v;mo=m;no=0;nodes=0;cap=cap_; en(n-1,R); *nd=nodes; return no; }
