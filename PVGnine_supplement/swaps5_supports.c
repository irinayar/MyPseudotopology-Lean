/* Laws with exactly 30 classes on 18 sites and a symmetry sigma that exchanges exactly c pairs of sites: which pairs are split by which orbits.  Used by swaps5_supports.py.
   clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib swaps5_supports.c -o swaps5_supports.dll
   The support of an orbit {x, sigma x} is the set of the pairs i with x_i != x_i'.  The program finds all possible numbers a_S of orbits with the support S, for all nonempty sets S of pairs,
   up to the names of the pairs.  Unknown: M_S = the sum of v over the a_S orbits, where v is the probability of one class in the unit 1/170.  For |S| = z let Z = 18-2z, e = 1 if z is even and 0 otherwise,
   and w = 16, 13, 11, 10 for z = 1, 2, 3, and more.  The program uses:
   (1) the sum of M_S over the sets S that contain the pair i is 45;
   (2) w v <= 80 for every orbit, so w M_S <= 80 a_S;
   (3) M_S (Z^2/4-e) - a_S (sum of M_T over the T with |S and T| odd) <= a_S (90Z-340)/4;
   (4) the mass of the fixed classes is 170-2(sum of M) and lies between 0 and 8f, where the number of orbits is k and 2k+f = 30;
   (5) for two pairs i, j the orbits that split both have the same mass with s_i s_j = 1 and with s_i s_j = -1.  So their number is not 1, no one of them has more than half of their mass,
       and by (2) their mass is at most twice the greatest mass of half of them.
   Every case that is dropped by (1)-(5) has integer multipliers that give a contradiction; they are tested with integers in exact().
   For the test swaps5_test.py compile a second version with room for more pairs: add  -DNT=255 -DM=700 -DN=960  and the output  swaps5_supports_big.dll */
#define EX __declspec(dllexport)
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
void*memcpy(void*d,const void*s,unsigned long long k){char*a=d;const char*b=s;while(k--)*a++=*b++;return d;}
void*memset(void*d,int c,unsigned long long k){char*a=d;while(k--)*a++=(char)c;return d;}
int _fltused=0;
typedef long long ll;
static double fabs(double x){return x<0?-x:x;}
static ll llround(double x){return x<0?-(ll)(.5-x):(ll)(.5+x);}
#ifndef NT
#define NT 31
#define M 160
#define N 200
#endif
static int c,nt,S[NT],own[NT],Z[NT],ev[NT],nsym,v[NT],stopn; static const int*SYM;
static int A[M][N],B[M],UB[N],m,n; static ll nodes,sols,cap; static signed char*OUT; static ll H[4];static int ITER,over;static double TOL;
static int pc[NT+1];
static void row(int b,int ub){if(m>=M-1||n>=N-1){over=1;return;}A[m][n]=1;UB[n]=ub;n++;B[m++]=b;}
static void build(int q,int more){n=nt;m=0;memset(A,0,sizeof A);int T=0;for(int i=0;i<q;i++)T+=v[i];
 for(int i=0;i<nt;i++)UB[i]=i<q&&!v[i]?0:45;
 for(int a=0;a<c;a++){for(int i=0;i<nt;i++)A[m][i]=S[i]>>a&1;B[m++]=45;}
 for(int i=0;i<q;i++)if(v[i]){int a=v[i],last=more&&i==q-1;if(last)a=15-T+a;
  for(int j=0;j<nt;j++)A[m][j]=pc[S[i]&S[j]]&1?-a:0;A[m][i]+=Z[i]*Z[i]/4-ev[i];row(a*(90*Z[i]-340)/4,a*((90*Z[i]-340)/4+85));
  if(!last){A[m][i]=own[i];row(80*a,80*a);}}
 for(int j=q;j<nt;j++)A[m][j]=own[j];row(80*(15-T),80*(15-T));
 for(int j=0;j<nt;j++)A[m][j]=(j>=q?own[j]:0)-10;row(350-80*T,1200-80*T);
 for(int j=0;j<nt;j++)A[m][j]=1;row(85,85);
 for(int a=0;a<c;a++)for(int b=0;b<a;b++){int p=1<<a|1<<b,cn[5]={0},k=0,ok=1;
  for(int i=0;i<nt;i++)if((S[i]&p)==p){if(i>=q||(more&&i==q-1)){ok=0;break;}k+=v[i];cn[own[i]==16?3:own[i]==13?2:own[i]==11?1:0]+=v[i];}
  if(!ok||!k)continue;int h=k/2,s=0;static const int cap10[4]={80,73,62,50};for(int t=0;t<4;t++){int x=cn[t]<h?cn[t]:h;s+=x*cap10[t];h-=x;}
  s=(2*s+9)/10;for(int i=0;i<nt;i++)A[m][i]=(S[i]&p)==p;row(s,s);
  for(int i=0;i<q;i++)if((S[i]&p)==p&&v[i]==1&&k<=6){for(int j=0;j<nt;j++)A[m][j]=(S[j]&p)==p?-1:0;A[m][i]=1;row(0,85);}}
}
static int exact(const ll*Y){ll b=0,mx=0;for(int r=0;r<m;r++)b+=Y[r]*B[r];for(int i=0;i<n;i++){ll z=0;for(int r=0;r<m;r++)z+=Y[r]*A[r][i];if(z>0)mx+=z*UB[i];if(mx>=b)return 0;}return 1;}
static int dead(double*x,int q,int more){static double G[N][N],h[N],g[N];build(q,more);nodes++;
 for(int i=0;i<n;i++){h[i]=0;for(int j=0;j<=i;j++)G[i][j]=0;}
 for(int r=0;r<m;r++){int nz[N],t=0;double w=1;int mxa=0;for(int i=0;i<n;i++)if(A[r][i]){nz[t++]=i;int a=A[r][i]<0?-A[r][i]:A[r][i];if(a>mxa)mxa=a;}w=1./mxa;for(int a=0;a<t;a++){int i=nz[a];double z=A[r][i]*w;for(int b=0;b<=a;b++)G[i][nz[b]]+=z*A[r][nz[b]];h[i]+=z*B[r];}}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)G[j][i]=G[i][j];
 for(int i=nt;i<n;i++){x[i]=0;} /* slacks: start at the best value */
 for(int i=0;i<nt;i++)if(x[i]>UB[i])x[i]=UB[i];
 for(int r=0;r<m;r++){double y=B[r];for(int i=0;i<nt;i++)y-=A[r][i]*x[i];for(int i=nt;i<n;i++)if(A[r][i]){x[i]=y<0?0:y>UB[i]?UB[i]:y;break;}}
 for(int i=0;i<n;i++){g[i]=-h[i];for(int j=0;j<n;j++)g[i]+=G[i][j]*x[j];}
 for(int it=1;it<=ITER;it++){double mv=0;
  for(int i=0;i<n;i++){if(!UB[i])continue;double y=x[i]-1.85*g[i]/G[i][i];if(y<0)y=0;if(y>UB[i])y=UB[i];double d=y-x[i];if(d!=0){x[i]=y;for(int j=0;j<n;j++)g[j]+=d*G[i][j];d=fabs(d);if(d>mv)mv=d;}}
  if(it==3||it%10==0||mv<1e-9){double y[M],mx=0;for(int r=0;r<m;r++){int mxa=0;y[r]=B[r];for(int i=0;i<n;i++){y[r]-=A[r][i]*x[i];int a=A[r][i]<0?-A[r][i]:A[r][i];if(a>mxa)mxa=a;}y[r]/=mxa;if(fabs(y[r])>mx)mx=fabs(y[r]);}
   if(mx<TOL){H[0]++;H[1]+=it;return 0;}
   ll Y[M];int bad=0;for(int r=0;r<m;r++)Y[r]=llround(y[r]/mx*1e7),bad|=!(Y[r]<=10000000&&Y[r]>=-10000000);
   if(!bad&&exact(Y)){H[2]++;H[3]+=it;return 1;}
   if(mv<1e-9)return 0;}}
 return 0;}
/* 0 if a permutation of the pairs gives a greater list, as far as the numbers are known */
static int canon(int q){for(int s=0;s<nsym;s++){const int*p=SYM+s*nt;for(int i=0;i<q;i++){int j=p[i];if(j>=q)break;if(v[j]>v[i])return 0;if(v[j]<v[i])break;}}return 1;}
static void rec(int q,int T,const double*x0){
 if(q==stopn){if(sols<cap)for(int i=0;i<nt;i++)OUT[sols*nt+i]=i<q?v[i]:0;sols++;return;}
 double x[N];
 for(int a=0;a+T<=15;a++){v[q]=a;
  if(a){memcpy(x,x0,sizeof x);if(dead(x,q+1,1))break;}
  if(!canon(q+1))continue;
  int bad=0;for(int i=0;i<c&&!bad;i++)for(int j=0;j<i;j++){int p=1<<i|1<<j,k=0,u=0;if((S[q]&p)!=p)continue;for(int l=0;l<nt;l++)if((S[l]&p)==p){if(l>q)u=1;else k+=v[l];}if(!u&&k==1){bad=1;break;}}
  if(bad)continue;
  memcpy(x,x0,sizeof x);if(dead(x,q+1,0))continue;
  rec(q+1,T+a,x);}
 v[q]=0;}
EX ll supports(int cc,int ntt,const int*s,const int*sy,int ns,const int*beg,int q,int stop,int iter,int tol,signed char*o,ll cp,ll*st){c=cc;nt=ntt;SYM=sy;nsym=ns;OUT=o;cap=cp;nodes=sols=0;stopn=stop;ITER=iter;TOL=tol*1e-4;over=0;for(int i=0;i<4;i++)H[i]=0;
 for(int i=0;i<=NT;i++)pc[i]=__builtin_popcount(i);
 for(int i=0;i<nt;i++){S[i]=s[i];int z=pc[S[i]];Z[i]=18-2*z;ev[i]=!(z&1);own[i]=z==1?16:z==2?13:z==3?11:10;v[i]=0;}
 int T=0;for(int i=0;i<q;i++){v[i]=beg[i];T+=v[i];}double x[N];for(int i=0;i<N;i++)x[i]=3;rec(q,T,x);st[0]=nodes;st[1]=over;return sols;}
