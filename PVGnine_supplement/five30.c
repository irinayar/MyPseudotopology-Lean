// clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib five30.c -o five30.dll      (the clang of a Lean toolchain works)
/* Order 3 with five cycles, first stage: rows of cycle sums.
   k moving orbits (columns), a graph with f edges on the five cycles (fixed classes).
   Column i has type T[i] in 0..3: 0 = the three fixed sites are equal (sum 3), 1,2,3 = site a is the other one (sum 1).
   s[j][i] in {1,-1,3,-3}. Unknown weights v (per class) with 0<=v<=ub.
   A partial matrix is dropped only with an integer certificate. */
#define EX __declspec(dllexport)
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
void*memcpy(void*d,const void*s,unsigned long long k){char*a=d;const char*b=s;while(k--)*a++=*b++;return d;}
void*memset(void*d,int c,unsigned long long k){char*a=d;while(k--)*a++=(char)c;return d;}
int _fltused=0;
static double fabs(double x){return x<0?-x:x;}
static int abs(int x){return x<0?-x:x;}
typedef long long ll;
static ll llround(double x){return x<0?-(ll)(.5-x):(ll)(.5+x);}
static int k,f,T[12],E[10][2],n,twin[5],part,parts;
static int s[5][12];
static int A[40][24],B[40],m;           /* equations */
static double UB[24];                   /* upper bounds */
static const double ubn[6]={0,40./11,5,20./3,8,8};
static ll cnt[6],ok[6],certs,keep; static double w[6][24];
static const int VAL[4]={-1,1,-3,3};
static void ubound(int r){for(int i=0;i<k;i++){int q=0;for(int j=0;j<r;j++)q+=abs(s[j][i])==3;UB[i]=ubn[5-q];}for(int e=0;e<f;e++)UB[k+e]=8;}
static int sg(int e,int j){return E[e][0]==j||E[e][1]==j?1:-1;}
static void base(void){m=0;for(int a=1;a<=3;a++){for(int i=0;i<k;i++)A[m][i]=T[i]==a;for(int e=0;e<f;e++)A[m][k+e]=0;B[m++]=15;}
 for(int i=0;i<k;i++)A[m][i]=T[i]==0?3:0;for(int e=0;e<f;e++)A[m][k+e]=1;B[m++]=35;}
static void addrow(int r){ /* equations for row r with everything before */
 for(int i=0;i<k;i++)A[m][i]=abs(s[r][i])==3?3:0;for(int e=0;e<f;e++)A[m][k+e]=1;B[m++]=35;
 for(int a=1;a<=3;a++){for(int i=0;i<k;i++)A[m][i]=(T[i]==a?-1:1)*s[r][i];for(int e=0;e<f;e++)A[m][k+e]=sg(e,r);B[m++]=-10;}
 for(int j=0;j<r;j++){for(int i=0;i<k;i++)A[m][i]=s[j][i]*s[r][i];for(int e=0;e<f;e++)A[m][k+e]=3*sg(e,r)*sg(e,j);B[m++]=-30;}}
/* returns 1 if an integer certificate of infeasibility was found */
static int dead(double*x){static double G[24][24],h[24],g[24];
 for(int i=0;i<n;i++){for(int j=0;j<=i;j++){ll t=0;for(int r=0;r<m;r++)t+=A[r][i]*A[r][j];G[i][j]=G[j][i]=t;}ll t=0;for(int r=0;r<m;r++)t+=A[r][i]*B[r];h[i]=t;if(x[i]>UB[i])x[i]=UB[i];}
 for(int i=0;i<n;i++){g[i]=-h[i];for(int j=0;j<n;j++)g[i]+=G[i][j]*x[j];}
 for(int it=1;it<=3000;it++){double mv=0;
  for(int i=0;i<n;i++)if(G[i][i]>0){double y=x[i]-g[i]/G[i][i];if(y<0)y=0;if(y>UB[i])y=UB[i];double d=y-x[i];if(d!=0){x[i]=y;for(int j=0;j<n;j++)g[j]+=d*G[i][j];d=fabs(d);if(d>mv)mv=d;}}
  if(it%10==0||mv<1e-9){double y[40],mx=0;for(int r=0;r<m;r++){y[r]=B[r];for(int i=0;i<n;i++)y[r]-=A[r][i]*x[i];if(fabs(y[r])>mx)mx=fabs(y[r]);}
   if(mx<1e-6)return 0;
   ll Y[40],b=0;for(int r=0;r<m;r++){Y[r]=llround(y[r]/mx*1e6);b+=Y[r]*B[r];}
   /* exact: max of (Y A) v over the box < Y b ; 33 clears all denominators of the bounds */
   ll mxs=0;for(int i=0;i<n;i++){ll c=0;for(int r=0;r<m;r++)c+=Y[r]*A[r][i];if(c>0)mxs+=c*llround(33*UB[i]);}
   if(mxs<33*b){certs++;return 1;}
   if(mv<1e-9)return 0;}}
 return 0;}
static int*OUT;static ll outcap;
static void out(void){if((keep+1)*5*k<=outcap){int*o=OUT+keep*5*k;for(int j=0;j<5;j++)for(int i=0;i<k;i++)*o++=s[j][i];}keep++;}
static int quick(int r){ /* the common value S of the three groups */
 double lo=-1e9,hi=1e9;for(int a=1;a<=3;a++){double v[12],u[12];int c=0;for(int i=0;i<k;i++)if(T[i]==a){int p=c++;while(p&&v[p-1]>s[r][i]){v[p]=v[p-1];u[p]=u[p-1];p--;}v[p]=s[r][i];u[p]=UB[i];}
  double L=0,H=0,z=15;for(int i=0;i<c&&z>0;i++){double t=u[i]<z?u[i]:z;L+=t*v[i];z-=t;}if(z>1e-6)return 0;z=15;for(int i=c-1;i>=0&&z>0;i--){double t=u[i]<z?u[i]:z;H+=t*v[i];z-=t;}
  if(L>lo)lo=L;if(H<hi)hi=H;}return lo<=hi+1e-6;}
static ll idx=0;
static void rows(int r);
static void cell(int r,int i){
 if(i==k){
  if(r&&twin[r]){int c=0;for(int t=0;t<k&&!c;t++)c=s[r][t]-s[r-1][t];if(c<0)return;}
  cnt[r]++;ubound(r+1);if(!quick(r))return;
  int m0=m;addrow(r);double x[24];memcpy(x,w[r],sizeof x);int d=dead(x);
  if(!d){ok[r]++;memcpy(w[r+1],x,sizeof x);if(r==4)out();else if(r==1&&idx++%parts!=part);else rows(r+1);}
  m=m0;return;}
 int tot=T[i]==0?3:1;for(int j=0;j<r;j++)tot+=s[j][i];
 int same=i&&T[i]==T[i-1];for(int j=0;j<r&&same;j++)same=s[j][i]==s[j][i-1];
 for(int c=0;c<4;c++){int v=c==0?-3:c==1?-1:c==2?1:3;if(abs(tot+v)>3*(4-r))continue;if(same&&v<s[r][i-1])continue;
  s[r][i]=v;if(r==4){int q=0;for(int j=0;j<5;j++)q+=abs(s[j][i])==3;if(q==5)continue;}
  cell(r,i+1);}}
static void rows(int r){cell(r,0);}
EX ll run(int kk,const int*types,int ff,const int*edges,const int*tw,int pa,int ps,int*o,ll cap,ll*stat){
 k=kk;f=ff;n=k+f;for(int i=0;i<k;i++)T[i]=types[i];for(int e=0;e<f;e++){E[e][0]=edges[2*e];E[e][1]=edges[2*e+1];}for(int j=0;j<5;j++){twin[j]=tw[j];cnt[j]=ok[j]=0;}
 part=pa;parts=ps;OUT=o;outcap=cap;certs=keep=0;idx=0;for(int i=0;i<n;i++)w[0][i]=5;base();ubound(0);double x[24];memcpy(x,w[0],sizeof x);
 if(!dead(x)){memcpy(w[0],x,sizeof x);rows(0);}
 for(int i=0;i<5;i++){stat[2*i]=cnt[i];stat[2*i+1]=ok[i];}stat[10]=certs;return keep;}
