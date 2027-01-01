/* Laws with exactly 30 classes on 18 sites and a symmetry sigma that exchanges exactly c pairs of sites: the signs of the types for given supports.  Used by swaps5_signs.py.
   clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib swaps5_signs.c -o swaps5_signs.dll
   Columns: k orbits {x, sigma x}; column x has the type s_1..s_c in {0,1,-1}, where the set of i with s_i != 0 (the support) is given.  Unknowns W = 2v.
   Equations: sum W over the orbits with s_i != 0 is 90;  sum W + t = 170 with 0 <= t <= 8f;  sum W s_a s_b = 0 for a != b.
   Inequality for every orbit x with |support| = z, Z = 18-2z, e = 1 if z is even:  W_x (Z^2-4e)/4 + sum (W_y : supports of x and y have an even intersection) - sum W + slack = 45Z-170.
   Every table that is dropped has integer multipliers that give a contradiction; they are tested with integers in exact() and cut(). */
#define EX __declspec(dllexport)
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
void*memcpy(void*d,const void*s,unsigned long long k){char*a=d;const char*b=s;while(k--)*a++=*b++;return d;}
void*memset(void*d,int c,unsigned long long k){char*a=d;while(k--)*a++=(char)c;return d;}
int _fltused=0;
typedef long long ll;
static double fabs(double x){return x<0?-x:x;}
static ll llround(double x){return x<0?-(ll)(.5-x):(ll)(.5+x);}
#define KM 15
#define RM 8
#define N 31
#define M 60
static int c,k,f,sup[KM],s[RM][KM],A[M][N],B[M],UB[N],m,n;
static ll certs,sols,nodes,outcap,limit;static int stopped,*OUT;static double w[RM+1][N];
static void build(int r){n=2*k+1;m=0;
 for(int a=0;a<c;a++){for(int i=0;i<n;i++)A[m][i]=i<k&&(sup[i]>>a&1);B[m++]=90;}
 for(int i=0;i<n;i++)A[m][i]=i<k||i==2*k;B[m++]=170;
 for(int x=0;x<k;x++){int z=__builtin_popcount(sup[x]),Z=18-2*z;for(int i=0;i<n;i++)A[m][i]=i<k?-(__builtin_popcount(sup[x]&sup[i])&1):i==k+x;A[m][x]+=(Z*Z-(z&1?0:4))/4;B[m++]=45*Z-170;}
 for(int a=0;a<r;a++)for(int b=0;b<a;b++){for(int i=0;i<n;i++)A[m][i]=i<k?s[a][i]*s[b][i]:0;B[m++]=0;}}
#define CA 24
static ll CY[RM+1][CA][M],hits[RM+1][CA],con[RM+1][CA][KM][3],suf[RM+1][CA][KM+1],pre[RM+1][CA][KM+1],rhs[RM+1][CA],fix[RM+1][CA];static int ncy[RM+1];
static int exact(const ll*Y){ll b=0,mx=0;for(int r=0;r<m;r++)b+=Y[r]*B[r];for(int i=0;i<n;i++){ll z=0;for(int r=0;r<m;r++)z+=Y[r]*A[r][i];if(z>0)mx+=z*UB[i];if(mx>=b)return 0;}certs++;return 1;}
/* the contribution of every possible value of row l-1 in every column to the stored multipliers */
static void prep(int l,int q0,int q1){int r=l-1,sv[KM];for(int i=0;i<k;i++)sv[i]=s[r][i];
 for(int i=0;i<k;i++)s[r][i]=1;build(l);for(int i=0;i<k;i++)s[r][i]=sv[i];
 int m1=m-r;
 for(int q=q0;q<q1;q++){const ll*Y=CY[l][q];for(int i=0;i<k;i++){ll z=0,y=0;for(int a=0;a<m1;a++)z+=Y[a]*A[a][i];for(int a=m1;a<m;a++)y+=Y[a]*A[a][i];
   for(int v=0;v<3;v++){ll t=z+(v-1)*y;con[l][q][i][v]=t>0?t*UB[i]:0;}}
  ll z=0;for(int i=k;i<n;i++){ll y=0;for(int a=0;a<m;a++)y+=Y[a]*A[a][i];if(y>0)z+=y*UB[i];}fix[l][q]=z;z=0;for(int a=0;a<m;a++)z+=Y[a]*B[a];rhs[l][q]=z;
  pre[l][q][0]=fix[l][q];suf[l][q][k]=0;for(int i=k-1;i>=0;i--){ll t;if(!(sup[i]>>r&1))t=con[l][q][i][1];else{t=con[l][q][i][0];if(con[l][q][i][2]>t)t=con[l][q][i][2];}suf[l][q][i]=suf[l][q][i+1]+t;}}}
static int cut(int l,int i,int v){for(int q=0;q<ncy[l];q++){ll z=pre[l][q][i+1]=pre[l][q][i]+con[l][q][i][v+1];if(z+suf[l][q][i+1]<rhs[l][q]){hits[l][q]++;certs++;return 1;}}return 0;}
static void learn(int l,const ll*Y){if(!l)return;int q=ncy[l];if(q<CA)ncy[l]++;else{q=0;for(int j=1;j<CA;j++)if(hits[l][j]<hits[l][q])q=j;for(int j=0;j<CA;j++)hits[l][j]-=hits[l][j]>>3;}
 hits[l][q]=8;memcpy(CY[l][q],Y,sizeof CY[l][q]);prep(l,q,q+1);for(int i=0;i<k;i++)pre[l][q][i+1]=pre[l][q][i]+con[l][q][i][s[l-1][i]+1];}
static int dead(double*x,int l){static double G[N][N],h[N],g[N];build(l);
 for(int i=0;i<n;i++){h[i]=0;for(int j=0;j<=i;j++)G[i][j]=0;}
 for(int r=0;r<m;r++){int nz[N],t=0;for(int i=0;i<n;i++)if(A[r][i])nz[t++]=i;for(int a=0;a<t;a++){int i=nz[a];double z=A[r][i];for(int b=0;b<=a;b++)G[i][nz[b]]+=z*A[r][nz[b]];h[i]+=z*B[r];}}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)G[j][i]=G[i][j];
 for(int i=0;i<n;i++)if(x[i]>UB[i])x[i]=UB[i];
 for(int i=0;i<n;i++){g[i]=-h[i];for(int j=0;j<n;j++)g[i]+=G[i][j]*x[j];}
 for(int it=1;it<=2000;it++){double mv=0;
  for(int i=0;i<n;i++){double y=x[i]-g[i]/G[i][i];if(y<0)y=0;if(y>UB[i])y=UB[i];double d=y-x[i];if(d!=0){x[i]=y;for(int j=0;j<n;j++)g[j]+=d*G[i][j];d=fabs(d);if(d>mv)mv=d;}}
  if(it==3||it%10==0||mv<1e-9){double y[M],mx=0;for(int r=0;r<m;r++){y[r]=B[r];for(int i=0;i<n;i++)y[r]-=A[r][i]*x[i];if(fabs(y[r])>mx)mx=fabs(y[r]);}
   if(mx<1e-3)return 0;
   ll Y[M];memset(Y,0,sizeof Y);for(int r=0;r<m;r++)Y[r]=llround(y[r]/mx*1e6);
   if(exact(Y)){learn(l,Y);return 1;}
   if(mv<1e-9)return 0;}}
 return 0;}
static int same(int r,int i){if(!i||sup[i]!=sup[i-1])return 0;for(int a=0;a<r;a++)if(s[a][i]!=s[a][i-1])return 0;return 1;}
/* changing the sign of row r must not give a greater row */
static int flip(int r){for(int i=0;i<k;){int j=i+1,p=s[r][i]>0;for(;j<k&&same(r,j);j++)p+=s[r][j]>0;
  if((sup[i]>>r&1)&&(sup[i]&((1<<r)-1))){int q=j-i-p;if(p>q)return 1;if(p<q)return 0;}i=j;}return 1;}
static void cell(int r,int i){if(stopped)return;
 if(i==k){if(!flip(r))return;if(++nodes>limit){stopped=1;return;}
  double x[N];memcpy(x,w[r],sizeof x);if(r&&dead(x,r+1))return;
  if(r+1==c){if((sols+1)*c*k<=outcap)for(int a=0;a<c;a++)for(int j=0;j<k;j++)OUT[sols*c*k+a*k+j]=s[a][j];sols++;return;}
  memcpy(w[r+1],x,sizeof x);prep(r+2,0,ncy[r+2]);cell(r+1,0);return;}
 int in=sup[i]>>r&1;
 for(int v=1;v>=-1;v-=2){if(!in)v=0;
  if(v<0&&!(sup[i]&((1<<r)-1)))break;
  if(v>0&&same(r,i)&&s[r][i-1]<0)continue;
  s[r][i]=v;if(!cut(r+1,i,v))cell(r,i+1);
  if(!in)break;}}
EX ll signs(int cc,int kk,const int*S,ll lim,int*o,ll cap,ll*st){c=cc;k=kk;f=30-2*k;OUT=o;outcap=cap;limit=lim;certs=sols=nodes=0;stopped=0;
 for(int i=0;i<k;i++){sup[i]=S[i];int z=__builtin_popcount(S[i]);UB[i]=z==1?10:z==2?13:z==3?15:16;UB[k+i]=45*(18-2*z);}UB[2*k]=8*f; /* 16v, 13v, 11v, 10v <= 80; the slack is at most 45Z-170+sum W */
 for(int l=0;l<=RM;l++)ncy[l]=0;for(int i=0;i<2*k+1;i++)w[0][i]=i<k?11:10;
 double x[N];memcpy(x,w[0],sizeof x);if(!dead(x,0)){memcpy(w[0],x,sizeof x);cell(0,0);}
 st[0]=nodes;st[1]=certs;st[2]=stopped;return sols;}
