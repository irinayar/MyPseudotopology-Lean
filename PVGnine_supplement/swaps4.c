/* Laws with exactly 30 classes on 18 sites and a symmetry sigma that exchanges exactly c pairs of sites ("cycles").  Used by swaps4.py.
   clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib swaps4.c -o swaps4.dll
   A table has k+f columns: k orbits {x, sigma x} with the type sp (sp = (x_i-x_i')/2 in 0,1,-1), and f fixed classes.  The unknown of a column is W = 2v for an orbit and W = v for
   a fixed class, where v is the probability of one class in the unit 1/170.  The rows are the c cycles (the value is (x_i+x_i')/2, so it is 0 if the orbit splits the pair) and the 18-2c other sites.
   Equations: sum W = 170;  sum W sp_i^2 = 90;  sum W sp_i sp_j = 0;  sum W s_a s_b = -10 for two rows a, b.
   Inequalities, with a slack variable: for every column x the sum of W g(x,z) is at most 160, where g = (u^2+4q^2-4)/16 = W(x,z)+W(x,sigma z), q = sp_x.sp_z, and u is the product of x and z on
   the sites of the pairs that both do not split and the other sites.  If u is not known, g is the least possible value.
   Every table that is dropped has integer multipliers for these equations that give a contradiction; they are tested with integers in exact() and cut(). */
#define EX __declspec(dllexport)
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
void*memcpy(void*d,const void*s,unsigned long long k){char*a=d;const char*b=s;while(k--)*a++=*b++;return d;}
void*memset(void*d,int c,unsigned long long k){char*a=d;while(k--)*a++=(char)c;return d;}
int _fltused=0;
typedef long long ll;
static double fabs(double x){return x<0?-x:x;}
static int abs(int x){return x<0?-x:x;}
static ll llround(double x){return x<0?-(ll)(.5-x):(ll)(.5+x);}
#define KM 24
#define RM 18
#define N 48
#define M 160
static int c,K,k,f,R,sp[KM][9],qq[KM][KM],s[RM][KM],A[M][N],B[M],UB[N],ubc[KM],kind[KM],m,n,gm[KM][KM];
static ll cnt[RM+1],ok[RM+1],certs,sols,nodes,limit; static int stopped,maxr; static double w[RM+1][N]; static int*OUT; static ll outcap;
/* least value of (u^2+4q^2-4)/16, where u is the product of the columns on the parts that both do not split */
static void gmin(int r){for(int x=0;x<K;x++)for(int z=0;z<=x;z++){int u=0,L=0;
  for(int a=0;a<R;a++){int t=a<c?2:1;if(a<c&&(sp[x][a]||sp[z][a]))continue;if(a<r)u+=t*s[a][x]*s[a][z];else L+=t;}
  if(x==z){u=0;for(int a=0;a<c;a++)u+=sp[x][a]?0:2;u+=R-c;L=0;}
  int q=abs(qq[x][z]),a=abs(u)-L;if(a<0)a=0;while((a&3)!=((q&1)?0:2))a++;gm[x][z]=gm[z][x]=(a*a+4*q*q-4)/16;}}
static void build(int r,int g){n=2*K;m=0;
 for(int a=0;a<c;a++)for(int b=0;b<=a;b++){for(int i=0;i<n;i++)A[m][i]=i<K?sp[i][a]*sp[i][b]:0;B[m++]=a==b?90:0;}
 for(int i=0;i<n;i++)A[m][i]=i<K;B[m++]=170;
 gmin(g);for(int x=0;x<K;x++){for(int i=0;i<K;i++)A[m][i]=gm[x][i];for(int i=0;i<K;i++)A[m][K+i]=i==x;B[m++]=160;}
 for(int a=0;a<r;a++)for(int b=0;b<a;b++){for(int i=0;i<n;i++)A[m][i]=i<K?s[a][i]*s[b][i]:0;B[m++]=-10;}
 for(int i=0;i<K;i++){UB[i]=ubc[i];UB[K+i]=160;}}
#define CA 30
static ll CY[RM+1][CA][M],hits[RM+1][CA],con[RM+1][CA][KM][3],suf[RM+1][CA][KM+1],pre[RM+1][CA][KM+1],rhs[RM+1][CA],fix[RM+1][CA];static int ncy[RM+1];
static int exact(const ll*Y){ll b=0,mx=0;for(int r=0;r<m;r++)b+=Y[r]*B[r];for(int i=0;i<n;i++){ll z=0;for(int r=0;r<m;r++)z+=Y[r]*A[r][i];if(z>0)mx+=z*UB[i];if(mx>=b)return 0;}certs++;return 1;}
/* the equations of level l for the value of the last row; the numbers gm use only the rows before it */
static void prep(int l,int q0,int q1){int r=l-1,sv[KM];for(int i=0;i<K;i++)sv[i]=s[r][i];
 if(!q0&&q1==ncy[l])for(int i=1;i<ncy[l];i++)for(int j=i;j&&hits[l][j]>hits[l][j-1];j--){ll z[M];memcpy(z,CY[l][j],sizeof z);memcpy(CY[l][j],CY[l][j-1],sizeof z);memcpy(CY[l][j-1],z,sizeof z);ll h=hits[l][j];hits[l][j]=hits[l][j-1];hits[l][j-1]=h;}
 for(int i=0;i<K;i++)s[r][i]=1;build(l,l-1);for(int i=0;i<K;i++)s[r][i]=sv[i];
 int m1=m-r; /* the last r equations contain the last row */
 for(int q=q0;q<q1;q++){const ll*Y=CY[l][q];for(int i=0;i<K;i++){ll z=0,y=0;for(int a=0;a<m1;a++)z+=Y[a]*A[a][i];for(int a=m1;a<m;a++)y+=Y[a]*A[a][i];
   for(int v=0;v<3;v++){ll t=z+(v-1)*y;con[l][q][i][v]=t>0?t*UB[i]:0;}}
  ll z=0;for(int i=K;i<n;i++){ll y=0;for(int a=0;a<m;a++)y+=Y[a]*A[a][i];if(y>0)z+=y*UB[i];}fix[l][q]=z;z=0;for(int a=0;a<m;a++)z+=Y[a]*B[a];rhs[l][q]=z;
  pre[l][q][0]=fix[l][q];suf[l][q][K]=0;for(int i=K-1;i>=0;i--){ll t=0;if(r<c&&sp[i][r])t=con[l][q][i][1];else{t=con[l][q][i][0];if(con[l][q][i][2]>t)t=con[l][q][i][2];}suf[l][q][i]=suf[l][q][i+1]+t;}}}
static int cut(int l,int i,int v){for(int q=0;q<ncy[l];q++){ll z=pre[l][q][i+1]=pre[l][q][i]+con[l][q][i][v+1];if(z+suf[l][q][i+1]<rhs[l][q]){hits[l][q]++;certs++;return 1;}}return 0;}
static void learn(int l,const ll*Y){if(!l)return;int q=ncy[l];if(q<CA)ncy[l]++;else{q=0;for(int j=1;j<CA;j++)if(hits[l][j]<hits[l][q])q=j;for(int j=0;j<CA;j++)hits[l][j]-=hits[l][j]>>3;}
 hits[l][q]=8;memcpy(CY[l][q],Y,sizeof CY[l][q]);prep(l,q,q+1);for(int i=0;i<K;i++)pre[l][q][i+1]=pre[l][q][i]+con[l][q][i][s[l-1][i]+1];}
static int dead(double*x,int l){static double G[N][N],h[N],g[N];build(l,l);
 for(int i=0;i<n;i++){h[i]=0;for(int j=0;j<=i;j++)G[i][j]=0;}
 for(int r=0;r<m;r++){int nz[N],t=0;for(int i=0;i<n;i++)if(A[r][i])nz[t++]=i;for(int a=0;a<t;a++){int i=nz[a];double z=A[r][i];for(int b=0;b<=a;b++)G[i][nz[b]]+=z*A[r][nz[b]];h[i]+=z*B[r];}}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)G[j][i]=G[i][j];
 for(int i=0;i<n;i++)if(x[i]>UB[i])x[i]=UB[i];
 for(int i=0;i<n;i++){g[i]=-h[i];for(int j=0;j<n;j++)g[i]+=G[i][j]*x[j];}
 for(int it=1;it<=3000;it++){double mv=0;
  for(int i=0;i<n;i++){double y=x[i]-g[i]/G[i][i];if(y<0)y=0;if(y>UB[i])y=UB[i];double d=y-x[i];if(d!=0){x[i]=y;for(int j=0;j<n;j++)g[j]+=d*G[i][j];d=fabs(d);if(d>mv)mv=d;}}
  if(it==3||it%10==0||mv<1e-9){double y[M],mx=0;for(int r=0;r<m;r++){y[r]=B[r];for(int i=0;i<n;i++)y[r]-=A[r][i]*x[i];if(fabs(y[r])>mx)mx=fabs(y[r]);}
   if(mx<1e-3)return 0;
   ll Y[M];memset(Y,0,sizeof Y);for(int r=0;r<m;r++)Y[r]=llround(y[r]/mx*1e6);
   if(exact(Y)){learn(l,Y);return 1;}
   if(mv<1e-9)return 0;}}
 return 0;}
#define KIND(i) (kind[i]==kind[i-1])
#define SAME(a,i) (s[a][i]==s[a][i-1])
#define CUT(l,i) cut(l,i,s[l-1][i])
/* The unmoved sites.  For every partial table there is a list of the rows that are still possible.  A row is a number with the bit K-1-i for the value 1 in column i.  A row that is impossible together with the rows above stays impossible.
   Columns of the same kind that are equal so far form blocks.  Rows that differ by permutations in the blocks are possible or impossible together, so only the greatest one is tested. */
#define LC 3000000
static unsigned LI[RM+1][LC],RP[RM+1][LC/4]; static int nL[RM+1],nR[RM+1],overflow;
static int blk[RM+1][KM],fr[KM]; /* fr: the orbit splits every pair; before the first unmoved site the sign of such a column is free */
static void blocks(int r){blk[r][0]=0;for(int i=1;i<K;i++){int a=0;if(KIND(i)){for(;a<r&&SAME(a,i);a++){}blk[r][i]=a==r;}else blk[r][i]=0;}}
static unsigned rep(int r,unsigned t){if(r==c)for(int i=0;i<k;i++)if(fr[i])t|=1u<<(K-1-i);for(int i=0;i<K;){int j=i+1,p=t>>(K-1-i)&1;for(;j<K&&blk[r][j];j++)p+=t>>(K-1-j)&1;for(int a=i;a<j;a++){unsigned b=1u<<(K-1-a);if(a-i<p)t|=b;else t&=~b;}i=j;}return t;}
static int find(const unsigned*a,int n,unsigned t){int l=0,h=n;while(l<h){int q=(l+h)/2;if(a[q]>t)l=q+1;else h=q;}return l<n&&a[l]==t;}
static void setrow(int r,unsigned t){for(int i=0;i<K;i++)s[r][i]=(t>>(K-1-i)&1)?1:-1;}
static int balance(int r){for(int i=0;i<K;i++){int S=0;for(int a=0;a<=r;a++)S+=(a<c?2:1)*s[a][i];if(abs(S)>R-1-r)return 0;}return 1;}
static void sortd(unsigned*a,int n){ /* heap sort, greatest first */
 for(int st=n/2-1,en=n;en>1;){unsigned v;if(st>=0)v=a[st--];else{v=a[--en];a[en]=a[0];if(en==1){a[0]=v;break;}}
  int i=st+1;if(en<n)i=0;for(;;){int j=2*i+1;if(j>=en)break;if(j+1<en&&a[j+1]<a[j])j++;if(a[j]>=v)break;a[i]=a[j];i=j;}a[i]=v;}}
static void expand(int r,int i,unsigned t,unsigned u){ /* all rows with the greatest row t */
 if(i>=K){if(nL[r]<LC)LI[r][nL[r]++]=u;else overflow=1;return;}
 int j=i+1,p=t>>(K-1-i)&1;for(;j<K&&blk[r][j];j++)p+=t>>(K-1-j)&1;int z=j-i;
 for(unsigned q=0;q<1u<<z;q++)if((r==c&&fr[i])||__builtin_popcount(q)==p)expand(r,j,t,u|q<<(K-j));}
static int longest; /* the greatest number of rows in a list RP; the lists have room for LC/4 rows */
static void deeper(int r,double*x);
/* LI[r]: all rows that are possible as row r or later; RP[r]: the greatest ones */
static void choose(int r){double x[N];for(int a=0;a<nR[r]&&!stopped;a++){unsigned t=RP[r][a];setrow(r,t);if(!balance(r))continue;
  if(r==R-1){if((sols+1)*R*K<=outcap)for(int b=0;b<R;b++)for(int j=0;j<K;j++)OUT[sols*R*K+b*K+j]=s[b][j];sols++;continue;}
  memcpy(x,w[r],sizeof x);if(dead(x,r+1))continue; /* gives the start values */
  int q=0;for(int b=0;b<nL[r];b++)if(LI[r][b]!=t&&rep(r,LI[r][b])<=t)LI[r+1][q++]=LI[r][b];nL[r+1]=q;if(q<R-1-r)continue;
  memcpy(w[r+1],x,sizeof x);deeper(r+1,x);}}
static void deeper(int r,double*x0){blocks(r);prep(r+1,0,ncy[r+1]);nR[r]=0;
 for(int b=0;b<nL[r]&&!stopped;b++){unsigned t=LI[r][b];if(rep(r,t)!=t)continue;cnt[r]++;if(++nodes>limit)stopped=1;setrow(r,t);int z=0;for(int i=0;i<K&&!z;i++)z=CUT(r+1,i);if(z)continue;
  double x[N];memcpy(x,w[r],sizeof x);if(dead(x,r+1))continue;ok[r]++;if(nR[r]<LC/4){RP[r][nR[r]++]=t;if(nR[r]>longest)longest=nR[r];}else overflow=1;}
 int q=0;for(int b=0;b<nL[r];b++)if(find(RP[r],nR[r],rep(r,LI[r][b])))LI[r][q++]=LI[r][b];nL[r]=q;if(q>=R-r)choose(r);}
static void cell(int r,int i){if(stopped)return;
 if(i==K){cnt[r]++;if(++nodes>limit){stopped=1;return;}
  double x[N];memcpy(x,w[r],sizeof x);if(dead(x,r+1))return;ok[r]++;
  if(r+1==maxr){if((sols+1)*R*K<=outcap)for(int a=0;a<R;a++)for(int j=0;j<K;j++)OUT[sols*R*K+a*K+j]=s[a][j];sols++;return;}
  if(r==c&&maxr==R){unsigned t=0;for(int a=0;a<K;a++)t=2*t+(s[r][a]>0);if(nR[r]<LC/4){RP[r][nR[r]++]=t;if(nR[r]>longest)longest=nR[r];}else overflow=1;return;}
  memcpy(w[r+1],x,sizeof x);prep(r+2,0,ncy[r+2]);
  cell(r+1,0);return;}
 int spl=r<c&&sp[i][r];
 for(int v=1;v>=-1;v-=2){if(spl)v=0;
  if(!spl){ /* sign of the column, equal columns, equal rows, balance */
   if(v<0){int a=0;for(;a<r&&!s[a][i];a++);if(a==r)break;}
   int S=0,L=0;for(int a=0;a<r;a++)S+=(a<c?2:1)*s[a][i];S+=(r<c?2:1)*v;for(int a=r+1;a<R;a++)if(a>=c)L++;else if(!sp[i][a])L+=2;if(abs(S)>L)continue;
   if(i&&kind[i]==kind[i-1]&&v>s[r][i-1]){int a=0;for(;a<r&&s[a][i]==s[a][i-1];a++);if(a==r)continue;}
   if(r>c&&v>s[r-1][i]){int a=0;for(;a<i&&s[r][a]==s[r-1][a];a++);if(a==i)continue;}}
  s[r][i]=v;if(!cut(r+1,i,v))cell(r,i+1);
  if(spl)break;}}
static void start(int cc,int kk,int ff,const int*types,const int*kd,int mr,ll lim,int*o,ll cap){
 c=cc;k=kk;f=ff;K=k+f;R=18-c;maxr=mr;limit=lim;OUT=o;outcap=cap;certs=sols=nodes=0;stopped=overflow=longest=0;
 for(int i=0;i<K;i++){int z=0;for(int a=0;a<c;a++){sp[i][a]=i<k?types[i*c+a]:0;z+=abs(sp[i][a]);}kind[i]=kd[i];ubc[i]=i>=k?8:z==1?10:z==2?13:z==3?15:16;} /* 16v, 13v, 11v, 10v <= 80 */
 for(int i=0;i<K;i++)for(int j=0;j<K;j++){qq[i][j]=0;for(int a=0;a<c;a++)qq[i][j]+=sp[i][a]*sp[j][a];}
 for(int r=0;r<=RM;r++){cnt[r]=ok[r]=0;ncy[r]=0;}for(int i=0;i<N;i++)w[0][i]=i<k?11:i<K?5:10;}
static ll report(ll*stat){for(int i=0;i<R;i++){stat[2*i]=cnt[i];stat[2*i+1]=ok[i];}stat[2*R]=certs;stat[2*R+1]=stopped|overflow;stat[2*R+2]=longest;return sols;}
/* all tables of the c rows of the cycles, up to permutations and signs of the columns */
EX ll tables(int cc,int kk,int ff,const int*types,const int*kd,ll lim,int*o,ll cap,ll*stat){start(cc,kk,ff,types,kd,cc,lim,o,cap);
 double x[N];memcpy(x,w[0],sizeof x);if(!dead(x,0)){memcpy(w[0],x,sizeof x);prep(1,0,0);cell(0,0);}return report(stat);}
/* all tables with the given rows tab of the cycles */
EX ll extend(int cc,int kk,int ff,const int*types,const int*kd,const int*tab,ll lim,int*o,ll cap,ll*stat){start(cc,kk,ff,types,kd,18-cc,lim,o,cap);
 for(int i=0;i<K;i++){fr[i]=i<k;for(int a=0;a<c;a++){s[a][i]=tab[a*K+i];if(!sp[i][a])fr[i]=0;}}
 double x[N];memcpy(x,w[0],sizeof x);if(dead(x,c))return report(stat);
 int r=c;memcpy(w[r],x,sizeof x);nR[r]=0;cell(r,0);if(stopped)return report(stat);
 blocks(r);nL[r]=0;for(int a=0;a<nR[r];a++)expand(r,0,RP[r][a],0);sortd(LI[r],nL[r]);sortd(RP[r],nR[r]);if(nL[r]>=R-r)choose(r);return report(stat);}
