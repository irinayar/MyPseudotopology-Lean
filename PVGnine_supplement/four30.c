// clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib four30.c -o four30.dll      (the clang of a Lean toolchain works)
/* Laws with 30 classes on 18 sites and a symmetry of order 3 with four cycles.
   k moving orbits are columns. Column i has type T[i] on the fixed sites 1,2,3: 0 = equal (sum 3), a = site a is the other one (sum 1).
   Rows 0..3: sums over the cycles in {1,-1,3,-3}. Rows 4..6: values at the fixed sites 4,5,6.
   Either the fixed classes are given (g of them), or g=0 and all 64 possible fixed classes are allowed.
   Their masses are unknowns; classes that agree on the known rows are one unknown.
   A table is dropped only with an integer certificate. */
#define EX __declspec(dllexport)
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
void*memcpy(void*d,const void*s,unsigned long long k){char*a=d;const char*b=s;while(k--)*a++=*b++;return d;}
void*memset(void*d,int c,unsigned long long k){char*a=d;while(k--)*a++=(char)c;return d;}
int _fltused=0;
typedef long long ll;
static double fabs(double x){return x<0?-x:x;}
static int abs(int x){return x<0?-x:x;}
static ll llround(double x){return x<0?-(ll)(.5-x):(ll)(.5+x);}
#define R 7
#define N 80
#define M 64
static int k,T[12],lo,hi,part,parts,s[R][12];
static int P[64][R+1],np;                 /* fixed classes: type, then rows 0..6 */
static int nc[R+1],cell0[R+1][64],size[R+1][64],of[R+1][64]; /* cells after r rows: a representative, the number of classes, cell of a class */
static int A[M][N],B[M],m,n; static double UB[N];
static const double ubn[5]={0,40./11,90./19,6,8};
static ll cnt[R],ok[R],certs,keep,idx; static double w[R+1][N]; static int*OUT; static ll outcap;
static int tw[R];
static void fixedclasses(int g,const int*gp){np=0;if(g){np=g;for(int p=0;p<g;p++)for(int j=0;j<=R;j++)P[p][j]=gp[p*(R+1)+j];}else for(int t=0;t<4;t++)for(int c=0;c<16;c++)for(int o=0;o<8;o++){int S=t?1:3,x[R];for(int j=0;j<4;j++){x[j]=c>>j&1?1:-1;S+=3*x[j];}for(int j=0;j<3;j++){x[4+j]=o>>j&1?1:-1;S+=x[4+j];}if(S)continue;P[np][0]=t;for(int j=0;j<R;j++)P[np][j+1]=x[j];np++;}
 for(int r=0;r<=R;r++){nc[r]=0;for(int p=0;p<np;p++){int c=0;for(;c<nc[r];c++){int q=cell0[r][c],e=1;for(int j=0;j<=r;j++)e&=P[p][j]==P[q][j];if(e)break;}if(c==nc[r]){cell0[r][c]=p;size[r][c]=0;nc[r]++;}size[r][c]++;of[r][p]=c;}}}
static int xa(int t,int a){return t==a?-1:1;}
/* all equations for the rows 0..r-1; the last unknown is m-lo */
static void build(int r){int f=hi?nc[r]:0;n=k+f+(hi?1:0);m=0;
#define MV(E) for(int i=0;i<k;i++){int t=T[i];A[m][i]=E;}
#define FX(E) for(int c=0;c<f;c++){int*p=P[cell0[r][c]],t=p[0];A[m][k+c]=E;}if(hi)A[m][n-1]=0;
#define END(b) B[m++]=b;
 for(int a=1;a<=3;a++){MV(3*(t==a))FX(t==a)END(45)}
 MV(3*(t==0))FX(t==0)END(35)
 for(int q=0;q<r;q++){int*z=s[q];
  if(q<4){MV(((void)t,3*(abs(z[i])==3)))FX(((void)t,1))END(35)}
  for(int a=1;a<=3;a++){int g=q<4?1:3;MV(g*xa(t,a)*z[i])FX(xa(t,a)*p[q+1])END(-10)}
  for(int j=0;j<q;j++){int*y=s[j];if(q<4){MV(((void)t,z[i]*y[i]))FX(((void)t,3*p[q+1]*p[j+1]))END(-30)}
   else{int g=j<4?1:3;MV(((void)t,g*z[i]*y[i]))FX(((void)t,p[q+1]*p[j+1]))END(-10)}}}
 if(hi){for(int i=0;i<k;i++)A[m][i]=0;for(int c=0;c<f;c++)A[m][k+c]=1;A[m][n-1]=-1;B[m++]=lo;}
 for(int i=0;i<k;i++){int q=0;for(int j=0;j<r&&j<4;j++)q+=abs(s[j][i])==3;UB[i]=ubn[4-q];}
 for(int c=0;c<f;c++){int u=8*size[r][c];UB[k+c]=u<hi?u:hi;}if(hi)UB[n-1]=hi-lo;}
/* Multipliers that worked are kept for each number of rows. For fixed multipliers the maximum over the box is a sum over the columns,
   so a row that is only partly filled is dropped if the maximum is too small for every way to fill the rest. All numbers are integers. */
#define CA 40
static ll CY[R+1][CA][M],hits[R+1][CA],con[R+1][CA][12][4],suf[R+1][CA][13],pre[R+1][CA][13],rhs[R+1][CA],fix[R+1][CA];static int ncy[R+1];
static int exact(const ll*Y){ll b=0,mxs=0;for(int r=0;r<m;r++)b+=Y[r]*B[r];
 for(int i=0;i<n;i++){ll c=0;for(int r=0;r<m;r++)c+=Y[r]*A[r][i];if(c>0)mxs+=c*llround(209*UB[i]);if(mxs>=209*b)return 0;}
 certs++;return 1;}
static void one(int l,int q,int c){ /* the table of con for the value number c of the last row; A and UB belong to this value */
 const ll*Y=CY[l][q];for(int i=0;i<k;i++){ll z=0;for(int r=0;r<m;r++)z+=Y[r]*A[r][i];con[l][q][i][c]=z>0?z*llround(209*UB[i]):0;}
 ll z=0;for(int i=k;i<n;i++){ll y=0;for(int r=0;r<m;r++)y+=Y[r]*A[r][i];if(y>0)z+=y*llround(209*UB[i]);}fix[l][q]=z;z=0;for(int r=0;r<m;r++)z+=Y[r]*B[r];rhs[l][q]=209*z;}
static void sort(int l){for(int i=1;i<ncy[l];i++)for(int j=i;j&&hits[l][j]>hits[l][j-1];j--){ll z[M];memcpy(z,CY[l][j],sizeof z);memcpy(CY[l][j],CY[l][j-1],sizeof z);memcpy(CY[l][j-1],z,sizeof z);ll h=hits[l][j];hits[l][j]=hits[l][j-1];hits[l][j-1]=h;}}
static void prep(int l,int q0,int q1){if(!q0&&q1==ncy[l])sort(l);int sv[12],r=l-1;for(int i=0;i<k;i++)sv[i]=s[r][i];
 for(int c=0;c<4;c++){if(r>=4&&(c==0||c==3))continue;for(int i=0;i<k;i++)s[r][i]=2*c-3;build(l);for(int q=q0;q<q1;q++)one(l,q,c);}
 for(int i=0;i<k;i++)s[r][i]=sv[i];
 for(int q=q0;q<q1;q++){pre[l][q][0]=fix[l][q];suf[l][q][k]=0;for(int i=k-1;i>=0;i--){ll z=0;for(int c=0;c<4;c++)if(!(r>=4&&(c==0||c==3))&&con[l][q][i][c]>z)z=con[l][q][i][c];suf[l][q][i]=suf[l][q][i+1]+z;}}}
static int cut(int l,int i,int c){ /* column i of the last row gets the value number c */
 for(int q=0;q<ncy[l];q++){ll z=pre[l][q][i+1]=pre[l][q][i]+con[l][q][i][c];if(z+suf[l][q][i+1]<rhs[l][q]){hits[l][q]++;certs++;return 1;}}return 0;}
static void learn(int l,const ll*Y){if(!l)return;int q=ncy[l];if(q<CA)ncy[l]++;else{q=0;for(int j=1;j<CA;j++)if(hits[l][j]<hits[l][q])q=j;for(int j=0;j<CA;j++)hits[l][j]-=hits[l][j]>>3;}
 hits[l][q]=8;memcpy(CY[l][q],Y,sizeof CY[l][q]);prep(l,q,q+1);for(int i=0;i<k;i++)pre[l][q][i+1]=pre[l][q][i]+con[l][q][i][(s[l-1][i]+3)/2];}
static int dead(double*x,int l){static double G[N][N],h[N],g[N];
 for(int i=0;i<n;i++)for(int j=0;j<=i;j++)G[i][j]=0;for(int i=0;i<n;i++)h[i]=0;
 for(int r=0;r<m;r++){double a[N];for(int i=0;i<n;i++)a[i]=A[r][i];for(int i=0;i<n;i++)if(a[i]!=0){double c=a[i];for(int j=0;j<=i;j++)G[i][j]+=c*a[j];h[i]+=c*B[r];}}
 for(int i=0;i<n;i++)for(int j=0;j<i;j++)G[j][i]=G[i][j];
 for(int i=0;i<n;i++)if(x[i]>UB[i])x[i]=UB[i];
 for(int i=0;i<n;i++){g[i]=-h[i];for(int j=0;j<n;j++)g[i]+=G[i][j]*x[j];}
 for(int it=1;it<=2000;it++){double mv=0;
  for(int i=0;i<n;i++)if(G[i][i]>0){double y=x[i]-g[i]/G[i][i];if(y<0)y=0;if(y>UB[i])y=UB[i];double d=y-x[i];if(d!=0){x[i]=y;for(int j=0;j<n;j++)g[j]+=d*G[i][j];d=fabs(d);if(d>mv)mv=d;}}
  if(it%10==0||mv<1e-9){double y[M],mx=0;for(int r=0;r<m;r++){y[r]=B[r];for(int i=0;i<n;i++)y[r]-=A[r][i]*x[i];if(fabs(y[r])>mx)mx=fabs(y[r]);}
   if(mx<1e-4)return 0;
   ll Y[M];for(int r=0;r<M;r++)Y[r]=0;for(int r=0;r<m;r++)Y[r]=llround(y[r]/mx*1e6);
   /* exact: max of (Y A) v over the box < Y b ; 209 clears all denominators of the bounds */
   if(exact(Y)){learn(l,Y);return 1;}
   if(mv<1e-9)return 0;}}
 return 0;}
static void out(void){if((keep+1)*R*k<=outcap){int*o=OUT+keep*R*k;for(int j=0;j<R;j++)for(int i=0;i<k;i++)*o++=s[j][i];}keep++;}
static void start(int r,double*x){ /* start values from the table with one row less */
 double*y=w[r];for(int i=0;i<k;i++)x[i]=y[i];if(hi){int a=nc[r],b=nc[r+1];for(int c=0;c<b;c++){int q=of[r][cell0[r+1][c]];x[k+c]=y[k+q]*size[r+1][c]/size[r][q];}x[k+b]=y[k+a];}}
static void cell(int r,int i){
 if(i==k){
  if(tw[r]){int c=0;for(int t=0;t<k&&!c;t++)c=s[r][t]-s[r-1][t];if(c<0)return;}
  cnt[r]++;double x[N];build(r+1);start(r,x);if(dead(x,r+1))return;
  ok[r]++;if(r==R-1){out();return;}if(r==1&&idx++%parts!=part)return;
  memcpy(w[r+1],x,sizeof x);if(r<R-1)prep(r+2,0,ncy[r+2]);cell(r+1,0);return;}
 int tot=T[i]==0?3:1;for(int j=0;j<r;j++)tot+=s[j][i];
 int same=i&&T[i]==T[i-1];for(int j=0;j<r&&same;j++)same=s[j][i]==s[j][i-1];
 int left=r<4?3*(3-r)+3:R-1-r;
 for(int c=0;c<4;c++){int v=c==0?-3:c==1?-1:c==2?1:3;if(r>=4&&(c==0||c==3))continue;if(abs(tot+v)>left)continue;if(same&&v<s[r][i-1])continue;
  s[r][i]=v;if(cut(r+1,i,c))continue;if(r==3){int q=0;for(int j=0;j<4;j++)q+=abs(s[j][i])==3;if(q==4)continue;}
  cell(r,i+1);}}
EX ll run(int kk,const int*types,int l,int h,int g,const int*gp,const int*tt,int pa,int ps,int*o,ll cap,ll*stat){
 k=kk;lo=l;hi=h;for(int i=0;i<k;i++)T[i]=types[i];part=pa;parts=ps;OUT=o;outcap=cap;certs=keep=idx=0;for(int j=0;j<R;j++)cnt[j]=ok[j]=0;fixedclasses(g,gp);for(int j=0;j<R;j++)tw[j]=tt[j];
 for(int i=0;i<N;i++)w[0][i]=i<k?5:1;build(0);double x[N];memcpy(x,w[0],sizeof x);for(int j=0;j<=R;j++)ncy[j]=0;if(!dead(x,0)){memcpy(w[0],x,sizeof x);cell(0,0);}
 for(int i=0;i<R;i++){stat[2*i]=cnt[i];stat[2*i+1]=ok[i];}stat[14]=certs;return keep;}
