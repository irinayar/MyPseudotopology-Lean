/* no headers: compiled with the clang of the Lean toolchain */
typedef unsigned char u8; typedef unsigned long long u64; typedef long long i64;
#define KM 26
#define VM 60000
#define KEY 64
static double eps; 
typedef struct {int K; u8 P[KM],Z[KM]; u8 R[KM][KM];} St;
static void unpack(const u8*k,St*s){int K=0;while(K<KM-2&&k[K])K++;s->K=K;for(int i=0;i<K;i++){s->P[i]=k[i]>>5&1;s->Z[i]=k[i]&31;}
 int b=0;for(int i=0;i<K;i++){s->R[i][i]=0;for(int j=0;j<i;j++,b++){int v=k[KM-2+(b>>3)]>>(b&7)&1;s->R[i][j]=s->R[j][i]=v;}}}
static void pack(const St*s,const int*o,u8*k){for(int i=0;i<KEY;i++)k[i]=0;for(int i=0;i<s->K;i++)k[i]=128|s->P[o[i]]<<5|s->Z[o[i]];
 int b=0;for(int i=0;i<s->K;i++)for(int j=0;j<i;j++,b++)if(s->R[o[i]][o[j]])k[KM-2+(b>>3)]|=1<<(b&7);}
static u64 mix(u64 x){x^=x>>30;x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;x*=0x94d049bb133111ebULL;return x^(x>>31);}
typedef struct{const St*s;u8 best[KEY];int have,leaves;}Cn;
static int cmpk(const u8*a,const u8*b){for(int i=0;i<KEY;i++)if(a[i]!=b[i])return a[i]<b[i]?-1:1;return 0;}
static int rankc(u64*h,int*c,int K){int m=0;for(int i=0;i<K;i++){int r=0;for(int j=0;j<K;j++)if(h[j]<h[i])r++;c[i]=r;}for(int i=0;i<K;i++){int f=1;for(int j=0;j<i;j++)if(c[j]==c[i])f=0;m+=f;}return m;}
static void rec(Cn*q,int*c,int m){const St*s=q->s;int K=s->K;u64 h[KM];
 while(m<K){for(int i=0;i<K;i++){u64 x=0;for(int j=0;j<K;j++)if(s->R[i][j])x+=mix(c[j]*1000003ULL+77);h[i]=mix(x+7)>>8|((u64)c[i]<<56);}int m2=rankc(h,c,K);if(m2==m)break;m=m2;}
 if(m==K){int o[KM];for(int i=0;i<K;i++)o[c[i]]=i;u8 k[KEY];pack(s,o,k);q->leaves++;if(!q->have||cmpk(k,q->best)<0){for(int i=0;i<KEY;i++)q->best[i]=k[i];q->have=1;}return;}
 int t=99;for(int i=0;i<K;i++)for(int j=0;j<i;j++)if(c[i]==c[j]&&c[i]<t)t=c[i];
 int seen[KM],ns=0;for(int i=0;i<K;i++)if(c[i]==t){int tw=0;for(int a=0;a<ns&&!tw;a++){int j=seen[a],eq=1;for(int k=0;k<K&&eq;k++)if(k!=i&&k!=j&&s->R[i][k]!=s->R[j][k])eq=0;tw=eq;}if(tw)continue;seen[ns++]=i;
  if(q->leaves>300)return;int c2[KM];for(int k=0;k<K;k++)c2[k]=c[k]+(c[k]==t&&k!=i);rec(q,c2,m+1);}}
static void canon(const St*s,u8*out){Cn q;q.s=s;q.have=0;q.leaves=0;u64 h[KM];int c[KM];for(int i=0;i<s->K;i++)h[i]=s->P[i]*64+s->Z[i];int m=rankc(h,c,s->K);rec(&q,c,m);for(int i=0;i<KEY;i++)out[i]=q.best[i];}
/* Gram of block means */
static double off(int pi,int pj,int r){return pi==pj?(1+eps-4*r):(-1+eps+4*r);}
static double dia(int z){return 5+eps+(2-2*eps)/z;}
typedef struct{int K;double L[KM][KM];int ok;int nv;u8 part;u8 (*V)[KM];double*nrm;const St*s;}F;
static void factor(const St*s,double L[KM][KM]){int K=s->K;for(int i=0;i<K;i++){for(int j=0;j<=i;j++){double x=i==j?dia(s->Z[i]):off(s->P[i],s->P[j],s->R[i][j]);for(int k=0;k<j;k++)x-=L[i][k]*L[j][k];
   if(i==j)L[i][i]=x>1e-9?__builtin_sqrt(x):0;else L[i][j]=L[j][j]>0?x/L[j][j]:0;}}}
static int genv(const St*s,double L[KM][KM],int p,u8(*V)[KM],double*nr,int max){int K=s->K,n=0;double y[KM],acc[KM+1];int ch[KM];double lim=dia(1)+1e-7;acc[0]=0;int i=0;ch[0]=-1;
 while(i>=0){if(i==K){if(n<max){for(int j=0;j<K;j++)V[n][j]=ch[j];nr[n]=acc[K];}n++;i--;continue;}
  ch[i]++;if(ch[i]>1){i--;continue;}double x=off(p,s->P[i],ch[i]);for(int k=0;k<i;k++)x-=L[i][k]*y[k];
  if(L[i][i]>0)y[i]=x/L[i][i];else{if(x>1e-3||x<-1e-3)continue;y[i]=0;}
  double a=acc[i]+y[i]*y[i];if(a>lim)continue;acc[i+1]=a;i++;if(i<K)ch[i]=-1;}
 return n;}
extern void*malloc(u64);extern void free(void*);
/* phase 1: columns c (m rows, n cols), rhs>=0 wanted; returns 1 if feasible or undecided */
static int lpfeas(double*T,int m,int n,int W){ /* T: (m+1)x W, last col rhs, W=n+1 ; artificial basis implicit */
 double*o=T+(u64)m*W;for(int j=0;j<=n;j++){o[j]=0;for(int i=0;i<m;i++)o[j]+=T[(u64)i*W+j];}
 for(int it=0;it<400;it++){if(o[n]<1e-6)return 1;int c=-1;double b=1e-9;if(it<150){for(int j=0;j<n;j++)if(o[j]>b){b=o[j];c=j;}}else for(int j=0;j<n;j++)if(o[j]>1e-9){c=j;break;}
  if(c<0)return 0;int r=-1;double q=0;for(int i=0;i<m;i++){double t=T[(u64)i*W+c];if(t>1e-9){double x=T[(u64)i*W+n]/t;if(r<0||x<q-1e-12){r=i;q=x;}}}
  if(r<0)return 1;double pv=T[(u64)r*W+c];for(int j=0;j<=n;j++)T[(u64)r*W+j]/=pv;
  for(int i=0;i<=m;i++)if(i!=r){double f=T[(u64)i*W+c];if(f!=0)for(int j=0;j<=n;j++)T[(u64)i*W+j]-=f*T[(u64)r*W+j];}}
 return 1;}
/* expand states; out: keys; returns number (may exceed cap: then incomplete, -1) ; stat: [complete, lp-pruned, dead] */
__declspec(dllexport) i64 expand(const u8*in,i64 N,u8*out,i64 cap,int n,int a,int b,int ta,int tb,u8*full,i64*stat){
 eps=4.0/(n-2);i64 no=0;u8(*V[2])[KM];double*nr[2];for(int p=0;p<2;p++){V[p]=malloc(VM*KM);nr[p]=malloc(VM*8);}double*T=malloc(sizeof(double)*(KM+4)*(2*VM+2));
 for(i64 q=0;q<N;q++){St s;unpack(in+q*KEY,&s);int K=s.K,ra=a,rb=b,mx=0;for(int i=0;i<K;i++)if(s.P[i])rb-=s.Z[i];else{ra-=s.Z[i];if(s.Z[i]>mx)mx=s.Z[i];}
  int g[KM],nd=0;for(int i=0;i<K;i++){int x=s.Z[i]-1;for(int j=0;j<K;j++)if(s.R[i][j])x+=s.P[i]==s.P[j]?-s.Z[j]:s.Z[j];g[i]=(s.P[i]?tb:ta)-x;nd+=g[i]!=0;}
  if(ra==0&&rb==0){if(!nd){for(int i=0;i<KEY;i++)full[stat[0]*KEY+i]=in[q*KEY+i];stat[0]++;}continue;}
  double L[KM][KM];factor(&s,L);int nv[2]={0,0};if(ra>0)nv[0]=genv(&s,L,0,V[0],nr[0],VM);if(rb>0)nv[1]=genv(&s,L,1,V[1],nr[1],VM);
  if(nv[0]>VM||nv[1]>VM){stat[3]++;return -2;}
  int nc=nv[0]+nv[1],m=K+2,W=nc+1;
  for(int i=0;i<K;i++){int sg=g[i]<0?-1:1;double*t=T+(u64)i*W;for(int j=0;j<nv[0];j++)t[j]=V[0][j][i]?(s.P[i]==0?-sg:sg):0;for(int j=0;j<nv[1];j++)t[nv[0]+j]=V[1][j][i]?(s.P[i]==1?-sg:sg):0;t[nc]=g[i]*sg;}
  for(int j=0;j<nc;j++){T[(u64)K*W+j]=j<nv[0];T[(u64)(K+1)*W+j]=j>=nv[0];}T[(u64)K*W+nc]=ra;T[(u64)(K+1)*W+nc]=rb;
  if(!lpfeas(T,m,nc,W)){stat[1]++;continue;}
  int piv=-1;i64 bc=1LL<<60;
  for(int i=0;i<K;i++)if(g[i]){i64 c=0;for(int p=0;p<2;p++)for(int j=0;j<nv[p];j++)c+=V[p][j][i];if(c<bc){bc=c;piv=i;}}
  if(piv<0&&K)piv=-1;
  for(int p=0;p<2;p++){int room=p?rb:ra;if(room<=0)continue;if(piv<0&&p==1&&ra>0)continue;
   for(int j=0;j<nv[p];j++){if(piv>=0&&!V[p][j][piv])continue;int mz=room;if(p==0&&mx&&mx<mz)mz=mx;
    for(int z=1;z<=mz;z++){if(nr[p][j]>dia(z)+1e-7)break;
     St t=s;t.K=K+1;t.P[K]=p;t.Z[K]=z;t.R[K][K]=0;for(int i=0;i<K;i++)t.R[K][i]=t.R[i][K]=V[p][j][i];
     if(no>=cap)return -1;canon(&t,out+no*KEY);no++;}}}}
 for(int p=0;p<2;p++){free(V[p]);free(nr[p]);}free(T);return no;}
int DllMainCRTStartup(void*a,unsigned r,void*c){return 1;}
