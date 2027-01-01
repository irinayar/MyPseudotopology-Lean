/* Second program for the block matrices of laws with n+10 classes, written separately from tenmore.c (see tensecond.py).
   The blocks are added one after the other in a fixed order. For each new block its joins to the earlier blocks are chosen
   one by one. A factor L D L^T of the matrix Q, divided by the block sizes, is carried along in floating point. It only
   proposes integer vectors y. A branch is dropped because of Q only if y^T(fQ)y < 0 in exact integer arithmetic,
   f = (n-2)/4; this is the function neg. A proposal that is not confirmed is counted, and the branch is kept.
   Compiled with -DFLOAT the program believes every proposal; then it is faster, and its list is not proved.
   Equal blocks j<k of the same part: among the other blocks, the first one that is joined to exactly one of j and k is joined to j. Some labelling
   has this property for all such pairs, for example the one with the lexicographically largest adjacency matrix. */
#define EXPORT __declspec(dllexport)
typedef long long ll; typedef unsigned int u32;
#define M 40
#define EPS 1e-7
int _fltused=0; int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
static int m,s[M],c[M],need[M]; static u32 N[M]; static double L[M][M],D[M],e; static int restp[M+1],restm[M+1];
static u32*out; static ll cnt,cap,nodes,limit,f,bad; EXPORT ll unconfirmed(void){return bad;}
static void add(int t);
/* Is there y on the blocks 0..p and t with y^T(fQ)y < 0? L[t][0..p] is known, N contains the joins of 0..p, and g is the
   join of p and t. zero: the pivot of p is 0 and the entry of t after the elimination is v. */
static int neg(int t,int p,int g,int zero,double v){
#ifdef FLOAT
  return 1;
#endif
  double x[M]; ll y[M]; x[t]=1;
  for(int a=p;a>=0;a--){ double z=-L[t][a]; if(a==p&&zero) z=-(5+e+2)/v; for(int b=a+1;b<=p;b++) z-=L[b][a]*x[b]; x[a]=z; }
  x[p+1<t?p+1:t]=1; /* place p+1 stands for t */
  double big=0; for(int a=0;a<=p+1;a++){ int i=a>p?t:a; double z=x[a]/s[i]; x[a]=z; if(z<0) z=-z; if(z>big) big=z; }
  for(int a=0;a<=p+1;a++){ double z=x[a]*(1048576.0/big); y[a]=(ll)(z<0?z-0.5:z+0.5); }
  ll tot=0;
  for(int a=0;a<=p+1;a++){ int i=a>p?t:a; ll si=s[i],w=0;
    for(int b=0;b<a;b++){ int jo=a>p&&b==p?g:(int)(N[i]>>b&1); w+=s[b]*y[b]*(1+f*c[i]*c[b]*(1-4*jo)); }
    tot+=y[a]*(2*si*w+y[a]*(si*si*(5*f+1)+si*(2*f-2))); }
  if(tot<0) return 1; bad++; return 0;
}
/* join number p of block t; y = row of the factor so far, piv = pivot so far, eq = row t equals row t-1 so far */
static void bit(int t,int p,double piv,int r,int eq){
  if(p==t){
    nodes++; if(nodes>limit) return;
    for(int k=0;k<t;k++){ if(s[k]!=s[t]||c[k]!=c[t]) continue; u32 x=(N[k]^N[t])&~(1u<<k|1u<<t); if(x&&!(N[k]>>__builtin_ctz(x)&1)) return; }
    for(int j=0;j<t;j++) for(int k=j+1;k<t;k++){ if(s[j]!=s[k]||c[j]!=c[k]) continue; u32 x=(N[j]^N[k])&~(1u<<j|1u<<k); if(x&&!(N[j]>>__builtin_ctz(x)&1)) return; }
    /* the sums of every block so far must still be reachable with the later blocks */
    for(int j=0;j<=t;j++){ int q=need[j]; for(u32 x=N[j];x;x&=x-1){ int b=__builtin_ctz(x); q-=c[b]*c[j]*s[b]; }
      int up=c[j]>0?restp[t+1]:restm[t+1],dn=c[j]>0?restm[t+1]:restp[t+1]; if(q>up||q<-dn) return; }
    D[t]=piv; add(t+1); return; }
  int same=eq&&p<t-1;
  for(int g=1;g>=0;g--){
    if(g&&(N[t]&N[p])) continue;
    if(same&&g&&!(N[t-1]>>p&1)) continue;
    double v=e+c[p]*c[t]*(1-4*g); for(int q=0;q<p;q++) if(D[q]>EPS) v-=L[p][q]*L[t][q]*D[q];
    double pv=piv; if(D[p]>EPS){ L[t][p]=v/D[p]; pv-=v*v/D[p]; if(pv<-EPS&&neg(t,p,g,0,0)) continue; }
    else { L[t][p]=0; if((v>1e-3||v<-1e-3)&&neg(t,p,g,1,v)) continue; }
    if(g){ N[t]|=1u<<p; N[p]|=1u<<t; }
    bit(t,p+1,pv,r,same&&(int)(N[t-1]>>p&1)==g);
    if(g){ N[t]&=~(1u<<p); N[p]&=~(1u<<t); }
  }
}
static void add(int t){
  if(nodes>limit) return;
  if(t==m){ if(cnt<cap) for(int k=0;k<m;k++) out[cnt*m+k]=N[k]; cnt++; return; }
  bit(t,0,5+e+(2-2*e)/s[t],0,t>0&&s[t]==s[t-1]&&c[t]==c[t-1]);
}
EXPORT ll search2(int m_,ll f_,int*s_,int*c_,int*need_,u32*out_,ll cap_,ll limit_,ll*nodes_){
  m=m_; f=f_; e=1.0/f; bad=0; out=out_; cap=cap_; limit=limit_; cnt=nodes=0;
  for(int i=0;i<m;i++){ s[i]=s_[i]; c[i]=c_[i]; need[i]=need_[i]; N[i]=0; }
  restp[m]=restm[m]=0; for(int i=m-1;i>=0;i--){ restp[i]=restp[i+1]+(c[i]>0?s[i]:0); restm[i]=restm[i+1]+(c[i]<0?s[i]:0); }
  add(0); *nodes_=nodes; return nodes>limit?-1:cnt;
}
