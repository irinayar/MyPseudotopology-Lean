/* Laws on n sites with n+10 classes (n = 2 mod 4): all graphs without triangles on the blocks of one partition such that
   the row sums are right and Q is positive semidefinite (see tenmore.py).
   One row after the other; the next row is the one with the fewest open joins. R[t] is the Schur complement after t rows,
   in floating point, with the entries of unjoined pairs. It only proposes integer vectors y. A branch is dropped because
   of Q only if y^T(fQ)y < 0 in exact integer arithmetic, f = (n-2)/4; this is the function neg. */
#define EXPORT __declspec(dllexport)
typedef long long ll; typedef unsigned int u32;
#define M 40
static int n,s[M],side[M]; static u32 N[M]; static double R[M+1][M][M]; static u32 C0[M+1][M],C1[M+1][M];
static double J4; static double G[M][M]; static int od[M];
static ll K0[M][M],J; /* f Q on the blocks, without joins; a join of a and b subtracts J s_a s_b */
static ll bad; /* proposals that were not confirmed; the branch is then kept */
EXPORT ll unconfirmed(void){return bad;} static u32 *out; static ll cnt,cap,nodes,limit;
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;} int _fltused=0;
static inline int sg(int a,int b){return side[a]==side[b]?1:-1;}
static void row(int t,u32 left,int*rem);
/* Is there y on the first t rows and i, j (joined or not) with y^T(fQ)y < 0? i = j is allowed. */
static int neg(int t,int i,int j,int joined){
  double w[M]; int v[M],m=0; ll y[M];
  if(i==j){ w[0]=1; v[m++]=i; }
  else { double q=R[t][i][j]-(joined?J4*s[i]*s[j]:0),p=R[t][i][i],r=R[t][j][j]; v[0]=i;v[1]=j;m=2;
    if(p>=r&&p>0){ w[1]=1; w[0]=-q/p; } else if(r>0){ w[0]=1; w[1]=-q/r; } else { w[0]=1; w[1]=q>0?-1:1; } }
  for(int a=t-1;a>=0;a--){ double z=0; for(int b=0;b<m;b++) z-=G[a][v[b]]*w[b]; w[m]=z; v[m++]=od[a]; }
  double big=0; for(int a=0;a<m;a++){ double z=w[a]<0?-w[a]:w[a]; if(z>big) big=z; }
  if(!(big>0)) { bad++; return 0; }
  for(int a=0;a<m;a++){ double z=w[a]*(1048576.0/big); y[a]=(ll)(z<0?z-0.5:z+0.5); }
  ll tot=0;
  for(int a=0;a<m;a++){ tot+=K0[v[a]][v[a]]*y[a]*y[a];
    for(int b=0;b<a;b++){ int jo=(v[a]==i&&v[b]==j)||(v[a]==j&&v[b]==i)?joined:(N[v[a]]>>v[b]&1); tot+=2*(K0[v[a]][v[b]]-(jo?J*s[v[a]]*s[v[b]]:0))*y[a]*y[b]; } }
  if(tot<0) return 1; bad++; return 0;
}
static void next(int t,int i,u32 left,int*rem){
  double p=R[t][i][i],sc=s[i]*(double)s[i]; u32 L=left&~(1u<<i); int ok=p>1e-7*sc; double v[M]; od[t]=i; u32 dead=0;
  for(u32 x=L;x;x&=x-1){ int a=__builtin_ctz(x); v[a]=R[t][i][a]-((N[i]>>a&1)?J4*s[i]*s[a]:0); }
  for(u32 x=L;x;x&=x-1){ int a=__builtin_ctz(x); double g=ok? v[a]/p:0; G[t][a]=g; for(u32 y=x;y;y&=y-1){ int b=__builtin_ctz(y); R[t+1][a][b]=R[t+1][b][a]=R[t][a][b]-g*v[b]; } 
    if(R[t+1][a][a]<-1e-7*s[a]*s[a]) dead|=1u<<a; }
  for(u32 x=dead;x;x&=x-1){ int a=__builtin_ctz(x); if(neg(t+1,a,a,0)) return; }
  row(t+1,L,rem);
}
static void pick(int t,int i,u32 open,int r,int lo,int hi,u32 left,int*rem){
  /* open: undecided partners of i */
  if(nodes>limit) return;
  if(r<lo||r>hi) return;
  if(!open){ next(t,i,left,rem); return; }
  int j=__builtin_ctz(open); u32 o2=open&(open-1); int g=sg(i,j); int lo2=lo,hi2=hi; if(g>0) hi2-=s[j]; else lo2+=s[j];
  pick(t,i,o2,r,lo2,hi2,left,rem);
  /* an equal block j'<j that looks the same and is not joined to i comes first */
  for(u32 x=left&((1u<<j)-1)&~(1u<<i);x;x&=x-1){ int k=__builtin_ctz(x); if(s[k]==s[j]&&side[k]==side[j]&&((N[k]^N[j])&~left)==0&&!(N[i]>>k&1)) return; }
  if(N[i]&left&~C0[t][j]&~(1u<<j)) return;             /* partners of i must be able to stay unjoined */
  N[i]|=1u<<j; N[j]|=1u<<i; rem[j]-=g*s[i];
  pick(t,i,o2,r-g*s[j],lo2,hi2,left,rem);
  N[i]^=1u<<j; N[j]^=1u<<i; rem[j]+=g*s[i];
}
static void row(int t,u32 left,int*rem){
  nodes++; if(nodes>limit) return;
  if(!left){ if(cnt<cap) for(int k=0;k<n;k++) out[cnt*n+k]=N[k]; cnt++; return; }
  for(u32 x=left;x;x&=x-1){ int a=__builtin_ctz(x); C0[t][a]=C1[t][a]=0; }
  for(u32 x=left;x;x&=x-1){ int a=__builtin_ctz(x); for(u32 y=x&(x-1);y;y&=y-1){ int b=__builtin_ctz(y);
      double w=(double)s[a]*s[b],q=R[t][a][b],d=R[t][a][a]*R[t][b][b]+1e-7*w*w*100; int c0=q*q<=d||!neg(t,a,b,0); q-=J4*w; int c1=!(N[a]&N[b])&&(q*q<=d||!neg(t,a,b,1));
      if(!c0&&!c1) return; if(c0){C0[t][a]|=1u<<b;C0[t][b]|=1u<<a;} if(c1){C1[t][a]|=1u<<b;C1[t][b]|=1u<<a;} } }
  int lo[M],hi[M],ch=1;
  while(ch){ ch=0;
    for(u32 x=left;x;x&=x-1){ int a=__builtin_ctz(x),l=0,h=0;
      for(u32 y=C1[t][a];y;y&=y-1){ int b=__builtin_ctz(y),must=!(C0[t][a]>>b&1),g=sg(a,b)*s[b]; if(must){l+=g;h+=g;} else if(g>0) h+=g; else l+=g; }
      if(rem[a]<l||rem[a]>h) return; lo[a]=l;hi[a]=h;
      for(u32 y=C1[t][a]&C0[t][a];y;y&=y-1){ int b=__builtin_ctz(y),g=sg(a,b)*s[b];
        /* join b: range shrinks on one side */
        int l1=l,h1=h,l0=l,h0=h; if(g>0){l1+=g;h0-=g;} else {h1+=g;l0-=g;}
        int can1=rem[a]>=l1&&rem[a]<=h1,can0=rem[a]>=l0&&rem[a]<=h0;
        if(!can1&&!can0) return;
        if(!can1){C1[t][a]&=~(1u<<b);C1[t][b]&=~(1u<<a);ch=1;break;} if(!can0){C0[t][a]&=~(1u<<b);C0[t][b]&=~(1u<<a);ch=1;break;} }
      /* forced partners of a are not joined to each other */
      u32 f=C1[t][a]&~C0[t][a]; for(u32 y=f;y;y&=y-1){ int b=__builtin_ctz(y); if(f&~C0[t][b]&~(1u<<b)) return; if(C1[t][b]&f){ for(u32 z=C1[t][b]&f;z;z&=z-1) C1[t][__builtin_ctz(z)]&=~(1u<<b); C1[t][b]&=~f; ch=1; } }
    } }
  int i=-1,best=99; for(u32 x=left;x;x&=x-1){ int a=__builtin_ctz(x),c=__builtin_popcount(C0[t][a]&C1[t][a]); if(c<best){best=c;i=a;} }
  /* forced joins of i */
  u32 f=C1[t][i]&~C0[t][i]; int r=rem[i],r2[M]; for(int k=0;k<n;k++) r2[k]=rem[k];
  u32 save=N[i]; for(u32 y=f;y;y&=y-1){ int b=__builtin_ctz(y); N[i]|=1u<<b; N[b]|=1u<<i; r-=sg(i,b)*s[b]; r2[b]-=sg(i,b)*s[i]; }
  int l=0,h=0; u32 o=C0[t][i]&C1[t][i]; for(u32 y=o;y;y&=y-1){ int b=__builtin_ctz(y); if(sg(i,b)>0) h+=s[b]; else l-=s[b]; }
  pick(t,i,o,r,l,h,left,r2);
  N[i]=save; for(u32 y=f;y;y&=y-1) N[__builtin_ctz(y)]&=~(1u<<i);
}
EXPORT ll search(int n_,int*s_,int*side_,int*need,int f,u32*out_,ll cap_,ll limit_,ll*nodes_){
  n=n_; out=out_; cap=cap_; cnt=0; nodes=0; limit=limit_; J4=4.0*f; J=4*f; bad=0; int rem[M];
  for(int i=0;i<n;i++){ s[i]=s_[i]; side[i]=side_[i]; N[i]=0; rem[i]=need[i]; }
  for(int i=0;i<n;i++) for(int j=0;j<n;j++) R[0][i][j]= i==j? (double)s[i]*s[i]*(5*f+1)+s[i]*(2*f-2) : (double)s[i]*s[j]*(side[i]==side[j]?f+1:f-1);
  for(int i=0;i<n;i++) for(int j=0;j<n;j++) K0[i][j]= i==j? (ll)s[i]*s[i]*(5*f+1)+s[i]*(2*f-2) : (ll)s[i]*s[j]*(side[i]==side[j]?f+1:f-1);
  row(0,(1u<<n)-1,rem); *nodes_=nodes; return nodes>limit?-1:cnt;
}
