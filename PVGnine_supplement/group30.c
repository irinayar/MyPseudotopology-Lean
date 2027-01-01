/* Search for sets of orbits of classes with 30 classes together such that the vector b is a positive linear combination of the vectors A_o of the orbits.
   Used by group30.py.  Compile: clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib group30.c -o group30.dll      (the clang of a Lean toolchain works)
   The linear algebra is modulo the prime p = 2^31-1.  If b is a combination of linearly independent A_o over the rational numbers and no coefficient is 0,
   then modulo p the vectors b, A_1, ..., A_N are linearly dependent, and the search finds the set.  The orbits are sorted by their sizes and are chosen in this order;
   the last two orbits are found with a hash table.  Sets are dropped early only with the help of these facts (v_x is the mass of a class in the unit 1/170):
   (1) sum_y v_y W(x,y) = 80 for every class x, W(x,y) = ((x.y)^2-4)/32;   (2) the sum of all v is 170;   (3) two sites are separated by classes with the sum 90.
   Floating-point numbers are used in these tests with error bounds D and EPS, which are much larger than the rounding errors. */
#ifdef _WIN32
__declspec(dllexport)
#endif
long long search(int,int,const int*,const int*,const int*,const int*,const unsigned char*,const unsigned char*,int,unsigned*,int*,long long,long long*);
typedef unsigned long long u64; typedef unsigned int u32;
#define P 2147483647u
#define EPS 1e-3f
int _fltused=0;
int __stdcall DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
#define HS 16384
#define MAXE 64
#define MAXN 8192
static inline u32 red(u64 x){ x=(x&P)+(x>>31); x=(x&P)+(x>>31); return x>=P?(u32)(x-P):(u32)x; }
static u32 inv(u32 a){ u64 r=1,b=a; u32 e=P-2; while(e){ if(e&1) r=red(r*b); b=red(b*b); e>>=1;} return (u32)r; }
static int n,E,EP,small; static const int *sz,*sep; static int *out; static long long mx,found,nodes,pairs,cands,zeros,bad; static const int*AA,*BB; static const unsigned char*WW,*allow;
static u32 cu[MAXE],cw[MAXE]; static int ch[40]; static int head[HS]; static int nxt[MAXN]; static u32 key[MAXN],uu[MAXN],ww[MAXN],pre[MAXN];
static double rest[MAXN]; static float cap[MAXN],fs[MAXN][MAXE],fn[MAXN][MAXE]; static int list[34][MAXN];
/* fs[o][e], fn[o][e]: numbers of classes of the orbit o that separate / do not separate the two sites of the pair e */
/* The vector of the orbit j is 0 modulo p and modulo the span of b and the vectors of ch[0..k-1].  Such orbits are left out.  So we must know that b and these k+1 vectors are
   dependent over the rational numbers too.  We test this modulo three other primes.  By the inequality of Hadamard all minors are smaller than the product of the four primes (see group30.py),
   so they are 0 if they are 0 modulo the four primes.  bad: number of cases in which the vectors are dependent only modulo p. */
static void zero(int k,int j){ static const u64 pr[3]={2147483629ull,2147483587ull,2147483579ull}; zeros++;
  for(int z=0;z<3;z++){ u64 q=pr[z],M[34][MAXE]; int rk=0;
    for(int i=0;i<k+2;i++){ const int*s=i==0?BB:AA+(long long)(i<=k?ch[i-1]:j)*E; for(int e=0;e<E;e++) M[i][e]=(u64)(s[e]+(long long)q)%q; }
    for(int c=0;c<E&&rk<k+2;c++){ int i=rk; while(i<k+2&&!M[i][c]) i++; if(i==k+2) continue; if(i!=rk) for(int e=c;e<E;e++){ u64 t=M[i][e]; M[i][e]=M[rk][e]; M[rk][e]=t; }
      u64 v=1,a=M[rk][c]; for(u64 x=q-2;x;x>>=1){ if(x&1) v=v*a%q; a=a*a%q; }
      for(int h=rk+1;h<k+2;h++) if(M[h][c]){ u64 w=q-M[h][c]*v%q; for(int e=c;e<E;e++) M[h][e]=(M[h][e]+w*M[rk][e])%q; } rk++; }
    if(rk==k+2){ bad++; return; } } }
static int up(double x){ x-=1e-6; if(x<=0) return 0; int k=(int)x; return x>k?k+1:k; }
/* Interval propagation for the v of the chosen orbits ch[0..k-1]; the other m classes have v<=r.  Returns 0 if there is a contradiction.
   Every new bound is made weaker by D, which is much larger than the rounding error of one step.  So all bounds lb<=v<=ub are true for every law. */
#define D 1e-7
static double ub[40],lb[40];
static int possible(int k,int m,double r){ for(int a=0;a<k;a++){ ub[a]=80.0/WW[(long long)ch[a]*n+ch[a]]+D; lb[a]=0; }
  for(int it=0;it<4;it++){
    double T=r*m; for(int a=0;a<k;a++) T+=sz[ch[a]]*ub[a]; if(T<170-D) return 0;
    for(int a=0;a<k;a++){ double q=(170-(T-sz[ch[a]]*ub[a]))/sz[ch[a]]-D; if(q>lb[a]) lb[a]=q; if(lb[a]>ub[a]) return 0; }
    for(int a=0;a<k;a++){ const unsigned char*w=WW+(long long)ch[a]*n; double s=0; for(int b=0;b<k;b++) s+=w[ch[b]]*lb[b]; if(s>80+D) return 0;
      for(int b=0;b<k;b++) if(w[ch[b]]){ double q=(80-(s-w[ch[b]]*lb[b]))/w[ch[b]]+D; if(q<ub[b]) ub[b]=q; if(lb[b]>ub[b]) return 0; } }
    for(int e=0;e<EP;e++){ double S=0,N=0,s=0,t=0; for(int a=0;a<k;a++){ double x=fs[ch[a]][e],y=fn[ch[a]][e]; S+=x*ub[a]; N+=y*ub[a]; s+=x*lb[a]; t+=y*lb[a]; }
      if(s>90+D||t>80+D) return 0; int q1=up((90-S)/r),q2=up((80-N)/r); if(q1+q2>m) return 0;
      /* q1, q2: smallest numbers of other classes that separate / do not separate the pair e */
      double S1=S+r*(m-q2),N1=N+r*(m-q1); for(int a=0;a<k;a++){ double x=fs[ch[a]][e],y=fn[ch[a]][e]; if(x>0){ double q=(90-(S1-x*ub[a]))/x-D; if(q>lb[a]) lb[a]=q; } if(y>0){ double q=(80-(N1-y*ub[a]))/y-D; if(q>lb[a]) lb[a]=q; } if(lb[a]>ub[a]) return 0; } } }
  return 1; }
static void pairstep(u32*R,int lev,const int*L,int nl,int rem){
  int a=0; while(a<nl){ int s1=sz[L[a]]; if(2*s1>rem) break; int a1=a; while(a1<nl&&sz[L[a1]]==s1) a1++; int s2=rem-s1,b0=a; while(b0<nl&&sz[L[b0]]<s2) b0++; int b1=b0; while(b1<nl&&sz[L[b1]]==s2) b1++;
    if(b0<b1){ int samesize=s1==s2;
      for(int pass=0;pass<2;pass++){ int lo=pass?b0:a,hi=pass?b1:a1; if(pass&&samesize) break; u64 q=1;
        for(int i=lo;i<hi;i++){ const u32*r=R+(long long)L[i]*E; u64 u=0,w=0; for(int e=0;e<E;e++){ u64 x=(u64)cu[e]*r[e],y=(u64)cw[e]*r[e]; u+=(x&P)+(x>>31); w+=(y&P)+(y>>31);} uu[i]=red(u); ww[i]=red(w); pre[i]=(u32)q; if(ww[i]) q=red(q*ww[i]); }
        u32 v=inv((u32)q); for(int i=hi-1;i>=lo;i--){ if(ww[i]){ u32 iv=red((u64)v*pre[i]); v=red((u64)v*ww[i]); key[i]=red((u64)iv*uu[i]); } else key[i]=uu[i]?P:P+1u; } }
      for(int h=0;h<HS;h++) head[h]=-1;
      if(!samesize) for(int i=a;i<a1;i++){ u32 h=(key[i]*2654435761u)>>18; nxt[i]=head[h]; head[h]=i; }
      for(int j=b0;j<b1;j++){ u32 h=(key[j]*2654435761u)>>18; const u32*rj=R+(long long)L[j]*E;
        for(int i=head[h];i>=0;i=nxt[i]) if(key[i]==key[j]){ const u32*ri=R+(long long)L[i]*E; int e=0,f0=0; while(e<E&&!ri[e]) e++; while(f0<E&&!rj[f0]) f0++; if(e==E||f0==E) continue;
          int good=1; for(int f=0;f<E&&good;f++) if(red((u64)rj[e]*ri[f])!=red((u64)ri[e]*rj[f])) good=0;
          if(!good) continue; pairs++; ch[lev]=L[i]; ch[lev+1]=L[j]; if(!possible(lev+2,0,1.0)) continue;
          if(found<mx){ int*o=out+found*32; for(int k=0;k<32;k++) o[k]=k<lev+2?ch[k]:-1; } found++; }
        if(samesize){ nxt[j]=head[h]; head[h]=j; } } }
    a=a1; } }
/* L: the orbits that can still be added, R: their vectors modulo the span of b and the chosen vectors, r0: an upper bound for the v of all classes that are added later */
static void rec(u32*R,int lev,const int*L,int nl,int rem,double r0){
  nodes++; cands+=nl; pairstep(R,lev,L,nl,rem);
  u32*Q=R+(long long)n*E; int*M=list[lev+1];
  for(int c=0;c<nl;c++){ int i=L[c]; if(3*sz[i]>rem) break; const u32*r=R+(long long)i*E; int p=0; while(p<E&&!r[p]) p++; if(p==E) continue;
    if(lev==0&&i<small&&!allow[(long long)i*small+i]) continue; if(lev==1&&i<small&&ch[0]<small&&!allow[(long long)ch[0]*small+i]) continue;
    int m=rem-sz[i],k=lev+1,ml=0,ok=1; double rr=rest[i]+D; if(r0<rr) rr=r0; ch[lev]=i; const int*from=L+c+1; int nf=nl-c-1;
    for(int round=0;round<6;round++){
      if(!possible(k,m,rr)){ ok=0; break; }
      float S[MAXE],N[MAXE]; double T=0; for(int e=0;e<EP;e++) S[e]=N[e]=0; for(int a=0;a<k;a++){ int o=ch[a]; T+=sz[o]*ub[a]; float u=(float)ub[a]; for(int e=0;e<EP;e++){ S[e]+=u*fs[o][e]; N[e]+=u*fn[o][e]; } }
      float room[40]; for(int a=0;a<k;a++){ const unsigned char*w=WW+(long long)ch[a]*n; double s=0; for(int b=0;b<k;b++) s+=w[ch[b]]*lb[b]; room[a]=(float)(80-s); }
      float ir=(float)(1/rr); double top=0; int q=0;
      for(int d=0;d<nf;d++){ int j=from[d]; if(sz[j]>m-sz[i]) break; float cj=cap[j];
        const unsigned char*wj=WW+(long long)j*n; float s=80; for(int a=0;a<k;a++) s-=(float)(wj[ch[a]]*lb[a]); if(s<wj[j]*cj) cj=s/wj[j];
        for(int a=0;a<k;a++){ float w=WW[(long long)ch[a]*n+j]; /* row of a class in ch[a] */ if(w*cj>room[a]) cj=room[a]/w; }
        cj+=EPS; if(cj<=0) continue; if(cj<EPS) cj=EPS; /* now cj is larger than every possible v of j; an orbit is left out only if its v would be negative */ float left=(float)(m-sz[j]); if(T+sz[j]*cj+rr*left<170-EPS) continue;
        int bad=0; const float*fj=fs[j],*gj=fn[j];
        for(int e=0;e<EP;e++){ float x=(90-EPS-S[e]-cj*fj[e])*ir,y=(80-EPS-N[e]-cj*gj[e])*ir; x=x>0?x+(1-EPS):0; y=y>0?y+(1-EPS):0; bad|=(float)(int)x+(float)(int)y>left; }
        if(bad) continue; M[q++]=j; if(cj>top) top=cj; }
      int less=q<nf; ml=q; from=M; nf=q; if(q<2){ ok=0; break; }
      if(top<rr-0.02){ rr=top; continue; } if(!less||round>=1) break; }
    if(!ok) continue;
    u32 iv=inv(r[p]); u32 mu[MAXE]; for(int e=0;e<E;e++) mu[e]=red((u64)iv*(r[e]?P-r[e]:0));
    int z=0; for(int d=0;d<ml;d++){ int j=M[d]; const u32*a=R+(long long)j*E; u32*t=Q+(long long)j*E; u64 q=a[p]; u32 any=0; for(int e=0;e<E;e++){ u64 x=q*mu[e]+a[e]; x=(x&P)+(x>>31); x=(x&P)+(x>>31); t[e]=(u32)(x>=P?x-P:x); any|=t[e]; } if(any) M[z++]=j; else zero(k,j); } ml=z; if(ml<2) continue;
    rec(Q,lev+1,M,ml,m,rr); } }
/* the last coordinate of A is the number of classes of the orbit (no pair of sites belongs to it); allow[i*small+j]: may the two smallest chosen orbits be i,j (i=j: may the smallest be i) */
long long search(int n_,int E_,const int*sz_,const int*A,const int*sep_,const int*b,const unsigned char*WW_,const unsigned char*allow_,int small_,unsigned*work,int*out_,long long mx_,long long*info){
  n=n_;E=E_;EP=E-1;sz=sz_;sep=sep_;out=out_;mx=mx_;WW=WW_;allow=allow_;small=small_;found=nodes=pairs=cands=zeros=bad=0; AA=A; BB=b; if(n>MAXN||E>MAXE) return -1;
  for(int i=1;i<n;i++) if(sz[i]<sz[i-1]) return -2;
  for(int i=n-1;i>=0;i--){ double c80=80.0/WW[(long long)i*n+i]; cap[i]=(float)c80; rest[i]=c80; if(i<n-1&&rest[i+1]>rest[i]) rest[i]=rest[i+1]; for(int e=0;e<EP;e++){ fs[i][e]=(float)sep[(long long)i*E+e]; fn[i][e]=(float)(sz[i]-sep[(long long)i*E+e]); } }
  u64 g=88172645463325252ull; for(int e=0;e<E;e++){ g^=g<<13;g^=g>>7;g^=g<<17; cu[e]=(u32)(g%P); g^=g<<13;g^=g>>7;g^=g<<17; cw[e]=(u32)(g%P); }
  int p=0; while(p<E&&!b[p]) p++; if(p==E) return -3; u32 B[MAXE]; for(int e=0;e<E;e++) B[e]=b[e]<0?P-(u32)(-b[e]):(u32)b[e];
  u32 iv=inv(B[p]),m[MAXE]; for(int e=0;e<E;e++) m[e]=red((u64)iv*(B[e]?P-B[e]:0));
  for(int j=0;j<n;j++){ u32 a[MAXE]; for(int e=0;e<E;e++){ int x=A[(long long)j*E+e]; a[e]=x<0?P-(u32)(-x):(u32)x; } u32 any=0; for(int e=0;e<E;e++) any|=work[(long long)j*E+e]=red((u64)a[p]*m[e]+a[e]); list[0][j]=j; if(!any) zero(0,j); }
  rec(work,0,list[0],n,30,8.0+D); info[0]=nodes; info[1]=pairs; info[2]=cands; info[3]=zeros; info[4]=bad; return found; }
