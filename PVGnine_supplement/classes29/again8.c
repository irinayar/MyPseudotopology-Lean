/* second enumeration of the sets of eight classes, from bit masks, with an exact test (fraction-free elimination, 128-bit integers)
   clang -O3 -march=native -fno-builtin -mno-stack-arg-probe -shared -nostdlib again8.c -o again8.dll */
#define EX __declspec(dllexport)
typedef unsigned short u16; typedef unsigned long long u64; typedef __int128 I;
static inline int dot(u16 a,u16 b){return 12-2*__builtin_popcount(a^b);}
static inline int f3(u16 a,int t){return 3-2*__builtin_popcount((a>>(3*t))&7);}
static inline int mono(u16 a){int m=0;for(int t=0;t<4;t++){int f=f3(a,t);m+=(f==3||f==-3);}return m;}
static inline int w(int g){return (g*g-4)/32;}
/* 144 I-(6 G+F F^T) positive semidefinite?  classes c[2k],c[2k+1] belong to the split k */
/* (a*b-c*e)/d, exact division (minors of the matrix; at most 160^8<2^59 by Hadamard) */
static inline long long bar(long long a,long long b,long long c,long long e,long long d){ I x=(I)a*b-(I)c*e; long long lo=(long long)(u64)x,hi=(long long)(x>>64),q,r; __asm__("idivq %4":"=a"(q),"=d"(r):"a"(lo),"d"(hi),"r"(d):"cc"); return q; }
EX int psd(const u16*c){ long long a[8][8]; for(int i=0;i<8;i++)for(int j=0;j<8;j++){ int g=((i/2==j/2)?6:2)+dot(c[i],c[j]),f=0; for(int t=0;t<4;t++) f+=f3(c[i],t)*f3(c[j],t); a[i][j]=(i==j?144:0)-6*g-f; }
  long long d=1; for(int k=0;k<8;k++){ long long p=a[k][k]; if(p<0) return 0; if(p==0){ for(int j=k;j<8;j++) if(a[k][j]!=0) return 0; continue; } for(int i=k+1;i<8;i++) for(int j=k+1;j<8;j++) a[i][j]=bar(a[i][j],p,a[i][k],a[k][j],d); d=p; }
  return 1; }
/* are the four differences y-y' linearly independent?  Gram determinant (entries at most 40) */
static inline int dep(const u16*c){ long long g[4][4],d=1; for(int i=0;i<4;i++)for(int j=0;j<4;j++) g[i][j]=dot(c[2*i],c[2*j])-dot(c[2*i],c[2*j+1])-dot(c[2*i+1],c[2*j])+dot(c[2*i+1],c[2*j+1]);
  for(int k=0;k<4;k++){ long long p=g[k][k]; if(p<=0) return 1; for(int i=k+1;i<4;i++)for(int j=k+1;j<4;j++) g[i][j]=(g[i][j]*p-g[i][k]*g[k][j])/d; d=p; } return 0; }
/* pairs (A[p],B[p]) numbered by rank; q fixed; second pair ranks s,s+st,..  ; all sets q<q2<q3<q4 among the ranks >=from (q itself excluded) */
EX long long run(int np,const u16*A,const u16*B,const int*rank_ok,const int*first,const int*next,int q,int s,int st,int*L,int*out,long long cap,long long*all){
  long long ns=0; int nL=0; int mq=mono(A[q])+mono(B[q]);
  #define E(p,r) (w(2+dot(A[p],A[r]))+w(2+dot(A[p],B[r]))+w(2+dot(B[p],A[r]))+w(2+dot(B[p],B[r])))
  for(int p=0;p<np;p++) if(rank_ok[p]&&p!=q){ int e=E(q,p); if(e==0||(e==1&&mq==0&&mono(A[p])+mono(B[p])==0)) L[nL++]=p; }
  for(int i=s;i<nL;i+=st){ int a=L[i],e1=E(q,a),ma=mono(A[a])+mono(B[a]); for(int j=i+1;j<nL;j++){ int b=L[j]; u16 x[6]={A[q],B[q],A[a],B[a],A[b],B[b]}; 
      /* number of minus signs in a column among six: has to be 2,3,4 */
      u16 c0=0,c1=0,c2=0; for(int t=0;t<6;t++){u16 v=x[t],k0=c0&v; c0^=v; u16 k1=c1&k0; c1^=k0; c2^=k1;} u16 n01=~(c2|c1); if(n01&0xfff) continue; if(c2&c0&0xfff) continue; if(c2&c1&0xfff) continue; /* 0,1 ; 5 ; 6 */
      int e2=E(q,b),e3=E(a,b); if(e1+e2>1||e1+e3>1||e2+e3>1) continue; int mb=mono(A[b])+mono(B[b]); if((e1+e2&&mq)||(e1+e3&&ma)||(e2+e3&&mb)) continue;
      /* the last pair: A^B = columns with three, both minus where the count is two */ u16 both=c1&~c0&0xfff, one=c1&c0&0xfff; int key=both|(one<<12); 
      /* list of pairs with (A&B)=both and (A^B)=one */ int h=(int)((((u64)key)*11400714819323198485ULL)>>46); for(int d=first[h];d>=0;d=next[d]){ if(d<=b||!rank_ok[d]||d==q) continue; if((A[d]&B[d])!=both||(A[d]^B[d])!=one) continue;
        int f1=E(q,d),f2=E(a,d),f3_=E(b,d),md=mono(A[d])+mono(B[d]); int s0=e1+e2+f1,s1=e1+e3+f2,s2=e2+e3+f3_,s3=f1+f2+f3_; if(s0>1||s1>1||s2>1||s3>1) continue; if((s0&&mq)||(s1&&ma)||(s2&&mb)||(s3&&md)) continue; all[0]++;
        u16 z[8]={A[q],B[q],A[a],B[a],A[b],B[b],A[d],B[d]}; all[1]+=dep(z); if(!psd(z)) continue; if(ns<cap){for(int t=0;t<4;t++) out[4*ns+t]=(t==0?q:t==1?a:t==2?b:d);} ns++; } } }
  return ns; }
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
