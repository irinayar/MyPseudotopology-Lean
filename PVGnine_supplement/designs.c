/* Windows: clang -O3 -fno-builtin -mno-stack-arg-probe -shared -nostdlib -o designs.dll designs.c ;  others: cc -O3 -shared -fPIC -o designs.so designs.c */
/* Counts sets of nine column pairs that contain two given pairs.  Items: pairs of balanced classes on ten rows with product +-6.
   ps[q][45]: contribution to the 45 row products (-2,0,2).  adj: compatibility bit sets (all four products +-2).
   A solution has all 45 sums equal to -2. */
typedef unsigned long long u64; typedef signed char i8;
#ifdef _WIN32
#define API __declspec(dllexport)
int _fltused=0;
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
void*memset(void*d,int c,u64 n){volatile char*p=d; while(n--)*p++=(char)c; return d;}
void*memcpy(void*d,const void*s,u64 n){volatile char*p=d; const char*q=s; while(n--)*p++=*q++; return d;}
#else
#define API
#endif
#define W 25
static int N; static const i8*ps; static const u64*adj; static int*out; static int cap; static u64 found,nodes; static int ch[9];
static void rec(int d,const u64*cand,const i8*su){
  int k=9-d,cnt=0; u64 c[W]; short l[1600];
  nodes++;
  /* keep the candidates after which every sum can still reach -2 */
  for(int w=0;w<W;w++){ u64 m=cand[w]; c[w]=0; while(m){ int b=__builtin_ctzll(m); m&=m-1; int q=64*w+b; const i8*p=ps+48*q; int bad=0; for(int r=0;r<45;r++){ int v=su[r]+p[r]+2; bad|=(v>2*(k-1))|(-v>2*(k-1)); } if(!bad){ c[w]|=1ULL<<b; l[cnt++]=q; } } }
  if(cnt<k) return;
  if(k==1){ for(int i=0;i<cnt;i++){ ch[d]=l[i]; if(found<(u64)cap) for(int j=0;j<9;j++) out[9*found+j]=ch[j]; found++; } return; }
  /* branch on a row pair: some remaining item must have the value -2 there if the sum is above -2, or 2 if it is below; otherwise take all in order */
  int best=1<<30,br=-1,bs=0;
  for(int r=0;r<45;r++){ int v=su[r]+2; if(v==0) continue; int s=v>0?-2:2,t=0; for(int i=0;i<cnt;i++) t+=ps[48*l[i]+r]==s; if(t<best){best=t;br=r;bs=s;} }
  for(int i=0;i<cnt;i++){ int q=l[i]; if(br>=0&&ps[48*q+br]!=bs) continue;
    c[q>>6]&=~(1ULL<<(q&63)); u64 n[W]; for(int w=0;w<W;w++) n[w]=c[w]&adj[W*q+w]; i8 s2[48]; for(int r=0;r<45;r++) s2[r]=su[r]+ps[48*q+r]; ch[d]=q; rec(d+1,n,s2); }
}
API u64 count(int n,const i8*p,const u64*a,int f,int g,const u64*cand,int*o,int cp,u64*nn){ N=n;ps=p;adj=a;out=o;cap=cp;found=0;nodes=0; ch[0]=f; ch[1]=g; i8 s[48]; for(int r=0;r<45;r++) s[r]=p[48*f+r]+p[48*g+r]; rec(2,cand,s); *nn=nodes; return found; }
