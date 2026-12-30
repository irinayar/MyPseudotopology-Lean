#ifdef _WIN32
#define EX __declspec(dllexport)
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
#else
#define EX
#endif
typedef long long ll; typedef unsigned char u8;
/* used by realtables.py.  Compile: clang -O3 -fPIC -shared realtables.c -o realtables.so -lm.  On Windows this command was used: clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib realtables.c -o realtables.dll
   Counts, and lists if o is not 0, the 6 x 16 matrices with entries 0,1, row sums 9, given intersections, no zero column; columns as a multiset: counts of the 64 types */
static ll nout,mx; static u8*O; static int A[6][6];
static int M[7][64],N[7][64],L[7],K[7][64];
static void rec(int r);
static void cell(int r,int c,int left,int*need,int*cap,int capt){
  int y; if(left<0||left>capt) return; for(y=0;y<r;y++) if(need[y]<0||need[y]>cap[y]) return;
  if(c==L[r]){ int q=0; for(int e=0;e<L[r];e++){ int k=K[r][e]; if(k){M[r+1][q]=M[r][e]|(1<<r);N[r+1][q++]=k;} if(N[r][e]-k){M[r+1][q]=M[r][e];N[r+1][q++]=N[r][e]-k;} } L[r+1]=q; rec(r+1); return; }
  int m=M[r][c],n=N[r][c],nd[6],cp[6]; for(y=0;y<r;y++) cp[y]=cap[y]-((m>>y&1)?n:0);
  for(int k=(r==5&&m==0)?n:0;k<=n;k++){ for(y=0;y<r;y++) nd[y]=need[y]-((m>>y&1)?k:0); K[r][c]=k; cell(r,c+1,left-k,nd,cp,capt-n); }
}
static void rec(int r){
  if(r==6){ if(nout<mx){ u8*o=O+64*nout; for(int i=0;i<64;i++) o[i]=0; for(int e=0;e<L[6];e++) o[M[6][e]]=(u8)N[6][e]; } nout++; return; }
  int nd[6],cp[6],t=0; for(int y=0;y<r;y++){nd[y]=A[y][r];cp[y]=0;} for(int e=0;e<L[r];e++){t+=N[r][e]; for(int y=0;y<r;y++) if(M[r][e]>>y&1) cp[y]+=N[r][e];}
  cell(r,0,9,nd,cp,t);
}
EX ll run(const int*a,u8*o,ll m){ for(int i=0;i<6;i++)for(int j=0;j<6;j++)A[i][j]=a[6*i+j]; O=o;mx=m;nout=0; L[0]=1;M[0][0]=0;N[0][0]=16; rec(0); return nout; }
