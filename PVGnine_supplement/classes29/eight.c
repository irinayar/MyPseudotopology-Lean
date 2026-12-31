/* clang -O3 -march=native -fno-builtin -mno-stack-arg-probe -shared -nostdlib eight.c -o eight.dll : inner loops of eight.py */
typedef unsigned long long u64; typedef unsigned char u8;
#define EX __declspec(dllexport)
/* np pairs; pa,pb classes; pm mono triples; col packed column sums (nibbles 0..2); T[y*np+p]=edges of the class y to the pair p;
   ord: pairs sorted by col; L: allowed pairs (increasing), q the first pair; second pair = L[i2], i2=s,s+st,...; out: triples (q2,q3,q4) */
EX long long eight(int np,const int*pa,const int*pb,const u8*pm,const u64*col,const u8*T,const int*ord,int q,const int*L,int nL,int s,int st,int*out,long long cap,long long*stat,u8*e1,u8*e2){
  const u64 H=0x888888888888ULL,A=0x333333333333ULL,Bb=0x666666666666ULL,F=0x444444444444ULL; long long ns=0;
  for(int p=0;p<np;p++) e1[p]=200; for(int i=0;i<nL;i++) e1[L[i]]=T[(long long)pa[q]*np+L[i]]+T[(long long)pb[q]*np+L[i]];
  for(int i2=s;i2<nL;i2+=st){ int q2=L[i2]; const u8*x=T+(long long)pa[q2]*np,*y=T+(long long)pb[q2]*np; int u=e1[q2]; u64 c2=col[q]+col[q2];
    for(int p=0;p<np;p++) e2[p]=x[p]+y[p];
    for(int i3=i2+1;i3<nL;i3++){ int q3=L[i3]; if(e1[q3]+e2[q3]+u>2) continue; u64 c=c2+col[q3]; if(((c+A)&H)|(((c+Bb)&H)^H)) continue; stat[0]++;
      if((e2[q3]||u)&&pm[q2]) continue; if(e2[q3]>1) continue; if((e1[q3]||e2[q3])&&pm[q3]) continue; if((u||e1[q3])&&pm[q]) continue;
      if(u+e1[q3]>1||u+e2[q3]>1||e1[q3]+e2[q3]>1) continue; stat[1]++;
      u64 need=F-c; int lo=0,hi=np; while(lo<hi){int m=(lo+hi)/2; if(col[ord[m]]<need) lo=m+1; else hi=m;}
      for(;lo<np&&col[ord[lo]]==need;lo++){ int q4=ord[lo]; if(q4<=q3||e1[q4]>1) continue; int a=e1[q4],b=e2[q4],d=T[(long long)pa[q3]*np+q4]+T[(long long)pb[q3]*np+q4]; stat[2]++;
        int E0=u+e1[q3]+a,E1=u+e2[q3]+b,E2=e1[q3]+e2[q3]+d,E3=a+b+d; if(E0>1||E1>1||E2>1||E3>1) continue; if((E0&&pm[q])||(E1&&pm[q2])||(E2&&pm[q3])||(E3&&pm[q4])) continue;
        if(ns<cap){out[3*ns]=q2;out[3*ns+1]=q3;out[3*ns+2]=q4;} ns++; } } }
  return ns; }
int DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
