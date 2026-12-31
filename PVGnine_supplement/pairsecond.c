// clang -O3 -march=native -fno-builtin -fno-math-errno -mno-stack-arg-probe -shared -nostdlib pairsecond.c -o pairsecond.dll      (the clang of a Lean toolchain works)
// Second program for pairsearch.py, written separately.  Input: nx patterns with doubled weights 10 or 15 and a pair l,m.
// It lists every set of patterns z (from a given list) with z_l=z_m and doubled weights 10 or 15 that completes the given patterns to the
// twelve patterns of l,m.  Branching: at one site (or for the number of heavy or light patterns) all candidates that could give the missing
// weight are tried, the last one first.  The floating-point test removes a candidate only if the condition fails by more than 1e-6.
typedef int I; typedef long long LL; typedef double D;
#define MAXC 40000
#define EX __declspec(dllexport)
I DllMainCRTStartup(void*a,unsigned b,void*c){return 1;}
static I pc(unsigned x){return __builtin_popcount(x);}
#define ALLB 0x3ffffu
static unsigned cz[MAXC]; static I cw[MAXC],dif[MAXC]; static I pool[14][MAXC]; static D lev[14][MAXC];
typedef struct {I l,m,maxs,ns,over; LL nodes; I*out; unsigned kz[32]; I kw[32],nk,n0;} S;
static I W(unsigned a,unsigned b){I q=18-2*pc((a^b)&ALLB); return (q*q-4)/32;}
static I U(unsigned a,unsigned b){I q=18-2*pc((a^b)&ALLB); return (q+2)/4;}          // q=4u-2>=-18
static D sg(unsigned z,I k){return (z>>k&1)?1.:-1.;}
// need[q]: missing weight of patterns with z_q!=z_l; nl,nh: patterns still to add; pl: missing weight with z_l=1
static void rec(S*s,I d,I n,const I*need,I nl,I nh,I pl,const D*Q,const I*sel){
  s->nodes++; I tot=nl+nh;
  if(!tot){ for(I q=0;q<18;q++) if(need[q]) return; if(pl) return; if(s->ns>=s->maxs){s->over=1;return;} I*o=s->out+s->ns*13; o[0]=s->nk-s->n0; for(I k=0;k<12;k++) o[1+k]=k<o[0]?(I)(s->kz[s->n0+k]|((unsigned)(s->kw[s->n0+k]==15)<<18)):-1; s->ns++; return; }
  if(n<tot||d>=13) return;
  I*c=pool[d]; I rest=10*nl+15*nh,best=-1,bn=1<<30,bt=0;
  for(I q=0;q<18;q++){ if(q==s->l||q==s->m) continue; if(need[q]<0||need[q]>rest) return;
    I a=0,b=0; for(I k=0;k<n;k++){ if(dif[c[k]]>>q&1) a++; else b++; }
    if(need[q]>0){ if(!a) return; if(a<bn){bn=a;best=q;bt=1;} } if(rest-need[q]>0){ if(!b) return; if(b<bn){bn=b;best=q;bt=0;} } }
  I gone[1]; (void)gone; I m=n;                 // candidates are removed from the end after they were tried
  for(I k=n-1;k>=0;k--){ I a=c[k]; if((dif[a]>>best&1)!=bt) continue;
    // move a to the end of the list: it is not used again in this step
    D la=lev[d][k]; for(I t=k;t<m-1;t++){c[t]=c[t+1];lev[d][t]=lev[d][t+1];} m--; c[m]=a; 
    I w=cw[a]; I nl2=nl-(w==10),nh2=nh-(w==15); if(nl2<0||nh2<0) continue; I pl2=pl-((cz[a]>>s->l&1)?w:0); if(pl2<0) continue; I nd[18],bad=0; for(I q=0;q<18;q++){ nd[q]=need[q]-((dif[a]>>q&1)?w:0); if(nd[q]<0) bad=1; } if(bad) continue;
    // budgets of the patterns chosen so far
    s->kz[s->nk]=cz[a]; s->kw[s->nk]=w; s->nk++; I room[32]; for(I x=0;x<s->nk;x++){ I r=160; for(I y=0;y<s->nk;y++) r-=s->kw[y]*W(s->kz[x],s->kz[y]); room[x]=r; if(r<0) bad=1; }
    if(!bad){
      D p[18]; for(I i=0;i<18;i++){p[i]=0; for(I j=0;j<18;j++) p[i]+=Q[18*i+j]*sg(cz[a],j);} D den=1./w-la; I sing=den<1e-8; D Q2[324]; for(I i=0;i<18;i++)for(I j=0;j<18;j++) Q2[18*i+j]=Q[18*i+j]+(sing?0:p[i]*p[j]/den);
      I n2=0; I*e=pool[d+1];
      for(I t=0;t<m;t++){ I b=c[t]; I wb=cw[b]; if((wb==10&&!nl2)||(wb==15&&!nh2)) continue; I h=pc((cz[a]^cz[b])&ALLB); if(h==0||h==18) continue; if((5+U(cz[a],cz[b]))*(w+wb)>180) continue;
        I pp=(cz[b]>>s->l&1); if(pp?pl2<wb:(10*nl2+15*nh2-pl2)<wb) continue; I ok=1; for(I q=0;q<18&&ok;q++) if((dif[b]>>q&1)&&nd[q]<wb) ok=0; if(!ok) continue;
        I sum=0; for(I x=0;x<s->nk&&ok;x++){ I ww=W(cz[b],s->kz[x]); sum+=ww*s->kw[x]; if(ww*wb>room[x]) ok=0; } if(!ok||sum+10*wb>160) continue;
        D v=0; for(I j=0;j<18;j++) v+=p[j]*sg(cz[b],j); D L=lev[d][t]; if(sing){ if(v>1e-6||v<-1e-6) continue; } else L+=v*v/den; if(L*wb>1+1e-6) continue; e[n2]=b; lev[d+1][n2]=L; n2++; }
      rec(s,d+1,n2,nd,nl2,nh2,pl2,Q2,sel); }
    s->nk--; }
}
EX I pairs(I nx,const unsigned*x,const I*v,const D*Q,const unsigned*Z,I nz,I l,I m,I*out,I maxs,LL*nodes){
  static S s; s.l=l;s.m=m;s.maxs=maxs;s.ns=0;s.over=0;s.nodes=0;s.out=out;s.nk=nx;s.n0=nx; I need[18],nl=4,nh=8,pl=80; for(I q=0;q<18;q++) need[q]=(q==l||q==m)?0:90;
  for(I k=0;k<nx;k++){ s.kz[k]=x[k]; s.kw[k]=v[k]; if((x[k]>>l&1)==(x[k]>>m&1)){ if(v[k]==10) nl--; else nh--; if(x[k]>>l&1) pl-=v[k]; for(I q=0;q<18;q++) if((x[k]>>q&1)!=(x[k]>>l&1)) need[q]-=v[k]; } }
  *nodes=0; if(nl<0||nh<0||pl<0) return 0; for(I q=0;q<18;q++) if(need[q]<0) return 0;
  I n=0; for(I t=0;t<nz;t++){ unsigned z=Z[t]; if((z>>l&1)!=(z>>m&1)) continue; I df=0; for(I q=0;q<18;q++) if((z>>q&1)!=(z>>l&1)) df|=1<<q; D L=0; for(I i=0;i<18;i++)for(I j=0;j<18;j++) L+=Q[18*i+j]*sg(z,i)*sg(z,j);
    for(I w=10;w<=15;w+=5){ if(w==10?!nl:!nh) continue; I ok=1,sum=10*w; for(I k=0;k<nx&&ok;k++){ I h=pc((z^x[k])&ALLB); if(h==0||h==18||(5+U(z,x[k]))*(w+v[k])>180) ok=0; sum+=W(z,x[k])*v[k]; } if(!ok||sum>160||L*w>1+1e-6) continue; for(I q=0;q<18&&ok;q++) if((df>>q&1)&&need[q]<w) ok=0; if(!ok) continue; if((z>>l&1)&&pl<w) continue; if(n>=MAXC) return -2; cz[n]=z;cw[n]=w;dif[n]=df;pool[0][n]=n;lev[0][n]=L;n++; } }
  I sel[1]; rec(&s,0,n,need,nl,nh,pl,Q,sel); *nodes=s.nodes; return s.over?-1:s.ns;
}
