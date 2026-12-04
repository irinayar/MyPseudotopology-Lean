using System;using System.Numerics;
// Independent exact circular-convolution replay. No FFT, floating point or author code calls.
class Certificates{
static BigInteger Pow(int p,int e)=>BigInteger.Pow(p,e);
static long Mod(long x,long q){x%=q;return x<0?x+q:x;}
static void Run(int D,int s,int t,int exponent,int[] digits){
 int Q=(int)Pow(3,exponent);var values=new long[Q];var cycle=new long[Q];values[0]=1;BigInteger mass=1;
 foreach(int j in digits){long J=(long)(Pow(2,2*j-1)/D),len=2*J+1,w=(long)(Pow(2,(j-1)*(j-1))%Q);mass*=len;long total=0,position=0;
  for(int r=0;r<Q;r++){cycle[r]=values[position];total=checked(total+cycle[r]);position+=w;if(position>=Q)position-=Q;}
  long full=len/Q,rest=len%Q,start=Mod(-J,Q),window=0;
  for(long r=0;r<rest;r++)window=checked(window+cycle[(start+r)%Q]);position=0;
  for(int r=0;r<Q;r++){values[position]=checked(full*total+window);window=checked(window-cycle[(start+r)%Q]+cycle[(start+r+rest)%Q]);position+=w;if(position>=Q)position-=Q;}
 }
 long vmod=(long)(Pow(2,t*t)%Q),at=0;for(int r=0;r<Q;r++){cycle[r]=values[at];at+=vmod;if(at>=Q)at-=Q;}
 long B(long index)=>cycle[Mod(index,Q)];
 // Separate left/right moments, sliding one position at a time.
 Int128 l0=0,l1=0,l2=0,r0=0,r1=0,r2=0;
 for(long j=1-D;j<0;j++){Int128 b=B(j);l0+=b;l1+=j*b;l2+=j*j*b;}
 for(long j=0;j<D;j++){Int128 b=B(j);r0+=b;r1+=j*b;r2+=j*j*b;}
 Int128 answer=0;var old=(l0,l1,l2,r0,r1,r2);
 for(int i=0;i<Q;i++){
  Int128 sum=(Int128)D*D*(l0+r0)+2*(Int128)D*(l1-r1)+l2+r2;answer+=(Int128)cycle[i]*sum;
  Int128 leftOut=B((long)i-D+1),center=B(i),rightIn=B((long)i+D);
  (l0,l1,l2)=(l0-leftOut+center,l1-l0+D*leftOut-center,l2-2*l1+l0-(Int128)D*D*leftOut+center);
  (r0,r1,r2)=(r0-center+rightIn,r1-r0+center+(D-1)*rightIn,r2-2*r1+r0-center+(Int128)(D-1)*(D-1)*rightIn);
 }
 if(old!=(l0,l1,l2,r0,r1,r2))throw new Exception("moments not periodic");
 BigInteger k0=(BigInteger)D*(2*(BigInteger)D*D+1)/3,den=k0*mass*mass,num=Q*(BigInteger)answer-den,g=BigInteger.GreatestCommonDivisor(num,den);num/=g;den/=g;
 bool hypotheses=Pow(2,t*t)>=20*D*Pow(3,s*s)&&(BigInteger)D*D*Pow(2,t*t)<Pow(3,(s+1)*(s+1))&&(BigInteger)D*D*Pow(2,t*t)<Pow(2,(t+1)*(t+1));
 Console.WriteLine($"D={D} Q=3^{exponent} hypotheses={hypotheses} mass={mass} numerator={num} denominator={den}");
}
static void Main(){Run(100,9,12,14,new[]{9,10,11,12});Run(360,13,17,14,new[]{16,17});Run(1000,13,17,16,new[]{16,17});}
}
