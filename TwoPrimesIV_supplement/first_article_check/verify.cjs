// Independent finite Appendix A replay. Node.js built-ins only.
// Run: node --max-old-space-size=512 verify.cjs
const fs = require('node:fs');
const crypto = require('node:crypto');
const path = require('node:path');
const assert = require('node:assert/strict');
const hash = x => crypto.createHash('sha256').update(x).digest('hex');
function digits(p,N,D) {
  let values=[0], U=0, cardinality=1, ranges=[];
  for(let n=1;n<=N;n++) {
    const w=p**((n-1)**2), J=Math.floor(p**(2*n-1)/D);
    assert(Number.isSafeInteger(w*J));
    // Disjoint adjacent translates prove injectivity at this step.
    if(J>0) assert(w>2*U);
    const next=[];
    for(let j=-J;j<=J;j++) for(const a of values) next.push(a+w*j);
    values=next; U+=w*J; cardinality*=2*J+1; ranges.push(J);
  }
  assert.equal(values.length,cardinality);
  assert.equal(new Set(values).size,cardinality);
  return {values,U,cardinality,ranges};
}
function energy(A,B) {
  // sum_x r_{A+B}(x)^2 counts a+b=a'+b', equivalent to the required energy.
  const pairs=A.cardinality*B.cardinality;
  assert(Number.isSafeInteger(pairs*pairs));
  const offset=A.U+B.U, hist=new Uint32Array(2*offset+1);
  assert(hist.byteLength<900_000_000);
  for(const a of A.values) for(const b of B.values) hist[a+b+offset]++;
  let E=0, mass=0, peak=0;
  for(const c of hist) { E+=c*c; mass+=c; if(c>peak)peak=c; }
  assert.equal(mass,pairs); assert(peak<=Math.min(A.cardinality,B.cardinality));
  return {E,bytes:hist.byteLength,peak};
}
function gcd(a,b){while(b){[a,b]=[b,a%b]}return a;}
function fraction(a,b){const g=gcd(a,b);return `${a/g}/${b/g}`;}
function differences(T){const d=new Map();for(const x of T.values)for(const y of T.values){const t=x-y;d.set(t,(d.get(t)||0)+1);}return d;}
const rows=[];
const expected=[[20,254970797,51701301,992,1021],[26,43074411,12621765,1742,1893],[30,4288975,2329425,1875,2070],[40,283855,247975,2059,2452]];
for(const [D,wantE,wantE0,r1,r2] of expected){
  const A=digits(2,5,D),Y=digits(2,4,D),B=digits(3,4,D),Z=digits(3,3,D);
  const full=energy(A,B), low=energy(Y,Z), JA=A.ranges[4],JB=B.ranges[3];
  const originWeight=(2*JA+1)*(2*JB+1), E0=originWeight*low.E;
  const W=2*(Y.U+Z.U);let S=0,count=0,decomposedEnergy=0;
  const dy=differences(Y),dz=differences(Z),kernel=new Float64Array(2*W+1);
  assert(Number.isSafeInteger((Y.cardinality*Z.cardinality)**2));
  for(const [t,c] of dy)for(const [r,d] of dz)kernel[t-r+W]+=c*d;
  assert.equal(kernel[W],low.E);
  for(let m=-2*JA;m<=2*JA;m++)for(let n=-2*JB;n<=2*JB;n++){
    const shift=m*2**16-n*3**9;
    if(Math.abs(shift)<=W){const weight=(2*JA+1-Math.abs(m))*(2*JB+1-Math.abs(n));S+=weight;count++;decomposedEnergy+=weight*kernel[W-shift];}
  }
  assert.equal(decomposedEnergy,full.E);
  assert.equal(full.E,wantE);assert.equal(E0,wantE0);
  const numerator=BigInt(full.E-E0)*BigInt(2*W+1), core=BigInt(Y.cardinality*Z.cardinality)**2n;
  const denom1=core*BigInt(S),denom2=core*BigInt(S-originWeight);
  assert(denom1>0n&&denom2>0n);
  // Printed r/1000 is correct rounding iff ratio lies between (2r+-1)/2000.
  for(const [r,b] of [[r1,denom1],[r2,denom2]]){
    assert(BigInt(2*r-1)*b<=2000n*numerator);
    assert(2000n*numerator<BigInt(2*r+1)*b);
  }
  rows.push({D,sizes:[A.cardinality,B.cardinality,Y.cardinality,Z.cardinality],ranges:[JA,JB],lowerMax:[Y.U,Z.U],E:full.E,decomposedEnergy,lowerEnergy:low.E,E0,W,originWeight,S,admissiblePairs:count,ratios:[fraction(numerator,denom1),fraction(numerator,denom2)],rounded:[r1/1000,r2/1000],peakBytes:full.bytes});
}
function isqrt(n){assert(n>=0n);if(n<2n)return n;let x=1n<<BigInt(Math.ceil(n.toString(2).length/2));for(;;){const y=(x+n/x)>>1n;if(y>=x)return x;x=y;}}
const D=BigInt('547913827473197943798655644509661401435107249699612745874973254291260277773069');
const pStep=2n**(359n**2n),s=13n**(186n**2n),pNext=2n**(360n**2n),qNext=13n**(187n**2n);
assert(s<pStep);const L=pStep*(pNext<qNext?pNext:qNext),R=isqrt(L);assert(R*R<=L&&L<(R+1n)**2n);
const k=R/s,X=k*s-1n,J=13n**373n/D;
let U=0n;for(let n=1n;n<=186n;n++)U+=13n**((n-1n)**2n)*(13n**(2n*n-1n)/D);
assert(D*pStep<=X&&D*s<=X&&D*X<pNext&&D*X<qNext);
assert(1n<=U&&U<s&&k<=J);assert.equal((X+U)/s,k);assert.equal(X/s,k-1n);
assert(10n**337n<=k&&k<10n**338n);
assert(D%2n!==0n&&D%13n!==0n); // in particular D is no power of either base

// Rigorous outward fixed-point intervals; all endpoints divided by SCALE.
const SCALE=10n**40n;
const ceildiv=(a,b)=>(a+b-1n)/b;
const add=(a,b)=>[a[0]+b[0],a[1]+b[1]];
const sub=(a,b)=>{const c=[a[0]-b[1],a[1]-b[0]];assert(c[0]>=0n);return c;};
const mul=(a,b)=>[a[0]*b[0]/SCALE,ceildiv(a[1]*b[1],SCALE)];
const div=(a,b)=>{assert(b[0]>0n);return [a[0]*SCALE/b[1],ceildiv(a[1]*SCALE,b[0])];};
const sqrt=a=>{const lo=isqrt(a[0]*SCALE),hi=isqrt(a[1]*SCALE);return [lo,hi*hi===a[1]*SCALE?hi:hi+1n];};
const exact=n=>[n*SCALE,n*SCALE];
function logUnit(n,d){
  assert(d<=n&&n<=2n*d);
  // log(n/d)=2 sum_{j>=0} z^(2j+1)/(2j+1), z=(n-d)/(n+d)<=1/3.
  const a=n-d,b=n+d;let ap=a,bp=b,total=0n;
  const terms=80;
  for(let j=0;j<terms;j++){total+=2n*SCALE*ap/(BigInt(2*j+1)*bp);ap*=a*a;bp*=b*b;}
  // Tail <=2 z^(2terms+1)/[(2terms+1)(1-z^2)].
  const tail=ceildiv(2n*SCALE*ap*b*b,BigInt(2*terms+1)*bp*(b*b-a*a));
  return [total,total+BigInt(terms)+tail];
}
const log2=logUnit(2n,1n);
function logSmall(n){const b=BigInt(n.toString(2).length-1);const t=logUnit(n,1n<<b);return [t[0]+b*log2[0],t[1]+b*log2[1]];}
function logInteger(n){
  assert(n>0n);const shift=BigInt(Math.max(0,n.toString(2).length-100));const t=n>>shift;
  const lo=logSmall(t),hi=logSmall(n===(t<<shift)?t:t+1n);
  return [lo[0]+shift*log2[0],hi[1]+shift*log2[1]];
}
const a=log2,b=logInteger(13n),one=exact(1n),four=exact(4n);
const AS=add(div(one,sqrt(a)),div(one,sqrt(b))), c=div(add(div(one,a),div(one,b)),four);
const xs=mul(div(add(AS,sqrt(sub(mul(AS,AS),mul(four,c)))),exact(2n)),div(add(AS,sqrt(sub(mul(AS,AS),mul(four,c)))),exact(2n)));
const ld=logInteger(D),lx=logInteger(X),ld2=mul(ld,ld),normalized=div(lx,ld2);
const lowBoundary=add(xs,[SCALE/100n,SCALE/100n]),highBoundary=add(xs,[SCALE/2n,SCALE/2n]);
assert(normalized[0]>=lowBoundary[1]&&normalized[1]<=highBoundary[0]);
const lowMargin=sub(lx,mul(lowBoundary,ld2)),highMargin=sub(mul(highBoundary,ld2),lx);
assert(lowMargin[0]>1000n*SCALE&&highMargin[0]>1000n*SCALE);
function fmt(n){const str=n.toString().padStart(41,'0');return str.slice(0,-40)+'.'+str.slice(-40);}
function interval(x){return x.map(fmt);}
const px={D:D.toString(),sSmaller:true,isqrtChecked:true,admissibility:true,UinRange:true,kBelowJ:true,rangeDifference:1,kDigits:338,k:k.toString(),bitLengths:{L:L.toString(2).length,X:X.toString(2).length,U:U.toString(2).length,s:s.toString(2).length},decimalSHA256:{R:hash(R.toString()),X:hash(X.toString()),U:hash(U.toString()),J:hash(J.toString())},logD:interval(ld),xS:interval(xs),normalized:interval(normalized),unnormalizedMargins:[interval(lowMargin),interval(highMargin)],intervalMethod:'Integer rational atanh series, 80 terms with explicit tail; 100-bit truncation for large inputs; outward fixed-point interval arithmetic, scale 10^40'};
const output={status:'PASS',node:process.version,energies:rows,PX08:px,sourceSHA256:hash(fs.readFileSync(path.join(__dirname,'target.tex')))};
fs.writeFileSync(path.join(__dirname,'results.json'),JSON.stringify(output,null,2)+'\n');
console.log(JSON.stringify(output,null,2));
