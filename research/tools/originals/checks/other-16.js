// Numbers and formulas of the paper on D(9) (arXiv 2304.03039), recomputed. Run: node other-16.js
// A monotone function on n elements is a 2^n-bit mask f: bit X is alpha(X). True on X means true on every subset of X.
'use strict';
const assert=(c,s)=>{console.log((c?'ok   ':'FAIL ')+s);if(!c)process.exitCode=1};
const mono=n=>{let L=[0,1];for(let i=0;i<n;i++){const w=1<<i,o=[];for(const lo of L)for(const hi of L)if((hi&~lo)===0)o.push((lo|hi<<w)>>>0);L=o}return L};
const bits=x=>{x=x-(x>>>1&0x55555555);x=(x&0x33333333)+(x>>>2&0x33333333);return((x+(x>>>4)&0x0f0f0f0f)*0x01010101)>>>24};
const maxi=(n,f)=>{const r=[];for(let X=0;X<1<<n;X++)if(f>>>X&1){let m=true;for(let i=0;i<n;i++)if(!(X>>i&1)&&f>>>(X|1<<i)&1)m=false;if(m)r.push(X)}return r};
const conn=(n,a,b,all)=>{let M=maxi(n,b);if(!all)M=M.filter(X=>!(a>>>X&1));let c=0;const seen=M.map(()=>0);for(let i=0;i<M.length;i++){if(seen[i])continue;c++;const st=[i];seen[i]=1;while(st.length){const p=st.pop();for(let j=0;j<M.length;j++)if(!seen[j]&&!(a>>>(M[p]&M[j])&1)){seen[j]=1;st.push(j)}}}return c};
const le=(a,b)=>(a&~b)===0,perms=n=>n?perms(n-1).flatMap(p=>[...Array(n)].map((_,i)=>[...p.slice(0,i),n-1,...p.slice(i)])):[[]];
const setmap=(n,p)=>[...Array(1<<n)].map((_,X)=>p.reduce((s,q,i)=>X>>i&1?s|1<<q:s,0));
const act=(m,f)=>{let g=0;for(let X=0;X<m.length;X++)if(f>>>X&1)g|=1<<m[X];return g>>>0};
const dual=(n,f)=>{let g=0;const N=1<<n;for(let X=0;X<N;X++)if(!(f>>>(N-1-X)&1))g|=1<<X;return g>>>0};
const D=[2n,3n,6n,20n,168n,7581n,7828354n,2414682040998n,56130437228687557907788n,286386577668298411128469151667598498812366n],R=[2,3,5,10,30,210,16353,490013148];
module.exports={mono,maxi,conn,le,perms,setmap,act,dual,D,R};
if(require.main===module){
const M=[0,1,2,3,4,5].map(mono);
assert(M.every((L,n)=>BigInt(L.length)===D[n]),'D(0)..D(5) counted: '+M.map(L=>L.length));
{const L=M[5];let c=0;for(const a of L)for(const b of L)if(le(a,b))c++;assert(BigInt(c)===D[6],'D(6) = pairs a<=b in D_5 = '+c)}
// classes
const classes=n=>{const S=perms(n).map(p=>setmap(n,p)),seen=new Set(),o=[];for(const f of M[n]){if(seen.has(f))continue;const s=new Set(S.map(m=>act(m,f)));s.forEach(x=>seen.add(x));o.push([f,s.size,S])}return o};
const K=[0,1,2,3,4,5].map(classes);assert(K.every((k,n)=>k.length===R[n]),'R(0)..R(5): '+K.map(k=>k.length));
{// R(6) by Burnside: number of functions of 6 variables fixed by one permutation of each cycle type
 const types={},L=M[5];for(const p of perms(6)){const s=[],v=[];for(let i=0;i<6;i++)if(!v[i]){let c=0,j=i;while(!v[j]){v[j]=1;j=p[j];c++}s.push(c)}const k=s.sort().join();(types[k]=types[k]||[p,0])[1]++}
 let tot=0;for(const [p,cnt] of Object.values(types)){const m=setmap(6,p),orb=[],sn=Array(64).fill(0);for(let X=0;X<64;X++)if(!sn[X]){const o=[];let Y=X;while(!sn[Y]){sn[Y]=1;o.push(Y);Y=m[Y]}orb.push(o)}
  // count down-sets of the poset of orbits
  const id=[];orb.forEach((o,i)=>o.forEach(X=>id[X]=i));const down=orb.map(o=>{const s=new Set();for(let i=0;i<6;i++)if(o[0]>>i&1)s.add(id[o[0]^1<<i]);return[...s]});const ord=orb.map((_,i)=>i).sort((a,b)=>bits(orb[a][0])-bits(orb[b][0]));
  const ix=[];ord.forEach((q,i)=>ix[q]=i);const cl=ord.map((q,i)=>{let s=1n<<BigInt(i);return s});ord.forEach((q,i)=>down[q].forEach(r=>cl[i]|=cl[ix[r]]));const up=ord.map((_,i)=>{let s=0n;cl.forEach((c,j)=>{if(c>>BigInt(i)&1n)s|=1n<<BigInt(j)});return s}),memo=new Map();
  const cntf=S=>{if(!S)return 1;const h=memo.get(S);if(h!==undefined)return h;let best=-1,bs=-1;for(let i=0;i<ord.length;i++)if(S>>BigInt(i)&1n){let a=(S&(cl[i]|up[i])),c=0;while(a){a&=a-1n;c++}if(c>bs){bs=c;best=i}}const r=cntf(S&~cl[best])+cntf(S&~up[best]);memo.set(S,r);return r};
  if(p.every((q,i)=>q===i)){tot+=Number(D[6]);continue}tot+=cnt*cntf((1n<<BigInt(ord.length))-1n)}
 assert(tot/720===R[6],'R(6) by Burnside = '+tot/720)}
// (7),(8): 2^C solutions, C counts only the maximal sets of beta that are not in alpha
let good=true,asWritten=0,pairs=0;for(const n of [0,1,2,3])for(const a of M[n])for(const b of M[n])if(le(a,b)){pairs++;let s=0;for(const x of M[n])for(const y of M[n])if(((x|y)>>>0)===b&&((x&y)>>>0)===a)s++;if(s!==2**conn(n,a,b))good=false;if(s!==2**conn(n,a,b,true))asWritten++}
assert(good,`number of solutions of (7),(8) is 2^C for all ${pairs} pairs, n<=3 (maximal sets already in alpha left out)`);console.log('     counting them too would be wrong in',asWritten,'pairs');
// (9) and (10)
const below=n=>new Map(M[n].map(a=>[a,M[n].filter(x=>le(x,a)).length])),above=n=>new Map(M[n].map(a=>[a,M[n].filter(x=>le(a,x)).length]));
for(const n of [0,1,2,3,4]){const lo=below(n),hi=above(n);let s=0;for(const a of M[n])for(const b of M[n])if(le(a,b))s+=lo.get(a)*2**conn(n,a,b)*hi.get(b);assert(BigInt(s)===D[n+2],`(9) for n=${n}: ${s}`)}
for(const n of [2,3,4]){const lo=below(n),hi=above(n),f=[1,1,2,6,24][n];let s=0,terms=0,valid=0,pr=0;for(const [a,da,S] of K[n])for(const [b,db] of K[n]){let t=0,c=0;for(const m of S){const g=act(m,b);if(le(a,g)){t+=2**conn(n,a,g);c++}}if(c)pr++;terms+=c;valid+=da*db*c/f;s+=lo.get(a)*da*hi.get(b)*db/f*t}assert(BigInt(Math.round(s))===D[n+2]&&BigInt(Math.round(valid))===D[n+1],`(10) for n=${n}: ${s}; ${pr} class pairs, ${terms} P-coefficients; the counts add up to D(${n+1}) = ${valid}`)}
{const n=5,lo=below(5),hi=above(5);let s=0n;for(const [a,da] of K[5]){let t=0;for(const b of M[5])if(le(a,b))t+=2**conn(5,a,b)*hi.get(b);s+=BigInt(da)*BigInt(lo.get(a))*BigInt(t)}assert(s===D[7],'D(7) from the 210 classes of D_5: '+s)}
// (11)
let sym=true,self=0,cnt=0;for(const n of [0,1,2,3,4]){const lo=below(n),hi=above(n);for(const a of M[n])for(const b of M[n])if(le(a,b)){const x=dual(n,a),y=dual(n,b);if(n===4){cnt++;if(b===x)self++}if(lo.get(a)!==hi.get(x)||hi.get(b)!==lo.get(y)||conn(n,a,b)!==conn(n,y,x))sym=false}}assert(sym,`(11) for all pairs, n<=4; n=4: ${self} of ${cnt} pairs are their own dual`);
// sizes for D(9)
const N=x=>Number(x),P=N(D[8])/5040;console.log('     D(8)/5040 =',P,' half',P/2,' 2*5.574e18 =',2*5.574e18,' average orbit in D_7',N(D[7])/R[7]);
assert(Math.abs(P/2/5.574e18-1)<.002&&Math.abs(1.148e19/2/5.574e18-1)>.02,'5.574e18 is half of 1.1148e19, not of 1.148e19');
const rate=300*450e6/4.061,h=5.574e18/rate/3600;console.log('     rate',rate,' hours',h,' alpha per second',R[7]/h/3600,' with 47000 h',R[7]/47000/3600,' at 5.2/s hours',R[7]/5.2/3600);
assert(Math.abs(rate/33e9-1)<.01&&Math.abs(h/47000-1)<.01,'33 billion a second, 47000 hours');
console.log('     jobs',R[7]/30000,' 15000*30000 =',15000*30000,' pairs per top',4.59e16/2/R[7],' share of valid permutations',5.574e18/(4.59e16/2*5040),' boards for 3 months',47000/(91*24));
assert(D[9]%210n===6n,'D(9) mod 210 = 6');console.log('     bits of D(9)',D[9].toString(2).length,' of D(8)',D[8].toString(2).length,' digits',D[9].toString().length,' one CPU node at 10 s per alpha: years',R[7]*10/3600/24/365.25);
// Korshunov
const C=(n,k)=>{let z=1;for(let i=1;i<=k;i++)z=z*(n-k+i)/i;return z},kor=n=>n%2?2**(C(n,(n-1)/2)+1)*Math.exp(C(n,(n-3)/2)*(2**(-(n+3)/2)+n*n*2**(-n-6)-n*2**(-n-3))+C(n,(n-1)/2)*(2**(-(n+1)/2)+n*n*2**(-n-4))):2**C(n,n/2)*Math.exp(C(n,n/2-1)*(2**(-n/2)+n*n*2**(-n-5)-n*2**(-n-4)));
for(let n=2;n<=9;n++)console.log('     Korshunov',n,kor(n).toPrecision(5),' estimate/true',(kor(n)/N(D[n])).toFixed(3));
assert(kor(9).toPrecision(3)==='1.15e+41'&&Math.abs(kor(5)/7581-2)<.05&&Math.abs(kor(7)/N(D[7])-1.1)<.02,'the paper: 1.15e41 for D(9), factor 2 for D(5), 10% for D(7)');
assert(Math.abs(5000/1e9*47000-.235)<1e-12&&Math.abs(1-Math.exp(-.235)-.2094)<1e-4,'0.235 expected upsets, chance '+(1-Math.exp(-.235)).toFixed(4));
}
