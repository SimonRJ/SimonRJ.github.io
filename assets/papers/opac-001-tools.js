// Sections 18 to 21 and the appendices of the OPAC-001 paper, written from the text: numbering paths in a tree, counting with states,
// two-way rounding, real cuts, triples, the mixed-base expansions, the dissections, the residual diagrams and words with two ones.
(root=>{
'use strict';
const cm=typeof module!=='undefined',X=cm?require('./opac-001-walks.js'):root.OPACWALK,M=cm?require('./opac-001-maps.js'):root.OPACMAP,{mod,rank}=X,span=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),T=m=>m*(m-1)/2,sg=m=>mod(m,2)?-1:1;
// Section 18: words of length L over 0,1. mass = accepted words below a prefix.
const mass=(W,pre)=>W.filter(w=>w.startsWith(pre)).length;
function encode(W,w){let k=0;const way=[];span(w.length).forEach(i=>{const pre=w.slice(0,i),left=mass(W,pre+'0'),b=w[i];if(b==='1')k+=left;way.push({pre,bit:b,left,right:mass(W,pre+'1'),k})});return{k,way}}
function decode(W,L,k){let pre='';const way=[];for(let i=0;i<L;i++){const left=mass(W,pre+'0'),b=k<left?'0':'1';way.push({pre,bit:b,left,right:mass(W,pre+'1'),k});if(b==='1')k-=left;pre+=b}return{w:pre,way}}
// a padded block: numbers 0..N-1 written with L digits, prefix v of length a
const padded=(N,L,v,a)=>{const b=2**(L-a);return Math.min(Math.max(0,N-v*b),b)};
// a machine: next[state][bit], final[state]. Row j: number of accepted words of length j from each state
const rowsOf=(m,L)=>{const R=[m.final.map(Number)];for(let j=0;j<L;j++)R.push(m.next.map(n=>R[j][n[0]]+R[j][n[1]]));return R};
// Frobenius coordinates [arm, leg] along the diagonal
const frob=l=>{const c=M.conj(l),o=[];for(let i=0;i<l.length&&l[i]>i;i++)o.push([l[i]-i-1,c[i]-i-1]);return o};
// two-way rounding on a pair of prefix trees. J(u,v) = joint count of the prefixes u and v
function rounding(A,B){const m=new Map(),J=(u,v)=>{const k=u+'|'+v;if(m.has(k))return m.get(k);let r;if(!u)r=mass(B,v);else if(!v)r=mass(A,u);else{const U=u.slice(0,-1),V=v.slice(0,-1),n=J(U,V);if(!n)r=0;else{const x=J(u,V)*J(U,v);r=u.at(-1)===v.at(-1)?Math.floor(x/n):-Math.floor(-x/n)}}m.set(k,r);return r};return J}
// the cut of d^(a/b): does it contain x/y ?  x/y < j/t with j^b <= t^b d^a.  Exact test: x^b < y^b d^a (0 is in every positive cut)
const inCut=(d,a,b,x,y)=>BigInt(x)**BigInt(b)<BigInt(y)**BigInt(b)*BigInt(d)**BigInt(a);
// Section 20: triples 0<=a<b<c<n with sum t
const triples=(n,t)=>{let k=0;for(let a=0;a<n;a++)for(let b=a+1;b<n;b++){const c=t-a-b;if(c>b&&c<n)k++}return k},added=(n,t)=>Math.max(0,Math.floor((t-1)/2)-Math.max(1,t-n)+1);
// Appendix C: coefficients of (1-z) G_k at q^e, from partitions (left) and from the lattice (right), as tables {i: value}
const clean=o=>Object.fromEntries(Object.entries(o).filter(([,v])=>v));
function mixedLeft(k,e){const d=3-k,o={};for(let m=-14;m<=14;m++){const r=e-k*T(m);if(r<0||r%d)continue;X.partitions(r/d).forEach(l=>{const i=rank(l)+k*m;o[i]=(o[i]||0)+sg(m)})}return clean(o)}
function lattice(k,e){const L=[];for(let b=0;b<=e+1;b++)for(let i=k===1?-b:-2*b;i<=(k===1?b:2*b+1);i++){const f=k===1?b*(3*b+1)/2-i*i:3*b*b+2*b-T(i),s=k===1?sg(i):sg(b);if(f===e)L.push({b,i,tag:'A',s});if(f+2*b+1===e)L.push({b,i,tag:'B',s:k===1?-s:s})}return L}
function mixedRight(k,e){const o={};lattice(k,e).forEach(({i,s})=>{o[i]=(o[i]||0)+s;o[i+1]=(o[i+1]||0)-s});return clean(o)}
const series=(k,e)=>{const o={};lattice(k,e).forEach(({i,s})=>o[i]=(o[i]||0)+s);return clean(o)};
// Appendices D and E: how many partitions of n have rank = r modulo p, r = 0..p-1
const classes=(p,n)=>{const v=Array(p).fill(0);X.partitions(n).forEach(l=>v[mod(rank(l),p)]++);return v};
// both sides of the quintuple product identity (D.4) times j(y;t): coefficient of y^i up to t^N
function quint(i,N){const L=Array(N+1).fill(0),R=Array(N+1).fill(0),E=Array(N+1).fill(0);const j={};for(let n=-40;n<=40;n++)j[n]=[sg(n),T(n)];
 for(let m=-40;m<=40;m++){const e=m*(3*m-1)/2;for(const [pw,x] of [[3*m,e],[3*m+1,e+m]]){const n=i-pw;if(Math.abs(n)>40)continue;const f=x+j[n][1];if(f>=0&&f<=N)L[f]+=sg(m)*j[n][0]}if(e<=N)E[e]+=sg(m)}
 if(mod(i,2)===0){const n=i/2;for(let f=0;f<=N;f++){const g=f+T(n);if(g<=N)R[g]+=sg(n)*E[f]}}return{L,R}}
// Appendix F: the positions left over in a hook of L squares
function leftOver(p,L){const all=span(L),u=mod(L,2*p);const taken=new Set();M.blocks(p,L).forEach(j=>span(p).forEach(k=>taken.add(j+k)));return all.filter(i=>!taken.has(i))}
const rest=(p,L)=>{const u=mod(L,2*p);return u-(u>=p&&u%2?p:0)};
const residual=(p,n)=>X.partitions(n).filter(l=>!M.strip(p,l)).length;
// Appendix G: words with two ones, turned by the inverse of two
function twoOrbits(p){const h=(p-1)/2,i2=(p+1)/2,turn=x=>mod(x+i2+h,p)-h,seen=new Set(),O=[];for(let a=-h;a<=h;a++)for(let b=a+1;b<=h;b++){let w=[a,b];if(seen.has(w.join()))continue;const o=[];while(!seen.has(w.join())){seen.add(w.join());o.push(w);w=w.map(turn).sort((x,y)=>x-y)}O.push(o)}return O}
// Lemma 13.2: the hooks of a self-mirrored diagram are stored in a partition of t with a repeated largest part. The result is a map size -> how often.
const pieces=h=>{const l=h.length,m=h.map((x,i)=>(x-(2*(l-i)-1))/2);return m.map((x,i)=>x-(m[i+1]||0))};
function store(h,t){
 const N=sum(h),l=h.length,d=pieces(h),P={},put=(v,k)=>{if(k)P[v]=(P[v]||0)+k};let top,a,j=0;
 if(l>=13){d.forEach((k,i)=>i&&put(i+1,k));top=2*l+2;a=l+1}
 else{const w=d.map((k,i)=>k*(i+1)),mx=Math.max(...w);j=w.indexOf(mx)+1;top=51+2*(l*(l-1)/2+j-1);a=26;d.forEach((k,i)=>{if(i+1!==j){put(2*(i+1),k>>1);put(2*(i+1)+1,k&1)}})}
 put(top,2);const r=t-sum(Object.entries(P).map(([v,k])=>v*k)),q=Math.floor(r/a);if(r<a)return null;put(a,q-1);put(a+r%a,1);return{P,top,j,d,l,u:(N-l*l)/2,rest:r};
}
function unstore(P,N){
 const top=Math.max(...Object.keys(P).map(Number)),d=[];let l,j;
 if(top%2===0){l=(top-2)/2;j=1;for(let i=2;i<=l;i++)d[i-1]=P[i]||0}
 else{const e=(top-51)/2;l=1;while(l*(l+1)/2<=e)l++;j=e-l*(l-1)/2+1;for(let i=1;i<=l;i++)if(i!==j)d[i-1]=2*(P[2*i]||0)+(P[2*i+1]||0)}
 const u=(N-l*l)/2;d[j-1]=0;d[j-1]=(u-sum(d.map((k,i)=>k*(i+1))))/j;const m=[];for(let i=l;i--;)m[i]=(m[i+1]||0)+d[i];return m.map((x,i)=>2*x+2*(l-i)-1);
}
// a list of l different odd numbers with sum N, chosen by a repeatable rule
function hooks(l,N,seed=1){let u=(N-l*l)/2;if(u<0||u%1)return null;const d=Array(l).fill(0);let r=seed;for(let i=l;i>1;i--){r=(r*1103515245+12345)%2147483648;d[i-1]=Math.floor(r/2147483648*(Math.floor(u/i)/(i>2?2:1)+1));d[i-1]=Math.min(d[i-1],Math.floor(u/i));u-=i*d[i-1]}d[0]=u;const m=[];for(let i=l;i--;)m[i]=(m[i+1]||0)+d[i];return m.map((x,i)=>2*x+2*(l-i)-1)}
const E={pieces,store,unstore,hooks,mass,encode,decode,padded,rowsOf,frob,rounding,inCut,triples,added,mixedLeft,mixedRight,series,lattice,classes,quint,leftOver,rest,residual,twoOrbits,T,sg};
if(cm)module.exports=E;else root.OPACTOOLS=E;
})(typeof window!=='undefined'?window:globalThis);
