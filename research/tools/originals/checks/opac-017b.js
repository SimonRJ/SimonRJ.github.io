// node research/tools/originals/checks/opac-017b.js : every number the OPAC-017 cycle-type reader shows, by counting and by the paper's formulas.
const fs=require('fs'),vm=require('vm'),path=require('path'),assert=require('assert');
const window={};vm.runInNewContext(fs.readFileSync(path.join(__dirname,'../../../../assets/papers/opac-017b-viz.js'),'utf8'),{window,W:{widget(){},clip(){}},console,Math,Array,Option:class{}});
const O=window.OPAC017B,S=JSON.stringify,span=n=>Array.from({length:n},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),eq=(a,b,m)=>assert.equal(S(a),S(b),m),sf=r=>O.mu(r)!==0;
const uni=m=>{const p=m.indexOf(Math.max(...m));return m.every((v,i)=>!i||(i<=p?v>=m[i-1]:v<=m[i-1]))};
// Example 1.4
const six=['2341','2413','3142','3421','4123','4312'].map(w=>[...w].map(Number));
eq(O.cls([4]).map(w=>w.join('')).sort(),six.map(w=>w.join('')).sort());eq(six.map(O.cdes),[[3],[2,4],[1,3],[2,3],[1],[1,2]]);
const nw={2341:[3,4],2413:[2,4],3142:[1,3],3421:[2,3],4123:[1,4],4312:[1,2]},p={2341:4123,4123:4312,4312:3421,3421:2341,3142:2413,2413:3142};
for(const w in nw){eq(nw[w].filter(i=>i<4),O.des([...w].map(Number)));eq(nw[p[w]],O.shift(nw[w],4))}
// Theorem 1.5, Lemma 1.7, 1.9: counts by listing all shuffles, n up to 8, against the product formulas
let fam=0;for(let n=2;n<=8;n++)for(const l of O.parts(n)){const m=O.hooks(l);eq(m,O.M(l),l);const good=O.at1(m)===0&&O.quot(m).every(v=>v>=0);assert.equal(good,!O.bad(l),l);fam++}
console.log('Theorem 1.5: polynomial test agrees with the statement for',fam,'families, n = 2 to 8');
// a cyclic extension exists for sets of tableaux: here the forced cyclic counts for all families up to n = 6 (Theorem 2.11)
// f_j(r): integers, subsets, Lemma 5.11, unimodality, Lemma 5.13
for(let r=1;r<=14;r++)for(let k=0;k<=r;k++)assert.equal(O.choose(span(r).map(i=>i+1),k).filter(a=>sum(a)%r===1%r).length,O.f(k,r));
for(let r=1;r<=48;r++){const m=O.M1(r);assert(m.every(v=>v>=0)&&uni(m));for(let j=0;j<r;j++){const v=sum(O.divs(r).map(d=>O.mu(d)*O.C(r/d-1,Math.floor(j/d))*((j+Math.floor(j/d))%2?-1:1)))/r;assert(Math.abs(v-m[j])<1e-6*Math.max(1,m[j]))}
 const q=O.quot(m);assert.equal(O.at1(m)===0,!sf(r));if(!sf(r))assert(q.every(v=>v>=0))}
let c=0;for(let r=8;r<=200;r++)for(const d of O.divs(r).filter(d=>d>1))for(let j=2;j<r/2;j++){if(2*j===r-1&&r<=11)continue;let A=1;for(let i=1;i<=j;i++)if(i%d)A*=i/(r-i);assert((r-1)*(r-j)/(r-2*j)*A<=(d>2?1:1.5)+1e-9,[r,j,d]);c++}console.log('Lemma 5.13:',c,'cases, r = 8 to 200');
eq([1,2,3,4,5,6,7].map(O.M1),[[1],[0,1],[0,1,0],[0,1,1,0],[0,1,1,1,0],[0,1,2,1,1,0],[0,1,2,3,2,1,0]]);
// Theorem 1.10, Conjectures 8.1 and 8.2, Proposition 7.13 for equal loops, in exact whole numbers
const Cb=(n,k)=>{if(k<0||n<0||k>n)return 0n;let r=1n;for(let i=1;i<=k;i++)r=r*BigInt(n-k+i)/BigInt(i);return r},Cx=(x,k)=>{let r=1n;for(let i=0;i<k;i++)r=r*(x-BigInt(i))/BigInt(i+1);return r};
const gcd=(a,b)=>b?gcd(b,a%b):a,fb=(j,r)=>{let t=0n;for(const d of O.divs(gcd(r,j)||r))t+=BigInt(O.mu(d)*((d+1)*j/d%2?-1:1))*Cb(r/d,j/d);assert(t%BigInt(r)===0n);return t/BigInt(r)};
const table=(r,S)=>{let T=span(S+1).map(s=>Array(r*s+1).fill(0n));T[0][0]=1n;for(let j=0;j<=r;j++){const f=fb(j,r),w=span(S+1).map(k=>j%2?Cx(f,k):k?Cx(f+BigInt(k)-1n,k):1n),N=T.map(a=>a.map(()=>0n));T.forEach((a,s)=>a.forEach((v,i)=>{if(v)for(let k=0;s+k<=S;k++)if(w[k])N[s+k][i+j*k]+=v*w[k]}));T=N}return T};
const undo=e=>{const m=[];e.forEach((v,i)=>m.push(v-(i?m[i-1]:0n)));return m},uniB=m=>{let i=1;while(i<m.length&&m[i]>=m[i-1])i++;while(i<m.length&&m[i]<=m[i-1])i++;return i===m.length};
for(let r=1;r<=40;r++){const T=table(r,5);for(let s=1;s<=5;s++){const m=undo(T[s]);assert.equal(m.pop(),0n);assert(uniB(m),['unimodal',r,s]);if(r*s<=24)assert.equal(m.join(),O.Mrs(r,s).join());const q=undo(m),rest=q.pop();assert.equal(rest===0n,!sf(r));if(!sf(r))assert(q.every(v=>v>=0n));assert.equal(m.join()===[...m].reverse().join(),s===1?r%2===1||r%4===0:r%4===0,['palindrome',r,s]);if(r%2===0&&r!==6)assert(m.every((v,i)=>!i||i===m.length-1||m[i-1]*m[i+1]<=v*v),['log-concave',r,s])}}
console.log('Theorem 1.10, Conjectures 8.1 and 8.2 and Proposition 7.13 for r up to 40, s up to 5');
// Lemma 3.5 / Garsia 7.1 and Gessel–Reutenauer: multiplicities of all shapes
for(let n=2;n<=7;n++)for(const l of O.parts(n)){let x=0,y=0;for(const w of O.cls(l)){const a=2*Math.PI*O.maj(w)/n;x+=Math.cos(a);y+=Math.sin(a)}const v=l.every(q=>q===l[0])?O.mu(l[0]):0;assert(Math.abs(x-v)<1e-6&&Math.abs(y)<1e-6);assert.equal(O.at1(O.hooks(l)),v)}
for(let n=2;n<=6;n++)for(const l of O.parts(n)){const t={};for(const sh of O.parts(n)){const m=O.mult(l,sh);assert(m>=0);if(m)for(const T of O.syt(sh)){const k=S(O.tdes(T));t[k]=(t[k]||0)+m}}const u={};for(const w of O.cls(l)){const k=S(O.des(w));u[k]=(u[k]||0)+1}for(const k of new Set([...Object.keys(t),...Object.keys(u)]))assert.equal(t[k],u[k])}
// Centralisers: number of big loops commuting with g (r^s)
const big=(r,s)=>{const n=r*s,g=span(n).map(i=>Math.floor(i/r)*r+(i%r+1)%r+1);let N=0,Z=0;for(const w of O.perms(n)){if(span(n).every(i=>w[g[i]-1]===g[w[i]-1])){Z++;if(O.type(w).length===1)N++}}return[N,Z]};
const fact=n=>n<2?1:n*fact(n-1),phi=r=>span(r).filter(a=>{let x=a,y=r;while(y)[x,y]=[y,x%y];return x===1}).length||1;for(const [r,s] of [[1,3],[2,2],[2,3],[3,2],[4,2],[2,4],[6,1]])eq(big(r,s),[phi(r)*fact(s-1)*r**(s-1),fact(s)*r**s]);
// 7.2: Cellini. Which families are closed under the shift
const ok=[];for(let n=2;n<=8;n++)for(const l of O.parts(n)){const K=new Set(O.cls(l).map(w=>S(O.cdes(w))));if([...K].every(k=>K.has(S(O.shift(JSON.parse(k),n)))))ok.push(l.join('.'))}eq(ok,['2.1','3.1']);console.log('Conjecture 7.12 holds for n = 2 to 8: only',ok.join(' and '));
// Remark 7.9: the printed formula has C(n−1, j−1); with C(n/d−1, floor(j/d)) it is right
const nine=(n,j,b)=>sum(O.divs(n).map(d=>O.mu(d)*((j-Math.floor(j/d))%2?-1:1)*b(d)))/n;let wrong=0;for(let n=2;n<=8;n++)for(let j=0;j<n;j++){const t=O.hooks([n])[j];assert(Math.abs(nine(n,j,d=>O.C(n/d-1,Math.floor(j/d)))-t)<1e-9);if(Math.abs(nine(n,j,()=>O.C(n-1,j-1))-t)>1e-9)wrong++}console.log('Remark 7.9: printed formula differs from the count in',wrong,'of 35 cases; n = 4, j = 1 gives',nine(4,1,()=>1),'instead of',O.hooks([4])[1]);
// numbers quoted in the notes
eq(O.M([4,2]),[0,0,1,2,1,0]);eq(O.M([4,2,1]),[0,0,1,3,3,1,0]);eq(O.Mrs(4,2),[0,0,0,2,2,0,0,0]);
console.log('all checks passed');
