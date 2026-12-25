// Checks for the reader of OPAC-020 (Mitchell Lee, "Restriction coefficients for partitions with at most three columns", arXiv 2506.11837v2, CC BY 4.0).
// node research/tools/originals/checks/opac-020.js
const sum=a=>a.reduce((x,y)=>x+y,0),J=JSON.stringify,trim=a=>{a=[...a];while(a.length&&!a.at(-1))a.pop();return a};
const parts=(n,m=n)=>{if(!n)return[[]];const o=[];for(let a=Math.min(n,m);a;a--)for(const r of parts(n-a,a))o.push([a,...r]);return o};
const upto=n=>Array.from({length:n+1},(_,i)=>parts(i)).flat();
const conj=l=>l.length?Array.from({length:l[0]},(_,j)=>l.filter(a=>a>j).length):[];
const inside=(m,l)=>m.every((a,i)=>a<=(l[i]||0));
const subs=l=>{const o=[],go=(i,a)=>{if(i===l.length){o.push(trim(a));return}for(let x=0;x<=Math.min(l[i],i?a[i-1]:1e9);x++)go(i+1,[...a,x])};go(0,[]);return o};
// Littlewood-Richardson tableaux of shape l/m: rows of numbers, read right to left, top to bottom
const lr=(l,m,want)=>{const o=[],cells=[];l.forEach((a,i)=>{for(let j=a-1;j>=(m[i]||0);j--)cells.push([i,j])});const T={},c=[];
 const go=k=>{if(k===cells.length){if(!want||J(trim(c))===J(want))o.push({content:trim(c),rows:l.map((a,i)=>{const r=[];for(let j=m[i]||0;j<a;j++)r.push(T[i+','+j]);return r})});return}
  const [i,j]=cells[k],hi=T[i+','+(j+1)]??99,lo=(T[(i-1)+','+j]??0)+1;
  for(let v=lo;v<=Math.min(hi,i+1);v++){if(want&&(c[v-1]||0)>=(want[v-1]||0))continue;if(v>1&&(c[v-2]||0)<=(c[v-1]||0))continue;while(c.length<v)c.push(0);c[v-1]++;T[i+','+j]=v;go(k+1);c[v-1]--;delete T[i+','+j]}};
 if(inside(m,l))go(0);return o};
const add=(A,k,v)=>{k=typeof k==='string'?k:J(k);A[k]=(A[k]||0)+v;if(!A[k])delete A[k]};
const skew=(l,m)=>{const A={};for(const t of lr(l,m))add(A,t.content,1);return A};
const strips=(m,r,vert)=>{const o=[],n=m.length+(vert?r:1),go=(i,a,left)=>{if(i===n){if(!left)o.push(trim(a));return}const b=m[i]||0,top=vert?Math.min(b+1,i?a[i-1]:1e9):i?m[i-1]:b+left;for(let x=b;x<=Math.min(top,b+left);x++)go(i+1,[...a,x],left-x+b)};go(0,[],r);return o};
const times=(A,r,vert)=>{const B={};for(const k in A)for(const l of strips(JSON.parse(k),r,vert))add(B,l,A[k]);return B};
const mul=(A,b)=>{const B={};for(const k in A){const m=JSON.parse(k);for(const l of parts(sum(m)+sum(b)))if(inside(m,l)){const c=lr(l,m,b).length;if(c)add(B,l,c*A[k])}}return B};
// the right side of Theorem 1.3, only shapes with n boxes
const half=(v,r)=>{const [a=0,b=0,c=0]=v,t=[(a+b-c-r)/2,(a-b+c-r)/2,(-a+b+c-r)/2];return t[2]>=0&&Number.isInteger(t[2])?trim(t):null};
const right=(l,n)=>{const A={};for(const t of subs(l)){const v=conj(t);for(let r=0;r<=sum(l);r++){const h=half(v,r);if(!h)continue;const B=times(mul(skew(l,t),h),r,1),d=Object.keys(B)[0];if(d===undefined)continue;const s=sum(JSON.parse(d));if(s<=n)for(const [k,x] of Object.entries(times(B,n-s)))add(A,k,x)}}return A};
// the tuples of Corollary 4.1
const tuples=(l,m)=>{const o=[];for(const t of subs(l)){const v=conj(t);for(let r=0;r<=sum(l);r++){const h=half(v,r);if(!h)continue;for(const T1 of lr(l,t)){const a=T1.content;for(const l2 of parts(sum(a)+sum(h)).filter(x=>inside(a,x)&&inside(x,m)))for(const T2 of lr(l2,a,h))for(const l3 of strips(l2,r,1))if(sum(m)>=sum(l3)&&strips(l3,sum(m)-sum(l3)).some(x=>J(x)===J(m)))o.push({r,nu:v,l1:a,l2,l3,T1:T1.rows,T2:T2.rows,h})}}}return o};
// ---- independent truth: characters
const zz=a=>{const c={};let z=1;for(const x of a){c[x]=(c[x]||0)+1;z*=x*c[x]}return z};
const memo={},chi=(l,a)=>{if(!a.length)return l.length?0:1;const key=J([l,a]);if(key in memo)return memo[key];
 const k=a[0],L=l.length,b=l.map((x,i)=>x+L-1-i);let s=0;
 b.forEach((x,i)=>{const y=x-k;if(y<0||b.includes(y))return;const sg=b.filter(z=>z<x&&z>y).length;const c=b.map((z,j)=>j===i?y:z).sort((p,q)=>q-p);s+=(-1)**sg*chi(trim(c.map((z,j)=>z-L+1+j)),a.slice(1))});return memo[key]=s};
const hs=(a,N)=>{const p=[1,...Array(N).fill(0)];for(const x of a)for(let j=x;j<=N;j++)p[j]+=p[j-x];return p};
const det=M=>{if(!M.length)return 1;let s=0;M[0].forEach((x,j)=>{if(x)s+=(-1)**j*x*det(M.slice(1).map(r=>r.filter((_,c)=>c!==j)))});return s};
const truth=(l,m)=>{const n=sum(m),N=sum(l)+l.length;let s=0;for(const a of parts(n)){const h=hs(a,N);s+=chi(m,a)*det(l.map((x,i)=>l.map((_,j)=>h[x-i+j]||0)))/zz(a)}return Math.round(s*1e6)/1e6};
const pleth=(m,r)=>{let P={'[]':0};const T={};for(const a of parts(sum(m))){let A={'[]':chi(m,a)/zz(a)};for(const k of a){const B={};for(const x in A)for(const b of parts(r))add(B,[...JSON.parse(x),...b.map(y=>y*k)].sort((p,q)=>q-p),A[x]/zz(b));A=B}for(const x in A)T[x]=(T[x]||0)+A[x]}
 const o={};for(const l of parts(r*sum(m))){let s=0;for(const x in T)s+=T[x]*chi(l,JSON.parse(x));s=Math.round(s*1e6)/1e6;if(s)o[J(l)]=s}return o};
const thm11=(m,r)=>{const u=r%2?conj(m):m,n=sum(m);if(u.length>r+1)return null;return conj(trim(Array.from({length:r+1},(_,i)=>n-(u[r-i]||0))))};
module.exports={parts,conj,lr,strips,right,tuples,truth,pleth,thm11,half,subs,J};
if(require.main!==module)return;
let bad=0;const ok=(name,x,more='')=>{if(!x)bad++;console.log(x?'ok  ':'FAIL',name,more)};
const eq=(A,B)=>J(Object.entries(A).sort())===J(Object.entries(B).sort());
{let c=0,g=1;for(let r=0;r<=5;r++)for(const m of upto(r<2?5:Math.floor(10/r))){const P=pleth(m,r),t=thm11(m,r);for(const l of parts(r*sum(m)))if((l[0]||0)<=r+1){c++;if((P[J(l)]||0)!==(t&&J(t)===J(l)?1:0))g=0}if(Object.values(P).some(x=>x<0||x%1))g=0}ok('Theorem 1.1, r<=5',g,c+' pairs')}
{let c=0,g=1;for(let r=0;r<=5;r++)for(const m of upto(r<2?4:Math.floor(10/r))){const P=pleth(m,r);for(const l of parts(r*sum(m)))if((l[0]||0)<=3){const [a=0,b=0,d=0]=m,k=conj(m)[0]||0;const w=r===0?m.length<=1&&!l.length:r===1?J(l)===J(m):r===2?m.length<=3&&J(l)===J(conj(trim([a+b,a+d,b+d]))):r===3?a<=1&&J(l)===J(conj(trim([k,k,k]))):!m.length&&!l.length;c++;if((P[J(l)]||0)!==(w?1:0))g=0}}ok('Corollary 1.2, r<=5',g,c+' pairs')}
{let c=0,g=1,tp=0;for(const l of upto(6))if((l[0]||0)<=3)for(let n=0;n<=6;n++){const R=right(l,n);for(const m of parts(n)){const t=truth(l,m);c++;if(t!==(R[J(m)]||0))g=0;if(sum(l)+n<=9){tp++;if(tuples(l,m).length!==t)g=0}}}ok('Theorem 1.3 and Corollary 4.1, |lambda|<=6, n<=6',g,c+' pairs, tuples counted for '+tp)}
{// Theorem 3.3: coefficient of s_mu in e_l[h_r^perp] is <e_l, s_mu[h_r]>
 const vec=(L,r,b)=>{const o=[],go=a=>{if(a.length===L){if(sum(a)===r)o.push(a);return}for(let x=0;x<=(b?1:r);x++)go([...a,x])};go([]);return o};
 const prod=(l,v)=>{let A={'[]':1};for(const k of l)A=times(A,k,v);return A};
 const rhs=(l,r,b)=>{const V=vec(l.length,r,b),S={};const go=(i,left,A)=>{if(i===V.length){if(left.every(x=>!x))for(const k in A)add(S,k,A[k]);return}for(let k=0;;k++){const w=left.map((x,q)=>x-k*V[i][q]);if(w.some(x=>x<0))break;go(i+1,w,times(A,k,b&&r%2));if(!sum(V[i]))break}};go(0,l,{'[]':1});return S};
 let c=0,g=1;for(const r of [1,2,3,4])for(const L of [1,2,3])for(let n=0;n<=8;n+=r)for(const l0 of parts(n).filter(x=>x.length<=L)){const l=[...l0,...Array(L-l0.length).fill(0)];for(const b of [0,1]){const E=prod(l0,b),A={};for(const m of parts(n/r)){const P=pleth(m,r);let s=0;for(const k in E)s+=E[k]*(P[k]||0);if(s)add(A,m,s)}c++;if(!eq(A,rhs(l,r,b)))g=0}}
 ok('Theorem 3.3, both parts',g,c+' cases');
 let c2=0,g2=1;for(let r=1;r<=4;r++){for(let n=0;n<=8;n++)for(const l0 of parts(n).filter(x=>x.length<=r+1)){const l=[...l0,...Array(r+1-l0.length).fill(0)],t=l.map(x=>n/r-x);let A=t.every(x=>x>=0&&Number.isInteger(x))?prod(t,r%2):{};c2++;if(!eq(A,rhs(l,r,1)))g2=0}}ok('Lemma 3.4',g2,c2+' cases')}
{// In the proof after Lemma 3.4 the parts must be those of the transpose
 const l=[3,1],r=2,n=4,t=conj(l),a=[0,1,2].map(i=>n/r-(t[2-i]||0)),b=[0,1,2].map(i=>n/r-(l[2-i]||0));ok('proof with the transpose: (3,1), r=2 gives mu=(1,1)',J(trim(a))==='[1,1]'&&pleth([1,1],2)[J(l)]===1);ok('  literally with lambda: not a partition',b.some(x=>x<0),J(b))}
{let g=1;for(const l of upto(6))for(const m of subs(l))for(const v of parts(sum(l)-sum(m)))if(lr(l,m,v).length!==lr(l,v,m).length)g=0;ok('c^lambda_{mu,nu} is symmetric, |lambda|<=6',g)}
ok('a restriction coefficient can be 0',truth([1],[1,1,1])===0,'lambda=(1), mu=(1,1,1)');
for(const [l,m] of [[[1],[2,1]],[[2],[2,1]],[[1,1],[2,1]],[[2,1],[2,1]],[[2,1],[3,1]],[[2,2],[2,2]],[[3],[2,1]],[[1],[3]]])console.log('    r',J(l),J(m),truth(l,m),'dim',tuples(l,m).length);
console.log(J(pleth([2],2)),J(pleth([1,1],2)),J(pleth([2],3)),J(pleth([1,1],3)),J(pleth([2,1],2)),J(pleth([3],2)));
console.log(bad?bad+' FAILED':'all passed');process.exit(bad?1:0);
