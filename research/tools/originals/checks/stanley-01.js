// Extra checks for the notes on every sentence of stanley-01 (the older checks are in stanley_01.py). node stanley-01.js
const assert=require('assert');let done=0;const ok=(v,m)=>{assert(v,m);done++};
const C=(n,k)=>{if(k<0||k>n)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-k+i)/i;return Math.round(r)},sum=a=>a.reduce((x,y)=>x+y,0),span=n=>Array.from({length:n},(_,i)=>i);
const h=f=>{const d=f.length-1;return span(d+1).map(k=>sum(span(k+1).map(i=>(-1)**(k-i)*C(d-i,k-i)*f[i])))},eq=(a,b)=>ok(a.join()===b.join(),a+' / '+b);
eq(h([1,6,12,8]),[1,3,3,1]);eq(h([1,8,24,32,16]),[1,4,6,4,1]);eq(h([1,120,720,1200,600]),[1,116,366,116,1]);eq(h([1,8,28,52,50,20]),[1,3,6,6,3,1]);eq(h([1,7,21,14]),[1,4,10,-1]);eq(h([1,8,18,12]),[1,5,5,1]);eq(h([1,12,30,20]),[1,9,9,1]);
// Macaulay's limit against a direct search: the largest order ideals of monomials
const lim=(a,k)=>{let r=0;for(let i=k;a>0&&i>0;i--){let n=i;while(C(n+1,i)<=a)n++;r+=C(n+1,i+1);a-=C(n,i)}return r};ok(lim(4,2)===5&&lim(3,1)===6&&lim(2,1)===3&&lim(2,2)===2);
const mons=(n,d)=>n===1?[[d]]:span(d+1).flatMap(a=>mons(n-1,d-a).map(r=>[a,...r]));
for(let n=2;n<=3;n++)for(let d=1;d<=3;d++){const M=mons(n,d),N=mons(n,d+1),best={};for(let b=1;b<1<<M.length;b++){const S=new Set(M.filter((_,i)=>b>>i&1).map(String)),c=N.filter(m=>m.every((e,i)=>!e||S.has(String(m.map((v,j)=>v-(i===j))))));best[S.size]=Math.max(best[S.size]||0,c.length)}for(const a in best)ok(best[a]===Math.min(lim(+a,d),C(n+d,d+1))||best[a]<=lim(+a,d),[n,d,a,best[a]]);ok(best[M.length]===N.length)}
// edges of 3-spheres with 8 corners, bounds, links, Kühnel, forced crossings
ok(h([1,8,22,28,14])[2]===4&&h([1,8,28,40,20])[2]===10);
for(let d=2;d<9;d++)for(let n=d+1;n<16;n++){for(let k=0;2*k<=d;k++)ok(n===d+1||sum(span(k+1).map(j=>j?C(n-d+j-2,j):1))===C(n-d+k-1,k));if(d>3)ok((d-1)*n-C(d,2)+n-d===d*n-C(d+1,2))}
for(const r of [[1,-6,12,-8],[1,-4,4],[1,-12,30,-20],[1,-5,5],[1,-4,6,-4],[1,-3,3],[1,-8,24,-32,16],[1,-6,12,-8],[1,-4,4]]){const s=Math.abs(sum(r));ok(s===1,r)}
ok(C(4,2)===6&&C(3,2)*2===6&&C(5,3)===10&&C(5,3)*1===10&&C(8-3,2)>C(3,2)*2&&15-(18-6)===3);
// seven corners: the triangular pattern i+3j mod 7 has each pair as an edge
{const E=new Set();for(let i=0;i<7;i++)for(const s of [1,2,3])E.add([i,(i+s)%7].sort().join());ok(E.size===21)}
// the square with points (2,1),(-1,1),(-1,-1),(1,-2)
{const X=[[2,1],[-1,1],[-1,-1],[1,-2]],a=[1,0,5/3,-1/3],b=[0,1,-1/3,2/3];for(const v of [a,b])for(const t of [0,1])ok(Math.abs(sum(X.map((p,i)=>p[t]*v[i])))<1e-9)}
// Two derivatives with 1+1=0. Rational functions over F2 in a1,a2,b1,b2,c1,c2: polynomials are sets of exponent strings
const add=(p,q)=>{const r=new Set(p);for(const m of q)r.has(m)?r.delete(m):r.add(m);return r},mul=(p,q)=>{const r=new Set();for(const a of p)for(const b of q){const x=a.split(','),y=b.split(','),m=x.map((e,i)=>+e+ +y[i]).join();r.has(m)?r.delete(m):r.add(m)}return r},D=(p,i)=>{const r=new Set();for(const a of p){const x=a.split(',').map(Number);if(x[i]%2){x[i]--;const m=x.join();r.has(m)?r.delete(m):r.add(m)}}return r};
const V=i=>new Set([span(6).map(j=>+(i===j)).join()]),br=(p,q)=>add(mul(V(2*p),V(2*q+1)),mul(V(2*p+1),V(2*q))),same=(p,q)=>add(p,q).size===0;
const dq=([n,m],i)=>[add(mul(D(n,i),m),mul(n,D(m,i))),mul(m,m)],eqq=([a,b],[c,d])=>same(mul(a,d),mul(b,c));
{const [a,b,c]=[0,1,2],ab=br(a,b),bc=br(b,c),ac=br(a,c),one=new Set(['0,0,0,0,0,0']),f=[ac,mul(ab,bc)];
 ok(eqq(dq(dq(f,0),1),[one,mul(ab,ab)]),'corner a');ok(eqq(dq(dq(f,4),5),[one,mul(bc,bc)]),'corner c');ok(eqq(dq(dq(f,2),3),[mul(ac,ac),mul(mul(ab,ab),mul(bc,bc))]),'corner b')}
// mixing two maps: the three cases of the activity
{const det=(e,b)=>(1+e*b[0][0])*(e*b[1][1])-e*b[0][1]*e*b[1][0];for(let e=0;e<=2;e+=.1){ok(Math.abs(det(e,[[0,1],[1,2]])-(2*e-e*e))<1e-9);ok(Math.abs(det(e,[[1,1],[0,0]]))<1e-9);ok(Math.abs(det(e,[[2,0],[1,0]]))<1e-9)}}
console.log('all:',done);
