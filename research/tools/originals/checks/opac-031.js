// Checks for the notes of opac-031 (Rhoades and Wilson, superspace coinvariants). node opac-031.js
// Polynomials with whole-number coefficients modulo a large prime; every ideal is tested by linear algebra, degree by degree.
const P=1000003,assert=require('assert');let done=0;const ok=(v,m)=>{assert(v,m);done++};
const span=n=>Array.from({length:Math.max(0,n)},(_,i)=>i),md=a=>((a%P)+P)%P,pw=(a,e)=>{let r=1;a=md(a);while(e){if(e&1)r=r*a%P;a=a*a%P;e>>=1}return r},inv=a=>pw(a,P-2);
const subs=n=>span(1<<n).map(m=>span(n).filter(i=>m>>i&1).map(i=>i+1)),sum=a=>a.reduce((x,y)=>x+y,0),fac=n=>n<2?1:n*fac(n-1);
// a polynomial is a Map from "a,b,c" to a coefficient
const add=(a,b,c=1)=>{const r=new Map(a);for(const [k,v] of b){const w=md((r.get(k)||0)+c*v);w?r.set(k,w):r.delete(k)}return r};
const mul=(a,b)=>{const r=new Map();for(const [k,v] of a){const x=k.split(',').map(Number);for(const [l,w] of b){const y=l.split(',').map(Number),m=x.map((e,i)=>e+y[i]).join(',');const z=md((r.get(m)||0)+v*w);z?r.set(m,z):r.delete(m)}}return r};
const one=n=>new Map([[span(n).map(()=>0).join(','),1]]),X=(n,i)=>new Map([[span(n).map(j=>j+1===i?1:0).join(','),1]]),con=(n,c)=>md(c)?new Map([[span(n).map(()=>0).join(','),md(c)]]):new Map();
const der=(a,i)=>{const r=new Map();for(const [k,v] of a){const e=k.split(',').map(Number);if(e[i-1]){const c=md(v*e[i-1]);e[i-1]--;if(c)r.set(e.join(','),c)}}return r};
const mons=(n,d)=>{if(n===1)return[[d]];const o=[];for(let a=0;a<=d;a++)for(const r of mons(n-1,d-a))o.push([a,...r]);return o};
const h=(n,r,S)=>{if(r<0)return new Map();const o=new Map();if(!S.length)return r?o:one(n);for(const m of mons(S.length,r)){const e=span(n).map(()=>0);S.forEach((s,i)=>e[s-1]=m[i]);o.set(e.join(','),1)}return o};
const el=(n,r,S)=>{let o=new Map();for(const T of subs(S.length).filter(T=>T.length===r)){const e=span(n).map(()=>0);T.forEach(t=>e[S[t-1]-1]=1);o.set(e.join(','),1)}return o};
const eq=(a,b)=>add(a,b,-1).size===0,all=n=>span(n).map(i=>i+1);
const dot=(f,g)=>{let r=new Map();for(const [k,v] of f){let q=g;k.split(',').map(Number).forEach((e,i)=>{for(let t=0;t<e;t++)q=der(q,i+1)});r=add(r,q,v)}return r};
const prod=(n,L)=>L.reduce(mul,one(n)),dif=(n,i,j)=>add(X(n,i),X(n,j),-1);
// row reduction of sparse rows (Map from a key to a number)
const Red=()=>{const piv=new Map();return{put(row){row=new Map(row);for(;;){let k=null;for(const q of row.keys())if(k===null||q<k)k=q;if(k===null)return false;const p=piv.get(k);if(!p){const c=inv(row.get(k));for(const [a,v] of row)row.set(a,v*c%P);piv.set(k,row);return true}const c=row.get(k);for(const [a,v] of p){const w=md((row.get(a)||0)-c*v);w?row.set(a,w):row.delete(a)}}},get size(){return piv.size}}};
const shiftm=(f,m)=>{const r=new Map();for(const [k,v] of f)r.set(k.split(',').map((e,i)=>+e+m[i]).join(','),v);return r},deg=f=>sum([...f.keys()][0].split(',').map(Number));
const ideal=(n,gens,d)=>{const R=Red();for(const g of gens)if(g.size){const e=deg(g);if(e<=d)for(const m of mons(n,d-e))R.put(shiftm(g,m))}return R};
const hilb=(n,gens,top)=>span(top+1).map(d=>mons(n,d).length-ideal(n,gens,d).size);
const conv=(a,b)=>{const r=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>r[i+j]+=x*y));return r},qn=k=>k?Array(k).fill(1):[0];
const trim=a=>{a=a.slice();while(a.length>1&&!a.at(-1))a.pop();return a},same=(a,b)=>JSON.stringify(trim(a))===JSON.stringify(trim(b)),plus=(a,b)=>span(Math.max(a.length,b.length)).map(i=>(a[i]||0)+(b[i]||0));
const st=(J,n)=>{let c=0;return all(n).map(i=>J.includes(i)?c:++c)};
const qst=(n,k)=>n===0?(k?[0]:[1]):k<1||k>n?[0]:plus(conv(qn(k),qst(n-1,k)),qst(n-1,k-1)),qf=k=>all(k).map(qn).reduce(conv,[1]);
const rows=n=>span(n).map(j=>{const k=n-j;return trim(conv(qf(k),qst(n,k)))}); // fermionic degree j

// Lemma 2.1
for(let n=1;n<=9;n++){const L=span(n+1).map(()=>[0]);for(const J of subs(n))L[J.length]=plus(L[J.length],st(J,n).map(qn).reduce(conv,[1]));rows(n).forEach((r,j)=>ok(same(r,L[j]),'2.1'));ok(sum(L[n])===0,'top')}
ok(same(st([3,5,6],7),[1,2,2,3,3,3,4]),'st');
console.log('n=3 rows',JSON.stringify(rows(3)),' n=4 totals',rows(4).map(sum),'ordered Bell',[1,2,3,4,5,6].map(n=>sum(rows(n).map(sum))));
for(let n=2;n<=8;n++)rows(n).forEach((r,j)=>{const k=n-j;ok(r.length-1===(n-k)*(k-1)+k*(k-1)/2,'top degree')});

// the ring SR_n itself, straight from its definition (generators p_r and dp_r of the invariants)
const srn=(n,top)=>span(n+1).map(j=>span(top+1).map(d=>{const sets=subs(n).filter(J=>J.length===j),R=Red(),key=(J,k)=>J.join('')+'|'+k;
 for(let r=1;r<=n;r++){for(const J of sets)if(d>=r)for(const m of mons(n,d-r)){const row=new Map();for(let i=1;i<=n;i++){const e=m.slice();e[i-1]+=r;row.set(key(J,e.join(',')),md((row.get(key(J,e.join(',')))||0)+1))}R.put(row)}
  if(j&&d>=r-1)for(const K of subs(n).filter(K=>K.length===j-1))for(const m of mons(n,d-r+1)){const row=new Map();for(let i=1;i<=n;i++){if(K.includes(i))continue;const e=m.slice();e[i-1]+=r-1;const J=[...K,i].sort((a,b)=>a-b),s=K.filter(x=>x<i).length%2?-1:1;row.set(key(J,e.join(',')),md(s))}R.put(row)}}
 return sets.length*mons(n,d).length-R.size}));
for(const [n,top] of [[1,2],[2,3],[3,5],[4,7]]){const S=srn(n,top),r=rows(n);r.forEach((v,j)=>ok(same(v,S[j]),'SR_'+n+' '+j+JSON.stringify(S)));ok(sum(S[n])===0,'SR top')}
console.log('Hilbert series of SR_n agrees with (1.10) for n=1..4');

// Lemma 3.3
for(let n=2;n<=5;n++)for(const S of subs(n))for(const a of S)for(const b of S)for(const c of all(n))if(!S.includes(c))for(let r=1;r<=4;r++){const T=[...S,c].sort((x,y)=>x-y),L=der(h(n,r,S),a);let R=der(h(n,r,S),b);R=add(R,mul(dif(n,c,b),der(h(n,r-1,T),b)));R=add(R,mul(dif(n,c,a),der(h(n,r-1,T),a)),-1);ok(eq(L,R),'3.3')}
// the polynomials p_{J,i}
const seq=(J,n)=>all(n).map(i=>{if(!J.length||i<J[0])return h(n,i,all(n).slice(i-1));const T=[...new Set([...J,...all(n).slice(i)])].sort((a,b)=>a-b),r=n-T.length+1,s=J.filter(j=>j<=i).at(-1);return der(h(n,r,T),s)});
const fJ=(J,n)=>prod(n,J.flatMap(j=>[X(n,j),...all(n).slice(j).map(i=>dif(n,j,i))]));
const en=n=>all(n).map(r=>el(n,r,all(n)));
for(let n=1;n<=5;n++)for(const S of subs(n))if(S.length)for(let r=n-S.length+1;r<=n;r++)ok((I=>!I.put(h(n,r,S)))(ideal(n,en(n),r)),'3.3 member');
for(let n=1;n<=4;n++)for(const J of subs(n)){const p=seq(J,n),s=st(J,n);p.forEach((g,i)=>ok(g.size&&deg(g)===s[i],'degree'));
 if(J.includes(1)){ok(!ideal(n,en(n),deg(fJ(J,n))).put(fJ(J,n)),'4.7 in');continue}
 const H=s.map(qn).reduce(conv,[1]),D=sum(s)-n,f=fJ(J,n);ok(same(hilb(n,p,D+1),H),'regular '+J);
 ok(deg(f)===sum(s.map((v,i)=>i+1-v)),'deg f');ok(D+deg(f)===n*(n-1)/2,'socle');ok(ideal(n,en(n),deg(f)).put(f),'4.7 out');
 p.forEach(g=>ok(!ideal(n,en(n),deg(g)+deg(f)).put(mul(g,f)),'4.10'));
 // colon ideal has the same size: multiplication by f_J on C[x]/I_n has rank prod in each degree
 for(let d=0;d<=D;d++){const R=ideal(n,en(n),d+deg(f)),b=R.size;for(const m of mons(n,d))R.put(shiftm(f,m));ok(R.size-b===H[d],'colon')}
 for(const j of J){const g=der(h(n,n-J.length+1,J),j);ok(!ideal(n,p,deg(g)).put(g),'3.4')}
 // Artin monomials (Conjecture 5.5, now a theorem)
 for(let d=0;d<=D;d++){const R=ideal(n,p,d);for(const m of mons(n,d).filter(m=>m.every((e,i)=>e<s[i])))ok(R.put(new Map([[m.join(','),1]])),'5.5');}
 // Hard Lefschetz with l = x1+2x2+...
 let l=new Map();all(n).forEach(i=>l=add(l,X(n,i),i));for(let i=0;2*i<D;i++){const q=span(D-2*i).reduce(a=>mul(a,l),one(n)),R=ideal(n,p,D-i),b=R.size;for(const m of mons(n,i))R.put(shiftm(q,m));ok(R.size-b===H[i],'6.1')}}
console.log('Sections 3 to 6: regular sequences, colon ideals, Artin monomials, Lefschetz for all J, n<=4');

// matrix H, operators D_J, polynomials F_{J,K}
const det=(n,A)=>{if(!A.length)return one(n);let r=new Map();A[0].forEach((v,j)=>{if(v.size)r=add(r,mul(v,det(n,A.slice(1).map(w=>w.filter((_,k)=>k!==j)))),j%2?-1:1)});return r};
const Hm=n=>all(n).map(i=>all(n).map(j=>h(n,i-j,all(n).slice(i-1)))),comp=(J,n)=>all(n).filter(i=>!J.includes(i)),star=(J,n)=>J.map(k=>n-k+1).sort((a,b)=>a-b);
const minor=(n,H,R,C)=>det(n,R.map(r=>C.map(c=>H[r-1][c-1]))),pows=(n,i,e)=>{let r=one(n);for(let t=0;t<e;t++)r=mul(r,X(n,i));return r};
const F=(n,J,K)=>{const H=Hm(n);let r=new Map();for(const I of subs(n).filter(I=>I.length===J.length))r=add(r,mul(minor(n,H,comp(J,n),star(comp(I,n),n)),det(n,K.map(k=>I.map(i=>pows(n,k,i))))),sum(I)%2?-1:1);return r};
const ge=(J,K)=>J.every((j,i)=>j>=K[i]);
for(let n=1;n<=4;n++)for(const J of subs(n))for(const K of subs(n).filter(K=>K.length===J.length)){const f=F(n,J,K);
 if(!ge(J,K))ok(!f.size,'4.8');if(ge(K,J)&&ge(J,K))ok(eq(f,fJ(J,n))||!add(f,fJ(J,n)).size,'4.8 diag');
 const g=mul(prod(n,K.map(k=>X(n,k))),det(n,K.map(k=>J.map(j=>prod(n,all(n).slice(j).map(i=>dif(n,k,i)))))));ok(eq(f,g)||!add(f,g).size,'4.19');
 const A=[...K.map(k=>span(n).map(j=>pows(n,k,n-j))),...comp(J,n).map(b=>all(n).map(j=>h(n,b-j,all(n).slice(b-1))))],D=det(n,A);ok(eq(f,D)||!add(f,D).size,'4.5')
 for(const I of subs(n).filter(I=>I.length===J.length))if(minor(n,Hm(n),comp(J,n),star(comp(I,n),n)).size)ok(ge(star(I,n),J),'J <= I* (the paper prints it the other way round)')}
const show=f=>[...f].map(([k,v])=>(v>P/2?v-P:v)+'*'+k).join(' ');
for(const [J,K] of [[[1,2],[1,2]],[[1,3],[1,2]],[[1,3],[1,3]],[[2,3],[1,2]],[[2,3],[1,3]],[[2,3],[2,3]]])console.log('F_'+J.join('')+','+K.join('')+' =',show(F(3,J,K)));
// Lemma 4.2, with the determinant read as an operator that acts once on f; the sign is that of reversing r letters
const dj=(n,j,w)=>{const o=new Map();for(const [T,f] of w){const S=T?T.split('').map(Number):[];for(const i of all(n)){if(S.includes(i))continue;let g=f;for(let t=0;t<j;t++)g=der(g,i);if(!g.size)continue;const U=[...S,i].sort((a,b)=>a-b).join(''),s=S.filter(x=>x>i).length%2?-1:1;o.set(U,add(o.get(U)||new Map(),g,s))}}return o};
{const n=3,f=add(new Map([['4,3,2',5],['2,2,5',1]]),new Map([['3,4,1',2]]));for(const I of subs(3)){let w=new Map([['',f]]);for(const i of I.slice().reverse())w=dj(n,i,w);for(const K of subs(3).filter(K=>K.length===I.length)){const op=dot(det(n,K.map(k=>I.map(i=>pows(n,k,i)))),f),s=I.length*(I.length-1)/2%2?-1:1;ok(eq(w.get(K.join(''))||new Map(),add(new Map(),op,s)),'4.2')}}}

// Nietzschean permutations
const perms=n=>n?perms(n-1).flatMap(p=>span(n).map(i=>[...p.slice(0,i),n,...p.slice(i)])):[[]],res=(w,j)=>w[j-1]===w.length||w.indexOf(w[j-1]+1)>j-1;
for(let n=1;n<=7;n++){const W=perms(n);for(const J of subs(n))ok(W.filter(w=>J.every(j=>!res(w,j))).length===st(J,n).reduce((a,b)=>a*b,1),'4.11')}
for(let n=1;n<=5;n++)for(const J of subs(n))ok(st(J,n).every((v,i)=>v===i+1-J.filter(j=>j<=i+1).length),'choices are k minus, not k+1 minus');
const f4=[[1,4,9,16,25,36,48,60,71,80,87,92,94,92,87,80,71,60,48,36,25,16,9,4,1],[4,15,32,55,84,118,152,182,204,215,216,207,188,161,132,105,80,58,40,26,16,9,4,1],[6,20,39,64,95,128,154,168,164,140,122,100,75,52,34,20,10,4,1],[4,10,16,25,36,43,44,36,16,9,4,1],[1]];
ok(JSON.stringify(f4.map(sum))==='[1152,2304,1396,244,1]','F4 sums '+f4.map(sum));ok(same(f4[0],[2,6,8,12].map(qn).reduce(conv)),'F4 invariants');
// Lemma 5.6 and equation (5.31)
for(let n=1;n<=3;n++)for(let r=1;r<=4;r++)for(let p=1;p<=n+1;p++){const g=all(n).map(i=>der(h(n,i<p?r:r+1,all(n)),i));let L=new Map();all(n).forEach(i=>L=add(L,i<p?mul(X(n,i),g[i-1]):g[i-1]));ok(eq(L,add(new Map(),h(n,r,all(n)),r+n-p+1)),'5.31');if(r===1&&p>1)continue;const H=all(n).map(i=>qn(i<p?r-1:r)).reduce(conv,[1]);ok(same(hilb(n,g,H.length),H),'5.34');for(let d=0;d<H.length;d++){const R=ideal(n,g,d);for(const m of mons(n,d).filter(m=>m.every((e,i)=>e<(i+1<p?r-1:r))))ok(R.put(new Map([[m.join(','),1]])),'5.6')}}
console.log('all checks passed:',done);
// The last step in the proof of Lemma 3.5. With x_j = 0 for j in J the paper uses the p_{J,i} with i not in J. For n=7, J={3,5,6} one of
// them becomes 0. The place just before each free letter works instead.
{const n=7,J=[3,5,6],p=seq(J,n),z=g=>new Map([...g].filter(([k])=>J.every(j=>k.split(',')[j-1]==='0')));console.log('p_{J,i} with x3=x5=x6=0:',p.map((g,i)=>(i+1)+': '+(show(z(g))||'0')).join(' | '));ok(!z(p[6]).size,'p7 becomes 0')}
for(let n=2;n<=6;n++)for(const J of subs(n)){if(!J.length||J.includes(1))continue;const p=seq(J,n),z=g=>new Map([...g].filter(([k])=>J.every(j=>k.split(',')[j-1]==='0')));for(const c of comp(J,n)){const i=c<J[0]?c:c-1,g=z(p[i-1]),later=comp(J,n).filter(q=>q>c),only=[...g].filter(([k])=>later.every(q=>k.split(',')[q-1]==='0'));ok(only.length===1&&+only[0][0].split(',')[c-1]>0,'triangular '+J+' '+c)}}
console.log('with the last step:',done);
// The 5 by 5 example after Lemma 4.8 (J={1,3}): the second column of the last 2 by 2 determinant must be (x_a-x_4)(x_a-x_5).
{const x=[7,3,11,5,2],a=0,b=2,hh=(d,S)=>d<0?0:S.length?span(d+1).reduce((t,e)=>t+x[S[0]-1]**e*hh(d-e,S.slice(1)),0):d?0:1,D=A=>A.length?A[0].reduce((t,v,j)=>t+(j%2?-1:1)*v*D(A.slice(1).map(r=>r.filter((_,k)=>k!==j))),0):1;
 const M=[[5,4,3,2,1].map(e=>x[a]**e),[5,4,3,2,1].map(e=>x[b]**e),...[2,4,5].map(i=>[1,2,3,4,5].map(j=>hh(i-j,all(5).slice(i-1))))],p=(u,S)=>S.reduce((t,i)=>t*(x[u]-x[i-1]),1),small=S=>x[a]*x[b]*(p(a,[2,3,4,5])*p(b,S)-p(b,[2,3,4,5])*p(a,S));
 console.log('determinant',D(M),'with (x4,x5)',small([4,5]),'as printed with x5 only',small([5]));ok(Math.abs(D(M))===Math.abs(small([4,5])),'small determinant');ok(Math.abs(D(M))!==Math.abs(small([5])),'printed one differs')}
console.log('all:',done);
// Lemma 5.6, the step from p to p+1: which ideal contains which?
{let a=0,b=0,all1=0;for(let n=1;n<=3;n++)for(let r=2;r<=4;r++)for(let p=1;p<=n;p++){const G=q=>all(n).map(i=>der(h(n,i<q?r:r+1,all(n)),i)),inside=(A,B)=>A.every(g=>!g.size||!ideal(n,B,deg(g)).put(g));all1++;if(inside(G(p+1),G(p)))a++;if(inside(G(p),G(p+1)))b++;
  const xp=G(p+1).map(g=>mul(X(n,p),g));ok(inside(xp,G(p)),'x_p J_{p+1} in J_p')}console.log('J_{p+1} in J_p:',a,'of',all1,'| J_p in J_{p+1}:',b,'of',all1);ok(b===all1&&a===0,'direction')}
console.log('all:',done);
