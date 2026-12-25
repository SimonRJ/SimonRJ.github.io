// Checks for OPAC-008 (arXiv 2610.28780v1). Linear algebra is done modulo one prime; closed formulas with exact integers or fractions.
// node research/tools/originals/checks/opac-008.js
let bad=0;const ok=(n,c)=>{console.log((c?'ok   ':'FAIL ')+n);if(!c)bad++};
const P=67108859,md=x=>((x%P)+P)%P,mu=(a,b)=>a*b%P,pw=(a,e)=>{let r=1;a=md(a);for(;e;e=Math.floor(e/2)){if(e%2)r=mu(r,a);a=mu(a,a)}return r},iv=a=>pw(a,P-2),fr=(a,b)=>mu(md(a),iv(md(b)));
let seed=12345;const rnd=()=>{seed=(seed*48271)%2147483647;return seed%P};
const echelon=()=>{const R=[];return{R,add(v){v=v.slice();for(const[p,w]of R)if(v[p]){const c=v[p];for(let i=0;i<v.length;i++)if(w[i])v[i]=md(v[i]-mu(c,w[i]))}const p=v.findIndex(x=>x);if(p<0)return false;const c=iv(v[p]);R.push([p,v.map(x=>mu(x,c))]);return true},get rank(){return R.length}}};
const rank=M=>{const e=echelon();M.forEach(r=>e.add(r.map(md)));return e.rank};
const det=M=>{M=M.map(r=>r.map(md));let d=1;const n=M.length;for(let c=0;c<n;c++){let p=c;while(p<n&&!M[p][c])p++;if(p===n)return 0;if(p!==c){[M[p],M[c]]=[M[c],M[p]];d=md(-d)}d=mu(d,M[c][c]);const q=iv(M[c][c]);for(let r=c+1;r<n;r++)if(M[r][c]){const f=mu(M[r][c],q);for(let j=c;j<n;j++)M[r][j]=md(M[r][j]-mu(f,M[c][j]))}}return d};
const parts=(n,mx=n,len=99)=>{if(!n)return[[]];if(!len)return[];const R=[];for(let a=Math.min(n,mx);a;a--)for(const q of parts(n-a,a,len-1))R.push([a,...q]);return R};
const perms=n=>n?perms(n-1).flatMap(([p,s])=>Array.from({length:n},(_,i)=>[[...p.slice(0,i),n-1,...p.slice(i)],s*((n-1-i)%2?-1:1)])):[[[],1]];
// polynomials in q
const add=(a,b,k=1)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+k*(b[i]||0)),mul=(a,b)=>{const c=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>c[i+j]+=x*y));return c},sh=(a,d)=>[...Array(d).fill(0),...a],tr=a=>{a=a.slice();while(a.length>1&&!a[a.length-1])a.pop();return a},eq=(a,b)=>tr(a).join()===tr(b).join(),one=n=>{const c=Array(n+1).fill(0);c[0]=1;c[n]-=1;return c};
const G=(n,r)=>{if(r<0||r>n||n<0)return[0];if(!r||r===n)return[1];return add(G(n-1,r-1),sh(G(n-1,r),r))},bin=(n,r)=>r<0||r>n?0:r?bin(n-1,r-1)*n/r:1,sum=a=>a.reduce((x,y)=>x+y,0),tri=n=>n*(n+1)/2;
const T=(k,l,m)=>{let s=[0];for(let j=0;j<=k-m;j++)s=add(s,sh(G(m+j-1,j),j*(l-m+1)));return sh(mul(G(l,m),s),m)};
const HJ=(k,l,s)=>{let r=[0];for(let a=0;a<s;a++)r=add(r,sh(mul(G(k,a),G(l,k-a)),a*(a+l-k)));return r};
const HL=(n,d)=>{let r=[0];for(let a=0;a<=d;a++)r=add(r,sh(G(n,a),tri(a)));return r},TL=(n,m)=>{let r=[0];for(let j=0;j<=n-m;j++)r=add(r,sh(G(m+j,m),tri(j)));return sh(r,m)};
{ // closed formulas
 let a=1,b=1,c=1,d=1,e=1,f=1;for(let l=1;l<=7;l++)for(let k=1;k<=l;k++){let tot=[1];for(let m=k;m>=1;m--){const t=T(k,l,m);let rest=HJ(k,l,k-m+1);for(let i=m+1;i<=k;i++)rest=add(rest,T(k,l,i),-1);a&=eq(t,sh(rest,m));tot=add(tot,t);c&=sum(t)===bin(k,m)*bin(l,m);const z=tr(t);d&=z.length-1===k*l-m*(m-1)&&z[z.length-1]===1&&z[m]===1&&!z.slice(0,m).some(x=>x)}b&=eq(tot,G(k+l,k));for(let s=1;s<=k;s++){let cnt=0;const pr=[];for(let n=0;n<=k*l;n++)pr[n]=parts(n,l,k).filter(x=>(x[s-1]||0)<=s+l-k-1).length;e&=eq(pr,HJ(k,l,s))}}
 ok('ordinary recursion (6.11), l<=7',a);ok('ordinary total (6.12)',b);ok('dimension binom(k,m)binom(l,m)',c);ok('top degree N-m(m-1), end coefficients 1',d);ok('(5.4): R/J_s series counts partitions with lambda_{d+1}<=e',e);
 a=b=c=d=e=1;for(let n=1;n<=10;n++){let full=[1];for(let i=1;i<=n;i++)full=mul(full,add([1],sh([1],i)));let tot=[1];const odd=[];for(let m=1;m<=n;m+=2)odd.push(m);for(const m of odd){let r=HL(n,n-m);for(const i of odd)if(i>m)r=add(r,TL(n,i),-1);a&=eq(TL(n,m),sh(r,m));tot=add(tot,TL(n,m));c&=sum(TL(n,m))===bin(n+1,m+1);const z=tr(TL(n,m));d&=z.length-1===tri(n)-m*(m-1)/2&&z[z.length-1]===1}b&=eq(tot,full);for(let q=2;q<=n;q++)e&=eq(add(HL(n,q),HL(n,q-2),-1),sh(G(n+1,q),q*(q-1)/2))}
 ok('Lagrangian recursion (11.6), n<=10',a);ok('Lagrangian total (11.7)',b);ok('Lagrangian dimensions binom(n+1,m+1)',c);ok('Lagrangian top degree',d);ok('(10.10)',e);
 ok('Gr(3,7): dims 1,13,31,35 and last step',sum(T(3,4,1))===12&&sum(T(3,4,2))===18&&eq(T(3,4,3),sh([1,1,1,1],3)));
 ok('Gr(3,6) increments',eq(T(3,3,2),[0,0,1,1,2,2,2,1])&&eq(T(3,3,3),[0,0,0,1])&&eq(T(3,3,1),[0,1,1,1,1,1,1,1,1,1]));
 ok('LG(5) third increment',eq(TL(5,3),[0,0,0,1,1,1,2,2,2,2,2,1,1])&&eq(TL(5,5),[0,0,0,0,0,1]));
}
// the ordinary ring in the Schur basis
const ring=(k,l)=>{const B=[],ix=[];for(let n=0;n<=k*l;n++){B[n]=parts(n,l,k);ix[n]=new Map(B[n].map((p,i)=>[p.join(),i]))}
 const pieri=(p,m)=>{const R=[];const go=(i,left,q)=>{if(i===k){if(!left)R.push(q.filter(x=>x));return}const mx=i?(p[i-1]||0):l;for(let a=p[i]||0;a<=mx&&a-(p[i]||0)<=left;a++)go(i+1,left-a+(p[i]||0),[...q,a])};go(0,m,[]);return R};
 const cache={},H=(v,n,m)=>{if(m<0||n+m>k*l)return null;const o=Array(B[n+m].length).fill(0);v.forEach((c,i)=>{if(c)for(const q of cache[n+'|'+i+'|'+m]||(cache[n+'|'+i+'|'+m]=pieri(B[n][i],m)))o[ix[n+m].get(q.join())]=md(o[ix[n+m].get(q.join())]+c)});return o};
 const hs=L=>{let v=[1],n=0;for(const m of L){v=H(v,n,m);if(!v)return null;n+=m}return v};
 const A=(v,n,r)=>{if(r<0||n+r>k*l)return null;let o=Array(B[n+r].length).fill(0);for(let i=0;i<=r;i++){const w=H(v,n,i);const x=w&&H(w,n+i,r-i);if(x)o=o.map((c,j)=>md(c+x[j]))}return o};
 return{B,ix,H,hs,A}};
const detA=(R,k,l,I)=>{ // determinant with entries a_{I[i][j]} as an element of the ring
 let o=null,N=null;for(const[p,s]of perms(I.length)){let v=[1],n=0;for(let i=0;i<I.length&&v;i++){const r=I[i][p[i]];v=r<0?null:R.A(v,n,r);n+=r}if(v){N=n;o=o||Array(v.length).fill(0);o=o.map((c,j)=>md(c+s*v[j]))}}return[N,o]};
{let a=1,b=1,c=1,g=1;for(const[k,l]of[[1,4],[2,2],[2,3],[2,5],[3,3],[3,4],[4,4]]){const R=ring(k,l);
  let prev=null;for(let m=1;m<=k;m++){let want=[1];for(let i=1;i<=m;i++)want=add(want,T(k,l,i));for(let n=0;n<=k*l;n++){const e=echelon();for(const p of parts(n,m))if(e.rank<R.B[n].length)e.add(R.hs(p));a&=e.rank===(want[n]||0)}}
  if(k*l>12)continue;const L=l-k+1;
  for(let s=1;s<=k;s++){const E=Array.from({length:k*l+1},()=>echelon()),want=HJ(k,l,s);
   for(let n=0;n<=k*l;n++)for(const p of R.B[n])if((p[s-1]||0)>=s+L-1){const[N,v]=detA(R,k,l,Array.from({length:k},(_,i)=>Array.from({length:k},(_,j)=>(p[i]||0)-i+j)));if(v)c&=E[n].add(v);else c=0}
   for(let n=0;n<=k*l;n++)b&=R.B[n].length-E[n].rank===(want[n]||0);
   // the ideal of the maximal minors, closed under multiplication
   const J=Array.from({length:k*l+1},()=>echelon());const sub=(n,r,s0=0)=>r?Array.from({length:n-s0},(_,i)=>i+s0).flatMap(i=>sub(n,r-1,i+1).map(x=>[i,...x])):[[]];
   for(const rows of sub(k,s)){const[N,v]=detA(R,k,l,rows.map(i=>Array.from({length:s},(_,j)=>L+i+j)));if(v&&v.some(x=>x))J[N].add(v)}
   for(let n=0;n<=k*l;n++)for(const[,v]of J[n].R.slice())for(let m=1;m<=k&&n+m<=k*l;m++)J[n+m].add(R.H(v,n,m));
   for(let n=0;n<=k*l;n++)g&=J[n].rank===E[n].rank&&J[n].R.every(([,v])=>!E[n].add(v))}}
 ok('Theorem 1.1: subalgebras computed for (1,4),(2,2),(2,3),(2,5),(3,3),(3,4),(4,4)',a);ok('Theorem 5.2: R/J_s series, kl<=12',b);ok('transformed Schur vectors are independent',c);ok('Jacobian minors generate the span of the b_lambda (Theorem 5.4)',g)}
{ // Lagrangian ring, squarefree basis (bitmask, bit i-1 for e_i)
 let a=1,b=1,c=1,dd=1,kk=1;for(let n=1;n<=6;n++){const N=tri(n),wt=x=>{let s=0;for(let i=0;i<n;i++)if(x>>i&1)s+=i+1;return s},Bs=Array.from({length:N+1},()=>[]);for(let x=0;x<1<<n;x++)Bs[wt(x)].push(x);
  const memo=new Map(),clean=o=>{for(const k of o.keys())if(!o.get(k))o.delete(k);return o},times=(i,x)=>{ // e_i * monomial x
   if(!i)return new Map([[x,1]]);if(i>n)return new Map();const K=i+'|'+x;if(memo.has(K))return memo.get(K);let o=new Map();if(!(x>>(i-1)&1))o.set(x|1<<(i-1),1);else{const y=x^1<<(i-1);for(let r=1;r<=n-i&&r<=i;r++)for(const[z,c]of times(i-r,y))for(const[w,d]of times(i+r,z))o.set(w,md((o.get(w)||0)+(r%2?2:-2)*mu(c,d)%P))}memo.set(K,clean(o));return o};
  const E=(i,v)=>{const o=new Map();for(const[x,c]of v)for(const[w,d]of times(i,x))o.set(w,md((o.get(w)||0)+mu(c,d)));return clean(o)},ad=(p,q,s=1)=>{const o=new Map(p);for(const[x,c]of q)o.set(x,md((o.get(x)||0)+s*c%P));return clean(o)},vec=(v,t)=>Bs[t].map(x=>v.get(x)||0);
  for(let m=0;m<=n;m++){let want=[1];for(let i=1;i<=m;i+=2)want=add(want,TL(n,i));for(let t=0;t<=N;t++){const e=echelon();for(const p of parts(t,m)){if(e.rank===Bs[t].length)break;let v=new Map([[0,1]]);for(const i of p)v=E(i,v);e.add(vec(v,t))}a&=e.rank===(want[t]||0)}}
  // integrals: coefficient of e_1...e_n against Kostka numbers of the staircase
  if(n<=4){const kos=(sh,al)=>{const m=new Map([['',1]]);let cur=new Map([[Array(n).fill(0).join(),1]]);for(const h of al){const nx=new Map();for(const[k,c]of cur){const p=k.split(',').map(Number),go=(i,l,q)=>{if(i===n){if(!l)nx.set(q.join(),(nx.get(q.join())||0)+c);return}for(let z=p[i];z<=Math.min(sh[i],i?p[i-1]:99)&&z-p[i]<=l;z++)go(i+1,l-z+p[i],[...q,z])};go(0,h,[])}cur=nx}return cur.get(sh.join())||0};
   for(const p of parts(N,n)){let v=new Map([[0,1]]);for(const i of p)v=E(i,v);kk&=(v.get((1<<n)-1)||0)===kos(Array.from({length:n},(_,i)=>n-i),p)}}
  if(n>5)continue;
  const qf=r=>{let f=v=>{let o=new Map();for(let i=0;i<=r;i++)if(i<=n&&r-i<=n)o=ad(o,E(i,E(r-i,v)));return o};return f}; // theta(q_r)=[z^r]E^2
  const Qab=(x,y,v)=>{if(x===y)return new Map();if(x<y){return ad(new Map(),Qab(y,x,v),-1)}let o=qf(x)(qf(y)(v));for(let j=1;j<=y;j++)o=ad(o,qf(x+j)(qf(y-j)(v)),j%2?-2:2);return o};
  const Pf=(L,v)=>{if(!L.length)return v;let o=new Map();for(let j=1;j<L.length;j++)o=ad(o,Pf(L.filter((_,i)=>i&&i!==j),Qab(L[0],L[j],v)),j%2?1:-1);return o};
  const strict=(t,mx)=>parts(t,mx).filter(p=>new Set(p).size===p.length),Z=p=>Pf(p.length%2?[...p,0]:p,new Map([[0,1]]));
  if(n===3){const z=Z([2,1]);let w=E(1,E(1,E(1,new Map([[0,2]]))));w=ad(w,E(3,new Map([[0,4]])),-1);ok('Z_(2,1)=2e1^3-4e3 in R_3',!ad(z,w,-1).size)}
  for(let d=0;d<=n;d++){const S=Array.from({length:N+1},()=>echelon()),want=HL(n,d);for(let t=0;t<=N;t++)for(const p of strict(t,n))if(p.length>d)b&=S[t].add(vec(Z(p),t));for(let t=0;t<=N;t++)b&=Bs[t].length-S[t].rank===(want[t]||0);
   for(let t=0;t<=N;t++)for(const[,v]of S[t].R.slice())for(let i=1;i<=n&&t+i<=N;i+=2)c&=!S[t+i].add(vec(E(i,new Map(Bs[t].map((x,j)=>[x,v[j]]).filter(x=>x[1]))),t+i));
   if(n<=4)for(let t=0;t<=N;t++)for(const p of strict(t,2*n))if(p.length>d)dd&=!S[t].add(vec(Z(p),t))}}
 ok('Theorem 1.3: Lagrangian subalgebras computed, n<=6',a);ok('Z_lambda independent and count (8.8), (10.9), n<=5',b);ok('their span is an ideal',c);ok('strict partitions with larger parts give nothing new, n<=4',dd);ok('Lagrangian integrals = Kostka numbers of the staircase, n<=4',kk)}
// power series modulo z^22 with values in the prime field
const Zn=22,sm=(a,b)=>{const c=Array(Zn).fill(0);for(let i=0;i<Zn;i++)if(a[i])for(let j=0;i+j<Zn;j++)c[i+j]=(c[i+j]+a[i]*b[j])%P;return c},si=a=>{const c=[1];for(let n=1;n<Zn;n++){let s=0;for(let i=1;i<=n;i++)s=(s+mu(a[i]||0,c[n-i]))%P;c[n]=md(-s)}return c},sr=a=>{const c=[1],h=iv(2);for(let n=1;n<Zn;n++){let s=a[n]||0;for(let i=1;i<n;i++)s=md(s-mu(c[i],c[n-i]));c[n]=mu(s,h)}return c},zd=a=>a.map((x,i)=>mu(x,i)),lin=(R,s)=>{let g=[1,...Array(Zn-1).fill(0)];for(const x of R)g=sm(g,[1,md(s*x),...Array(Zn-2).fill(0)]);return g};
{let a=1,b=1;for(let d=1;d<=4;d++)for(let e=1;e<=4;e++)for(let m=1;m<=4;m++){const x=Array.from({length:d},rnd),y=Array.from({length:e},rnd),g=lin(x,-1),B=lin(y,-1),D=si(sr(sm(g,B))),U=sm(sm(zd(g),D),si(g)),V=sm(sm(zd(B),D),si(B)),h=d+e;
  const u=[],v=[],w=[],E0=i=>Array.from({length:h},(_,j)=>+(j===i)),comb=(t,f,r,W)=>{const o=Array(h).fill(0);for(let i=1;i<=f&&t-i>=1;i++)for(let j=0;j<h;j++)o[j]=md(o[j]-mu(r[i],W[0][t-i][j])+mu(mu(i,r[i]),w[t-i][j]));return o};
  for(let t=1;t<=h;t++){u[t]=t<=d?E0(t-1):comb(t,d,g,[u]);v[t]=t<=e?E0(d+t-1):comb(t,e,B,[v]);const c=iv(md(-2*(m+t)));w[t]=u[t].map((q,j)=>mu(q+v[t][j],c))}
  const J=[...Array.from({length:d},(_,i)=>U[m+1+i]),...Array.from({length:e},(_,i)=>V[m+1+i])];for(let t=1;t<=h;t++)a&=w[t].reduce((s,c,j)=>(s+mu(c,J[j]))%P,0)===D[m+t];
  let rho=1;for(const p of x)for(const q of y)rho=mu(rho,md(p-q));let c=pw(2,h);for(let t=1;t<=h;t++)c=mu(c,m+t);const dt=mu(det(w.slice(1)),c);b&=dt===rho||dt===md(-rho)}
 ok('(4.6) f=Mj, d,e,m<=4',a);ok('(4.7) det M = +-rho/(2^h prod(m+t))',b);
 a=b=1;let hz=1;for(let d=1;d<=6;d++){const x=Array.from({length:d},rnd),g=lin(x,1),gm=lin(x,-1),D=si(sr(sm(g,gm))),U=sm(sm(zd(g),D),si(g));let rho=1;for(let i=0;i<d;i++)for(let j=0;j<i;j++)rho=mu(rho,x[i]+x[j]);const gg=i=>i<0||i>d?0:g[i];
  if(d>1)hz&=det(Array.from({length:d-1},(_,i)=>Array.from({length:d-1},(_,j)=>gg(d+i+1-2*(j+1)))))===rho;
  for(let M=1;M<=6;M++){const ev=M%2===0,E0=i=>Array.from({length:d},(_,j)=>+(j===i)),u=[],v=[],last=ev?2*d-2:2*d-1,set=t=>{v[t]=(ev?t%2===0:t%2===1)?u[t].map(c=>mu(c,iv(md(-(M+t))))):Array(d).fill(0)};
   for(let t=1;t<=Math.max(d,last);t++){if(t<=d)u[t]=E0(t-1);else{u[t]=Array(d).fill(0);for(let i=1;i<=d&&t-i>=1;i++)for(let j=0;j<d;j++)u[t][j]=md(u[t][j]-mu(g[i],u[t-i][j])+mu(mu(i,g[i]),v[t-i][j]))}set(t)}
   const rows=[];if(ev){for(let t=2;t<=2*d-2;t+=2)rows.push([v[t],D[M+t]]);const r=u[d].slice();for(let i=1;i<d;i++)for(let j=0;j<d;j++)r[j]=md(r[j]+mu(g[i],u[d-i][j])-mu(mu(i,g[i]),v[d-i][j]));rows.push([r.map(c=>mu(c,iv(M+d))),mu(g[d],D[M])])}else for(let t=1;t<=2*d-1;t+=2)rows.push([v[t],D[M+t]]);
   for(const[r,f]of rows)a&=r.reduce((s,c,j)=>(s+mu(c,U[M+1+j]))%P,0)===f;let c=1,sg;if(ev){c=M+d;for(let j=1;j<d;j++)c=mu(c,M+2*j);sg=(d-1)*(d-2)/2}else{for(let j=1;j<=d;j++)c=mu(c,M+2*j-1);sg=d*(d+1)/2}
   b&=mu(det(rows.map(r=>r[0])),c)===(sg%2?md(-rho):rho)}}
 ok('Lemma 9.1 Hurwitz determinant, d<=6',hz);ok('(9.14),(9.16) transition, d<=6, M<=6',a);ok('(9.15),(9.17) determinants with sign',b);
 // examples with one or two coefficients
 const g=rnd(),B=rnd(),G1=[1,g,...Array(Zn-2).fill(0)],B1=[1,B,...Array(Zn-2).fill(0)],D=si(sr(sm(G1,B1))),U=sm(sm(zd(G1),D),si(G1)),V=sm(sm(zd(B1),D),si(B1)),q=(...L)=>md(L.reduce((s,[c,i,j])=>s+md(c)*mu(pw(g,i),pw(B,j))%P,0));
 ok('Example 7.7: D2,D3,U2,V2',D[2]===mu(q([3,2,0],[2,1,1],[3,0,2]),iv(8))&&D[3]===mu(q([-5,3,0],[-3,2,1],[-3,1,2],[-5,0,3]),iv(16))&&U[2]===mu(q([-3,2,0],[-1,1,1]),iv(2))&&V[2]===mu(q([-1,1,1],[-3,0,2]),iv(2)));
 ok('Example 7.7: rows of the matrix',D[2]===md(-mu(U[2]+V[2],iv(4)))&&D[3]===mu(md(mu(md(5*g+B),U[2])+mu(md(g+5*B),V[2])),iv(24)));
 ok('Example 5.8: 8U3/3 and 8V3/3',mu(U[3],fr(8,3))===q([5,3,0],[2,2,1],[1,1,2])&&mu(V[3],fr(8,3))===q([1,2,1],[2,1,2],[5,0,3]));
 const G2=[1,g,B,...Array(Zn-3).fill(0)],Gm=[1,md(-g),B,...Array(Zn-3).fill(0)],E=si(sr(sm(G2,Gm))),W=sm(sm(zd(G2),E),si(G2));
 ok('D2,D4,g2D2 for d=2',E[2]===q([fr(1,2),2,0],[-1,0,1])&&E[4]===q([fr(3,8),4,0],[fr(-3,2),2,1],[1,0,2]));
 ok('Appendix D: U3,U4',W[3]===q([fr(3,2),3,0],[-4,1,1])&&W[4]===q([fr(-3,2),4,0],[6,2,1],[-4,0,2]));
 ok('Example 10.4: transition matrix',E[4]===md(-mu(W[4],iv(4)))&&mu(B,E[2])===mu(md(mu(g,W[3])+W[4]),iv(4)));}
{ // weight-graded quotient dimensions of small complete intersections, generators as sparse polynomials in two variables
 const mon=(t,w)=>{const o=[];for(let j=0;j*w[1]<=t;j++)if((t-j*w[1])%w[0]===0)o.push([(t-j*w[1])/w[0],j]);return o};
 const quo=(w,gens,top)=>{const r=[];for(let t=0;t<=top;t++){const M=mon(t,w),ix=new Map(M.map((m,i)=>[m.join(),i])),e=echelon();for(const[deg,f]of gens)if(t>=deg)for(const m of mon(t-deg,w)){const v=Array(M.length).fill(0);for(const[c,i,j]of f)v[ix.get([m[0]+i,m[1]+j].join())]=md(c);e.add(v)}r.push(M.length-e.rank)}return r};
 ok('T for Gr(2,4): 1,2,2,1',quo([1,1],[[2,[[3,2,0],[2,1,1],[3,0,2]]],[3,[[5,3,0],[3,2,1],[3,1,2],[5,0,3]]]],5).join()==='1,2,2,1,0,0');
 ok('its colon ring: 1,2,1',quo([1,1],[[2,[[3,2,0],[1,1,1]]],[2,[[1,1,1],[3,0,2]]]],4).join()==='1,2,1,0,0');
 ok('Example 5.8 ring: (1+q+q^2)^2',quo([1,1],[[3,[[5,3,0],[2,2,1],[1,1,2]]],[3,[[1,2,1],[2,1,2],[5,0,3]]]],6).join()==='1,2,3,2,1,0,0');
 ok('Example 10.4 parameter ring has dimension 8',sum(quo([1,2],[[4,[[fr(3,8),4,0],[fr(-3,2),2,1],[1,0,2]]],[4,[[fr(1,2),2,1],[-1,0,2]]]],9))===8&&eq(HL(3,2),[1,1,1,2,1,1]));
 ok('Appendix D rings: 1,1,2,1,1',[[3,8,2],[1,2,1]].every(([a,b,c])=>quo([1,2],[[3,[[a,3,0],[-b,1,1]]],[4,[[1,2,1],[-c,0,2]]]],6).join()==='1,1,2,1,1,0,0'));
 // Example 2.4: W_4 does not contain y(x^2+2y)
 ok('Example 2.4',rank([[1,2,0],[0,0,1],[0,1,2]])===3)}
{ // Appendix D: numbers a+b*sqrt3 as pairs of fractions
 const F=(a,b=1)=>[a,b],q=(x,y)=>[x[0]*y[1]+y[0]*x[1],x[1]*y[1]],m=(x,y)=>[x[0]*y[0],x[1]*y[1]],A=(x,y)=>[q(x[0],y[0]),q(x[1],y[1])],Mm=(x,y)=>[q(m(x[0],y[0]),m(F(3),m(x[1],y[1]))),q(m(x[0],y[1]),m(x[1],y[0]))],z=x=>!x[0][0]&&!x[1][0],c=(a,b)=>[F(a),F(b)];
 const r=[F(3,8),F(1,8)],s=[F(0),F(-1,4)]; // y -> r x^2 + s y; in H: x^3=2xy, x^2y=y^2, x^4=2y^2
 const f1=A(c(3*2,0),A(Mm(c(-8*2,0),r),Mm(c(-8,0),s))); // coefficient of xy in 3x^3-8x y'
 const yy=A(Mm(Mm(r,r),c(2,0)),A(Mm(Mm(r,s),c(2,0)),Mm(s,s))),x2y=A(Mm(r,c(2,0)),s),f2=A(x2y,Mm(c(-2,0),yy));ok('Appendix D: the map kills both relations of C',z(f1)&&z(f2))}
// Section 13
const cnt=(n,a)=>{let s=0;for(let j=0;j<=a+1;j++){const r=n-2*a-j;if(r>=0&&r%3===0){const b=r/3;s+=bin(a+1,j)*(b%2?-1:1)*bin(a+b,a)}}return s};
{let a=1;let h=[[1],[1]];for(let n=2;n<=40;n++){const f=h[n-1],g=h[n-2],o=[];for(let j=0;2*j<=n;j++)o[j]=(f[j]||0)-(g[j]||0)+(g[j-1]||0);h[n]=o}for(let n=0;n<=40;n++)for(let j=0;2*j<=n;j++)a&=h[n][j]===cnt(n,j);ok('(13.5) coefficients c_{n,a}, n<=40',a);
 a=1;let b=1,c=1,e=1;for(let r=2;r<=13;r++){const s=r%2?-1:1,C=(n,j)=>s*cnt(n,j);a&=[1,-2*r,1.5*r*(r-1),r*(r-1)*(3-r)/2].every((v,i)=>v===C(3*r,i))&&[1,-r,-r,r*(r-1)*(r+2)/2].every((v,i)=>v===C(3*r+1,i))&&[0,r+1,-1.5*r*(r+1),r*(r-1)*(r+1)].every((v,i)=>v===C(3*r+2,i));
  const Pr=i=>2*(2*r+1)*C(3*r,i)+r*(3*r+1)*(i?C(3*r,i-1):0)-(5*r+3)*C(3*r+1,i);b&=Pr(0)===-(r+1)&&!Pr(1)&&!Pr(2)&&!Pr(3);
  const eta=f=>r*(r-1)/2*f(1)+(r-1)*f(2)+f(3);c&=!eta(i=>C(3*r,i))&&!eta(i=>i?C(3*r,i-1):0)&&!eta(i=>C(3*r+1,i));const t=Math.floor((3*r+2)/2);e&=r*(r-1)/2-(r-1)*(t-1)+bin(t-1,2)===(r-t)*(r-t+1)/2&&(r-t)*(r-t+1)!==0}
 ok('(13.6),(B.3) coefficient tables',a);ok('(13.7) the certificate P_r',b);ok('the functional eta_r kills the ideal',c);ok('its value on the new vector',e);
 // cores and k-conjugation
 const conj=l=>Array.from({length:l[0]||0},(_,j)=>l.filter(x=>x>j).length),hooks=l=>{const c=conj(l);return l.map((r,i)=>Array.from({length:r},(_,j)=>r-j+c[j]-i-1))},small=(l,k)=>hooks(l).map(r=>r.filter(h=>h<=k).length);
 const core=(p,k)=>{let c=[];for(let i=p.length-1;i>=0;i--){let a=c[0]||0;for(a=Math.max(a,p[i]);;a++){const t=[a,...c],h=hooks(t)[0];if(h.filter(x=>x<=k).length===p[i]&&!h.includes(k+1))break}c=[a,...c]}return c},kc=(p,k)=>small(conj(core(p,k)),k);
 a=1;b=1;let inv=1;for(let k=2;k<=8;k++)for(let N=0;N<=2*k;N++){const S=parts(N,2).filter(p=>{const q=kc(p,k);return q.length<=2&&(q[0]||0)<=k}).map(p=>p.join()).sort(),d=N-k,W=[];if(d<=0)for(let i=0;2*i<=N;i++)W.push(i);else{W.push(0);for(let i=d+1;2*i<=N;i++)W.push(i)}a&=S.join('|')===W.map(i=>[...Array(i).fill(2),...Array(N-2*i).fill(1)].join()).sort().join('|');if(N<=8)for(const p of parts(N,k))inv&=kc(kc(p,k),k).join()===p.join()&&sum(kc(p,k))===N}
 ok('Lemma 13.1, (13.8): index sets from cores, k<=8',a);ok('k-conjugation is an involution, sizes <=8',inv);
 // ranks of both families in every weight
 const fail=[];let cod=1,crit=1,same=1;for(let k=2;k<=20;k++){const H1=h[k+1],H2=h[k+2];for(let N=0;N<=2*k;N++){const t=Math.floor(N/2),d=N-k,I=echelon();for(let j=0;2*j<=N-k-1;j++)I.add([...Array(j).fill(0),...H1,...Array(t+1).fill(0)].slice(0,t+1).map(md));for(let j=0;2*j<=N-k-2;j++)I.add([...Array(j).fill(0),...H2,...Array(t+1).fill(0)].slice(0,t+1).map(md));
   const dim=t+1-I.rank,idx=d<=0?Array.from({length:t+1},(_,i)=>i):[0,...Array.from({length:Math.max(0,t-d)},(_,i)=>d+1+i)],r=[0,1].map(f=>{const e=echelon();I.R.forEach(([,v])=>e.add(v));const b0=e.rank;for(const i of idx){const v=Array(t+1).fill(0);if(!f||!i)v[i]=1;else for(let j=i;j<=t;j++)v[j]=md(((j-i)%2?-1:1)*bin(t-i,j-i));e.add(v)}return e.rank-b0});
   same&=r[0]===r[1];cod&=idx.length===dim&&dim-r[0]<=1;if(r[0]<dim)fail.push([k,N]);if(d>0){const M=Array.from({length:d},(_,i)=>{const o=[];for(let j=0;2*j<=d-1;j++)o.push(i+1-j<0?0:cnt(k+1,i+1-j));for(let j=0;2*j<=d-2;j++)o.push(i+1-j<0?0:cnt(k+2,i+1-j));return o});crit&=d-rank(M)===dim-r[0]}}}
 console.log('     failures (k,N) for k<=20:',fail.map(x=>x.join()).join(' '));ok('both families have the same rank',same);ok('codimension at most one (13.5)',cod);ok('(13.6) criterion d - rank M',crit);
 ok('failures at excess 3 exactly for k=2 mod 3; none at even excess, 1, 5',fail.every(([k,N])=>(N-k)%2&&N-k!==1&&N-k!==5)&&Array.from({length:18},(_,i)=>i+3).every(k=>fail.some(f=>f[0]===k&&f[1]===k+3)===(k%3===2)));
 ok('six highest weights: only (5,8),(8,11)',fail.filter(([k,N])=>N>=2*k-5).map(x=>x.join()).join(' ')==='5,8 8,11');
 // excess three and five determinants
 a=1;b=1;let tested=0;const M5=(k,d)=>Array.from({length:d},(_,i)=>{const o=[];for(let j=0;2*j<=d-1;j++)o.push(i+1-j<0?0:cnt(k+1,i+1-j));for(let j=0;2*j<=d-2;j++)o.push(i+1-j<0?0:cnt(k+2,i+1-j));return o}),idet=M=>{const n=M.length;if(n===1)return BigInt(M[0][0]);return perms(n).reduce((s,[p,g])=>s+BigInt(g)*p.reduce((x,j,i)=>x*BigInt(M[i][j]),1n),0n)};
 for(let r=1;r<=13;r++){const s=r%2?-1n:1n,f=[r*r*(r+1)**2*(3*r+2)/4,r*(r+1)**3*(3*r+4)/4,0];for(let c=0;c<3;c++)a&=s*idet(M5(3*r+c,3))===BigInt(f[c]);const R=BigInt(r),g=[-(R**3n)*(R-1n)*(R+1n)**3n*(R+2n)*(3n*R+2n)*(3n*R+4n)*(3n*R+5n)/5760n,R*R*(R-1n)*(R+1n)**4n*(R+2n)**2n*(3n*R+4n)*(3n*R+5n)/1920n,R*R*(R+1n)**3n*(R+2n)**3n*(3n*R+4n)*(3n*R+5n)*(3n*R+7n)/2880n];for(let c=0;c<3;c++)if(3*r+c>=5){tested++;b&=s*idet(M5(3*r+c,5))===g[c]}}
 ok('excess three determinants',a);ok('(B.4) excess five determinants, r<=13',b&&tested===37);ok('smallest widths 42,-132,297',-idet(M5(5,5))===42n&&idet(M5(6,5))===-132n&&idet(M5(7,5))===297n);
 // Catalan moments
 const Ca=b=>bin(2*b,b)/(b+1),gam=(k,b)=>{let s=0;for(let i=0;i<=b;i++)s+=(i%2?-1:1)*bin(b,i)*Ca(k-i);return s},Rm=(s,j)=>{let v=0;for(let i=0;i<=j;i++)v+=((j-i)%2?-1:1)*bin(j,i)*Ca(i+s);return v};
 a=1;for(let s=0;s<2;s++)for(let j=1;j<14;j++)a&=(j+2+s)*Rm(s,j+1)===(2*j+3*s)*Rm(s,j)+3*j*Rm(s,j-1);ok('(B.5) Pearson recurrence',a);
 a=1;for(let s=0;s<2;s++)for(let m=2;m<=12;m+=2){const k=m+1+s,K=Ca(k)*gam(k,m+1)-(Ca(k)-Ca(k-1))*gam(k,m),S=3*Rm(s,m-1)-Rm(s,m);a&=gam(k,m)===Rm(s,m)+Rm(s,m+1)&&gam(k,m+1)===Rm(s,m+1)&&K*(m+2+s)===m*Ca(m+s)*S}ok('order two: (B.6)',a);ok('S_0(2)=-1, S_0(4)=0',3*Rm(0,1)-Rm(0,2)===-1&&3*Rm(0,3)-Rm(0,4)===0);
 a=b=1;for(let s=0;s<2;s++)for(let m=2;m<=8;m+=2){const k=m+3+s,K=idet([0,m,m+1].map(x=>[0,1,2].map(j=>gam(k,x+j)))),q=m+1+s,L=idet([[Ca(q),Ca(q+1)-Ca(q),Ca(q+2)-2*Ca(q+1)+Ca(q)],[0,1,2].map(j=>Rm(s,m+j)),[1,2,3].map(j=>Rm(s,m+j))]);a&=K===L;const x=BigInt(Rm(s,m-1)),y=BigInt(Rm(s,m)),z=BigInt(m),Q=s?9n*z*(2n*z+7n)*x*x+6n*(2n*z*z+9n*z+6n)*x*y-(6n*z*z+37n*z+60n)*y*y:9n*z*(3n*z+7n)*x*x+3n*(6n*z*z+13n*z-6n)*x*y-(9n*z*z+38n*z+48n)*y*y;const den=s?(z+3n)**2n*(z+4n)**2n*(z+5n):(z+2n)**2n*(z+3n)**2n*(z+4n);b&=K*den===(s?3n:2n)*z*(z+1n)*Q*BigInt(Ca(q))}
 ok('order three: (B.7)',a);ok('Q_0 and Q_1',b);ok('t=4/9 for sigma=1, m=4',Rm(1,3)*9===Rm(1,4)*4);
 a=1;for(let m=2;m<40;m+=2){const x=9*m*(3*m+7),y=3*(6*m*m+13*m-6),z=-(9*m*m+38*m+48),X=9*m*(2*m+7),Y=6*(2*m*m+9*m+6),Z=-(6*m*m+37*m+60);a&=y*y-4*x*z===81*(m+2)**2*(16*m*m+32*m+1)&&Y*Y-4*X*Z===144*(m+3)**2*(4*m*m+14*m+1)&&(4*m+3)**2<16*m*m+32*m+1&&16*m*m+32*m+1<(4*m+4)**2&&(m<6||((2*m+3)**2<4*m*m+14*m+1&&4*m*m+14*m+1<(2*m+4)**2))}ok('discriminants between squares',a);
 // the first counterexample in Schur coordinates
 const R=ring(2,5),v=(...L)=>R.hs(L);ok('Appendix B.1: h1^8=28,14; h2^4=6,3; h2h1^6=19,9',R.B[8].map(x=>x.join('')).join()==='53,44'&&v(1,1,1,1,1,1,1,1).join()==='28,14'&&v(2,2,2,2).join()==='6,3'&&v(2,1,1,1,1,1,1).join()==='19,9');
 a=1;for(let k=1;k<=7;k++)for(let i=0;i<=k;i++){let n=parts(0),c=new Map([['0,0',1]]);for(let s=0;s<2*k-2*i;s++){const o=new Map();for(const[q,w]of c){const[x,y]=q.split(',').map(Number);if(x<k-i)o.set(x+1+','+y,(o.get(x+1+','+y)||0)+w);if(y<x)o.set(x+','+(y+1),(o.get(x+','+(y+1))||0)+w)}c=o}a&=[...c.values()][0]===Ca(k-i)}ok('two-row tableaux are counted by Catalan numbers',a)}
console.log(bad?bad+' FAILED':'all passed');
