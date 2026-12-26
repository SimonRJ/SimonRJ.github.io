// Checks for the reader of OPAC-030 (Graham Hawkes, "The q,t-symmetry of Macdonald polynomials via a bijection on fillings", arXiv 2612.15646v1, CC BY 4.0).
// node research/tools/originals/checks/opac-030.js
// A letter is a number: 3 is the letter 3, -3 is 3 with a bar. Row 0 is the bottom row, the longest one.
const sum=a=>a.reduce((x,y)=>x+y,0),J=JSON.stringify,parts=(n,m=n)=>{if(!n)return[[]];const o=[];for(let a=Math.min(n,m);a;a--)for(const r of parts(n-a,a))o.push([a,...r]);return o};
const conj=l=>l.length?Array.from({length:l[0]},(_,j)=>l.filter(a=>a>j).length):[];
const cells=m=>{const o=[];for(let r=m.length-1;r>=0;r--)for(let c=0;c<m[r];c++)o.push([r,c]);return o};
const attack=(u,v)=>u[0]===v[0]?u[1]<v[1]:u[0]===v[0]+1&&u[1]>v[1]; // u earlier in reading order
const geo={},G=m=>{const k=m.join();if(geo[k])return geo[k];const C=cells(m),h=conj(m),at=(r,c)=>C.findIndex(x=>x[0]===r&&x[1]===c);const A=[];C.forEach((u,i)=>C.forEach((v,j)=>{if(j>i&&attack(u,v))A.push([i,j])}));return geo[k]={C,A,below:C.map(([r,c])=>r?at(r-1,c):-1),above:C.map(([r,c])=>at(r+1,c)),arm:C.map(([r,c])=>m[r]-c-1),leg:C.map(([r,c])=>h[c]-r-1)}};
// gt(i,j), i before j in reading order: is the entry of i larger in the standardization?
const stat=(m,gt)=>{const g=G(m);let inv=0,maj=0;for(const[i,j]of g.A)if(gt(i,j))inv++;const D=[];g.C.forEach((_,i)=>{const b=g.below[i];if(b>=0&&gt(i,b)){D.push(i);inv-=g.arm[i];maj+=g.leg[i]+1}});return{inv,maj,D}};
const gtW=(w,ord)=>(i,j)=>{const a=ord.indexOf(w[i]),b=ord.indexOf(w[j]);return a>b||(a===b&&w[i]<0)};
const st=(m,w,ord)=>stat(m,gtW(w,ord));
const words=c=>{const K=c.map(x=>[...x]),n=sum(K.map(x=>x[1])),o=[],w=[];const go=()=>{if(w.length===n){o.push([...w]);return}for(const k of K)if(k[1]){k[1]--;w.push(k[0]);go();w.pop();k[1]++}};go();return o};
// Claim 2: pair the bottoms of the blocks with the tops
const blocks=(m,T)=>{const g=G(m),o=[];g.C.forEach((_,i)=>{if(!T(i)||(g.above[i]>=0&&T(g.above[i])))return;const b=[i];for(let j=g.below[i];j>=0&&T(j);j=g.below[j])b.push(j);o.push(b)});return o};
const pairing=(m,B)=>{const g=G(m),E=[];B.forEach((b,k)=>{const[r,c]=g.C[b[0]],[s,d]=g.C[b.at(-1)];E.push({k,red:1,line:r+1,c},{k,red:0,line:s,c:d})});E.sort((x,y)=>y.line-x.line||x.c-y.c);const to=[];E.forEach((e,i)=>{if(e.red)return;let n=0;for(let q=0;q<E.length;q++){const z=E[(i+q)%E.length];n+=z.red?-1:1;if(!n){to[e.k]=z.k;break}}});return{to,E}};
const alpha=(m,w,a,b,back)=>{const B=blocks(m,i=>w[i]===a||w[i]===-b),{to}=pairing(m,B),v=[...w];B.forEach((x,k)=>{const y=B[to[k]];if(!back){for(let i=1;i<x.length;i++)v[x[i]]=w[x[i-1]];v[y[0]]=w[x.at(-1)]}else{for(let i=1;i<x.length;i++)v[x[i-1]]=w[x[i]];v[x.at(-1)]=w[y[0]]}});return v};
// Claim 1: subscripts, sub[i] belongs to the i-th cell that carries the letter a
const gtSub=(w,sub,ord,a)=>(i,j)=>{const p=ord.indexOf(w[i]),q=ord.indexOf(w[j]);if(p!==q)return p>q;if(w[i]!==a)return w[i]<0;return sub[i]!==sub[j]?sub[i]>sub[j]:a>0};
const zetaInv=(m,w,s,a)=>{const pos=w.map((x,i)=>x===a?i:-1).filter(i=>i>=0);const T=[...pos].sort((i,j)=>s[i]-s[j]||(a>0?j-i:i-j));for(let q=1;q<T.length;q++){const wrong=a>0?T[q]<T[q-1]:T[q]>T[q-1];if(!wrong)continue;const d=s[T[q]]>s[T[q-1]]?-1:1,v=[...s];for(let r=q;r<T.length;r++)v[T[r]]+=d;return v}return null};
// Claims 6 and 7
const iota=(m,w)=>{const g=G(m);const A=[...new Set(w.map(Math.abs))].sort((x,y)=>x-y).find(a=>w.some((x,i)=>Math.abs(x)===a&&g.C[i][0]>=a));if(!A)return null;const i=w.findIndex(x=>Math.abs(x)===A),v=[...w];v[i]=-v[i];return v};
const iotaS=(m,w)=>{const g=G(m),P=g.A.filter(([i,j])=>Math.abs(w[i])===Math.abs(w[j]));if(!P.length)return null;const a=Math.min(...P.map(([i])=>Math.abs(w[i]))),Q=P.filter(([i])=>Math.abs(w[i])===a),v=Math.max(...Q.map(p=>p[1])),u=Math.max(...Q.filter(p=>p[1]===v).map(p=>p[0])),x=[...w];x[u]=-x[u];return x};
const leq=(r,e)=>{let a=0,b=0;for(let i=0;i<Math.max(r.length,e.length);i++){a+=r[i]||0;b+=e[i]||0;if(a>b)return false}return true};
// Claim 10
const comps=n=>{if(n<0)return[];if(!n)return[[]];const o=[];for(let a=1;a<=n;a++)for(const r of comps(n-a))o.push([a,...r]);return o};
const perms=a=>a.length?a.flatMap((x,i)=>perms([...a.slice(0,i),...a.slice(i+1)]).map(p=>[x,...p])):[[]];
const sgn=p=>{let s=1;p.forEach((x,i)=>p.forEach((y,j)=>{if(i<j&&x>y)s=-s}));return s};
const lists=(l,nu)=>{const o=[];for(const p of perms(l.map((_,i)=>i+1))){let L=[[]];p.forEach((x,i)=>{const c=comps(l[x-1]-x+i+1);L=L.flatMap(y=>c.map(z=>[...y,z]))});for(const A of L)if(J(A.flat().sort((x,y)=>y-x))===J(nu))o.push({p,A})}return o};
const xi=A=>A.map((c,i)=>{let s=-(i+1);return[s,...c.map(x=>s+=x)]});
const flip10=({p,A})=>{const X=xi(A);let best=null;for(let i=0;i<A.length;i++)for(let j=i+1;j<A.length;j++)for(const v of X[i])if(X[j].includes(v)&&(!best||v<best[0]))best=[v,i,j];if(!best)return null;const[v,i,j]=best,g=X[i].indexOf(v),h=X[j].indexOf(v),B=A.map(c=>[...c]);B[i]=[...A[i].slice(0,g),...A[j].slice(h)];B[j]=[...A[j].slice(0,h),...A[i].slice(g)];const q=[...p];[q[i],q[j]]=[q[j],q[i]];return{p:q,A:B}};
module.exports={sum,J,parts,conj,G,st,stat,words,blocks,pairing,alpha,iota,iotaS,leq,lists,xi,flip10,sgn,zetaInv,gtSub};
if(require.main!==module)return;
let bad=0;const ok=(name,x,more='')=>{if(!x)bad++;console.log(x?'ok  ':'FAIL',name,more)};
const upto=n=>Array.from({length:n},(_,i)=>parts(i+1)).flat();
const dist=(m,c,ord,sw)=>{const T={};for(const w of words(c)){const s=st(m,w,ord),k=sw?s.maj+','+s.inv:s.inv+','+s.maj;T[k]=(T[k]||0)+1}return J(Object.entries(T).sort())};
{let g=1,n=0;for(const m of upto(5))for(const nu of parts(sum(m)))for(let bar=0;bar<1<<nu.length;bar++){const c=nu.map((x,i)=>[bar>>i&1?-(i+1):i+1,x]);const ord=[1,-1,2,-2,3,-3,4,-4,5,-5];n++;if(dist(m,c,ord,0)!==dist(conj(m),c,ord,1))g=0}
 for(const nu of parts(6))for(const m of parts(6)){n++;const c=nu.map((x,i)=>[i+1,x]);if(dist(m,c,[1,2,3,4,5,6],0)!==dist(conj(m),c,[1,2,3,4,5,6],1))g=0}ok('Theorem: exchange of inv and maj, sizes up to 6',g,n+' cases')}
{let g=1,n=0;for(const m of upto(5))for(const a of [1,-1])for(let k=1;k<=sum(m);k++)for(const w of words([[a,k],[a>0?-2:2,sum(m)-k]])){const ord=[2,-2,3,a],pos=w.map((x,i)=>x===a?i:-1).filter(i=>i>=0),base=st(m,w,ord);
  const go=(q,s)=>{if(q===k){const mx=Math.max(...pos.map(i=>s[i]));if(new Set(pos.map(i=>s[i])).size!==mx)return;n++;const v=zetaInv(m,w,s,a);if(!v){const z=stat(m,gtSub(w,s,ord,a));if(mx!==k||z.inv!==base.inv||z.maj!==base.maj)g=0;return}const s1=stat(m,gtSub(w,s,ord,a)),s2=stat(m,gtSub(w,v,ord,a)),m2=Math.max(...pos.map(i=>v[i]));if(s1.inv!==s2.inv||s1.maj!==s2.maj||Math.abs(m2-mx)!==1||J(zetaInv(m,w,v,a))!==J(s))g=0;return}for(let x=1;x<=k;x++){s[pos[q]]=x;go(q+1,[...s])}};go(0,w.map(()=>0))}ok('Claim 1: subscripts and their involution, up to 5 cells',g,n+' expansions')}
{let g=1,n=0;for(const m of upto(7)){const N=sum(m);for(let k=0;k<3**N;k++){const w=[];let x=k;for(let i=0;i<N;i++){w.push([5,1,-2][x%3]);x=x/3|0}if(N===7&&k%5)continue;n++;const v=alpha(m,w,1,2,0),s=st(m,w,[1,-2,5]),t=st(m,v,[-2,1,5]);if(s.inv!==t.inv||s.maj!==t.maj||J(s.D)!==J(t.D)||J(alpha(m,v,1,2,1))!==J(w))g=0}}ok('Claim 2: the map alpha, up to 7 cells',g,n+' fillings')}
{let g=1,n=0;for(const m of upto(6)){const N=sum(m);for(let k=0;k<3**N;k++){const w=[];let x=k;for(let i=0;i<N;i++){w.push([5,1,-2][x%3]);x=x/3|0}const P=w.map((x,i)=>x===1||x===-2?i:-1).filter(i=>i>=0);if(!P.length)continue;n++;for(const [i,ord] of [[P.at(-1),[1,-2,5]],[P[0],[-2,1,5]]]){const v=[...w];v[i]=v[i]===1?-2:1;const f=gtW(w,ord),h=gtW(v,ord);for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)if(f(a,b)!==h(a,b))g=0}}}ok('Claim 3: standardization stays, up to 6 cells',g,n+' fillings')}
{let g=1,n=0;for(const m of upto(6)){const N=sum(m);for(let r=0;r<=N;r++){n++;if(dist(m,[[1,r],[2,N-r]],[1,2],0)!==dist(m,[[1,r],[2,N-r]],[2,1],0))g=0;if(r&&r<N&&dist(m,[[1,r],[-2,N-r]],[1,-2],0)!==dist(m,[[1,r],[-2,N-r]],[-2,1],0))g=0}}ok('Claim 4: exchange two neighbours without bars',g,n+' contents')}
{let g=1,n=0;for(const m of upto(5)){const h=G(m),Ni=h.A.length-sum(h.C.map((c,i)=>c[0]?h.arm[i]:0)),Nm=sum(h.C.map((c,i)=>c[0]?h.leg[i]+1:0)),N=sum(m);for(let k=0;k<4**N;k++){const w=[];let x=k;for(let i=0;i<N;i++){w.push([1,-1,2,-2][x%4]);x=x>>2}n++;const s=st(m,w,[1,-1,2,-2]),t=st(m,w.map(x=>-x),[2,-2,1,-1]);if(t.inv!==Ni-s.inv||t.maj!==Nm-s.maj)g=0}
  const O=[[1,-1,2,-2],[2,1,-1,-2],[-2,-1,2,1]];for(const c of [[2,1,1],[1,1,1,1],[1,2,1,1],[3,0,1,1]])if(sum(c)===N){const L=c.map((x,i)=>[[1,-1,2,-2][i],x]);if(new Set(O.map(o=>dist(m,L,o,0))).size>1)g=0}}ok('Claim 5: reversing the alphabet, and any order',g,n+' fillings')}
{let g=1,n=0,q=0;const o6=[1,2,3,4,5,-5,-4,-3,-2,-1],o7=[1,-1,2,-2,3,-3,4,-4,5,-5];for(const m of upto(5)){const N=sum(m);const go=w=>{if(w.length<N){for(let a=1;a<=Math.min(N,3);a++){go([...w,a]);go([...w,-a])}return}const r=[1,2,3].map(a=>w.filter(x=>Math.abs(x)===a).length),b=w=>w.filter(x=>x<0).length;
  if(!leq(r,m)){n++;const v=iota(m,w),s=st(m,w,o6),t=v&&st(m,v,o6);if(!v||s.inv!==t.inv||t.maj-s.maj!==b(v)-b(w)||J(iota(m,v))!==J(w))g=0}
  if(!leq(r,conj(m))){q++;const v=iotaS(m,w),s=st(m,w,o7),t=v&&st(m,v,o7);if(!v||s.maj!==t.maj||t.inv-s.inv!==b(v)-b(w)||J(iotaS(m,v))!==J(w))g=0}};go([])}ok('Claims 6 and 7: iota and iota*',g,n+' and '+q+' fillings')}
{let g=1,n=0,z=0;for(let N=1;N<=7;N++)for(const l of parts(N))if(l.length<=5)for(const nu of parts(N)){const C=lists(l,nu);if(leq(conj(l),nu)){z++;continue}for(const x of C){n++;const y=flip10(x);if(!y||sgn(y.p)!==-sgn(x.p)||J(flip10(y))!==J(x)||!C.some(c=>J(c)===J(y)))g=0}}ok('Claim 10: the sign-changing involution, n<=7',g,n+' lists')}
{// Claim 11: the signed count of lists turns all-barred fillings into ordinary ones
 let g=1,n=0;const ob=[-1,-2,-3,-4,-5],o=[1,2,3,4,5];for(const m of upto(5))for(const l of parts(sum(m))){const T={},put=(k,v)=>{T[k]=(T[k]||0)+v};for(const p of perms(l.map((_,i)=>i+1))){const a=p.map((x,i)=>l[x-1]-x+i+1);if(a.some(x=>x<0))continue;for(const w of words(a.map((x,i)=>[i+1,x]))){const s=st(m,w,o);put(s.inv+','+s.maj,sgn(p))}}
  for(const nu of parts(sum(m))){const c=sum(lists(l,nu).map(x=>sgn(x.p)))*(-1)**(sum(m)-nu.length);if(c)for(const w of words(nu.map((x,i)=>[-(i+1),x]))){const s=st(m,w,ob);put(s.inv+','+s.maj,-c)}}n++;if(Object.values(T).some(x=>x))g=0}ok('Claim 11: both sides of the signed count agree',g,n+' pairs of shapes')}
{// Claim 12: D
 let g=1,n=0;for(const m of upto(5)){const N=sum(m);const D=w=>{let d=w.filter(x=>x<0).length,s=0;for(let k=1;k<=Math.max(m.length,...w.map(Math.abs));k++){s+=(m[k-1]||0)-w.filter(x=>Math.abs(x)===k).length;d+=s}return d};const go=w=>{if(w.length<N){for(let a=1;a<=3;a++){go([...w,a]);go([...w,-a])}return}n++;const r=[1,2,3].map(a=>w.filter(x=>Math.abs(x)===a).length);if(leq(r,m)){const z=D(w)===0,e=w.every(x=>x>0)&&[0,1,2].every(i=>r[i]===(m[i]||0));if(D(w)<0||(z!==(e&&m.length<=3)))g=0}
  for(let k=1;k<=3;k++){const i=w.findIndex(x=>x===-k||x===k+1);if(i>=0){const v=[...w];v[i]=w[i]===-k?k+1:-k;if(D(v)!==D(w))g=0;break}}};go([])}ok('Claim 12: the number D',g,n+' fillings')}
console.log('all ones, (2,1):',J(st([2,1],[1,1,1],[1])),' barred:',J(st([2,1],[-1,-1,-1],[-1])));
console.log(bad?bad+' FAILED':'all passed');process.exit(bad?1:0);
