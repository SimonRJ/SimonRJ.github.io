// Checks for the reader of OPAC-030 (Graham Hawkes, "The q,t-symmetry of Macdonald polynomials via a bijection on fillings", arXiv 2612.15646v2, CC BY 4.0).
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
// Claim 1: pair the bottoms of the blocks with the tops
const blocks=(m,T)=>{const g=G(m),o=[];g.C.forEach((_,i)=>{if(!T(i)||(g.above[i]>=0&&T(g.above[i])))return;const b=[i];for(let j=g.below[i];j>=0&&T(j);j=g.below[j])b.push(j);o.push(b)});return o};
const pairing=(m,B)=>{const g=G(m),E=[];B.forEach((b,k)=>{const[r,c]=g.C[b[0]],[s,d]=g.C[b.at(-1)];E.push({k,red:1,line:r+1,c},{k,red:0,line:s,c:d})});E.sort((x,y)=>y.line-x.line||x.c-y.c);const to=[];E.forEach((e,i)=>{if(e.red)return;let n=0;for(let q=0;q<E.length;q++){const z=E[(i+q)%E.length];n+=z.red?-1:1;if(!n){to[e.k]=z.k;break}}});return{to,E}};
const alpha=(m,w,a,b,back)=>{const B=blocks(m,i=>w[i]===a||w[i]===-b),{to}=pairing(m,B),v=[...w];B.forEach((x,k)=>{const y=B[to[k]];if(!back){for(let i=1;i<x.length;i++)v[x[i]]=w[x[i-1]];v[y[0]]=w[x.at(-1)]}else{for(let i=1;i<x.length;i++)v[x[i-1]]=w[x[i]];v[x.at(-1)]=w[y[0]]}});return v};
// Claim 7: subscripts, sub[i] belongs to the i-th cell that carries the letter a
const gtSub=(w,sub,ord,a)=>(i,j)=>{const p=ord.indexOf(w[i]),q=ord.indexOf(w[j]);if(p!==q)return p>q;if(w[i]!==a)return w[i]<0;return sub[i]!==sub[j]?sub[i]>sub[j]:a>0};
const zetaInv=(m,w,s,a)=>{const pos=w.map((x,i)=>x===a?i:-1).filter(i=>i>=0);const T=[...pos].sort((i,j)=>s[i]-s[j]||(a>0?j-i:i-j));for(let q=1;q<T.length;q++){const wrong=a>0?T[q]<T[q-1]:T[q]>T[q-1];if(!wrong)continue;const d=s[T[q]]>s[T[q-1]]?-1:1,v=[...s];for(let r=q;r<T.length;r++)v[T[r]]+=d;return v}return null};
// Claims 5 and 6
const iota=(m,w)=>{const g=G(m);const A=[...new Set(w.map(Math.abs))].sort((x,y)=>x-y).find(a=>w.some((x,i)=>Math.abs(x)===a&&g.C[i][0]>=a));if(!A)return null;const i=w.findIndex(x=>Math.abs(x)===A),v=[...w];v[i]=-v[i];return v};
const iotaS=(m,w)=>{const g=G(m),P=g.A.filter(([i,j])=>Math.abs(w[i])===Math.abs(w[j]));if(!P.length)return null;const a=Math.min(...P.map(([i])=>Math.abs(w[i]))),Q=P.filter(([i])=>Math.abs(w[i])===a),v=Math.max(...Q.map(p=>p[1])),u=Math.max(...Q.filter(p=>p[1]===v).map(p=>p[0])),x=[...w];x[u]=-x[u];return x};
const leq=(r,e)=>{let a=0,b=0;for(let i=0;i<Math.max(r.length,e.length);i++){a+=r[i]||0;b+=e[i]||0;if(a>b)return false}return true};
// Lists of notes
const comps=n=>{if(n<0)return[];if(!n)return[[]];const o=[];for(let a=1;a<=n;a++)for(const r of comps(n-a))o.push([a,...r]);return o};
const sgn=p=>{let s=1;p.forEach((x,i)=>p.forEach((y,j)=>{if(i<j&&x>y)s=-s}));return s};
const notes=n=>{const o=[];for(let p=0;p<=n;p++)for(const c of comps(n-p))o.push([p,...c]);return o};
const prod=A=>A.reduce((L,a)=>L.flatMap(x=>a.map(y=>[...x,y])),[[]]);
const info=L=>({p:sum(L.map(x=>x[0])),b:sum(L.map(x=>sum(x.slice(1)))),k:sum(L.map(x=>x.length-1)),rho:L.map(sum),up:L.flat().filter(x=>x).sort((a,b)=>b-a)});
const N=t=>t.reduce((s,x,i)=>s+i*x,0);
const permsOf=n=>{const o=[];const go=(a,r)=>{if(!r.length){o.push(a);return}r.forEach((x,i)=>go([...a,x],[...r.slice(0,i),...r.slice(i+1)]))};go([],Array.from({length:n},(_,i)=>i+1));return o};
const memo={};
const up=l=>prod(l.map(notes)).map(L=>{const i=info(L);return{L,out:i.up,cost:i.b,sg:(-1)**i.k,s:[0,-i.b],id:i.b===0}});
const geom=l=>{const h=conj(l),e=l.length;return{x:h.map((v,j)=>e-v+j+1),d:l.map((_,i)=>i+1+l[e-1-i])}};
const idrec=l=>{const{x,d}=geom(l),S=x.map(v=>{const s=[v];while(s.at(-1)<=l.length)s.push(d[s.at(-1)-1]);return s});return{pi:S.map(s=>s.at(-1)-l.length),S}};
const subs=(lo,hi)=>{let o=[[]];for(let v=lo;v<hi;v++)o=o.flatMap(s=>[s,[...s,v]]);return o.map(s=>[...s,hi])};
const down=(l,pseudo)=>{const{x}=geom(l),e=l.length,n=sum(l),I=J(idrec(l)),o=[];for(const pi of permsOf(l[0])){if(pi.some((p,j)=>e+p<x[j]))continue;const go=(j,S,used)=>{if(j===x.length){const L=S.map((s,i)=>{const q=[x[i],...s];return q.slice(1).map((v,k)=>v-q[k])}),i=info(L);o.push({S,pi,L,out:i.up,cost:i.p,sg:(-1)**(n+i.k)*sgn(pi),s:[i.p,0],id:J({pi,S})===I,rho:i.rho});return}for(const s of subs(x[j],e+pi[j]))if(pseudo||!s.some(v=>used.has(v)))go(j+1,[...S,s],new Set([...used,...s]))};go(0,[],new Set())}return o};
const totals=(n,k)=>{if(k===1)return[[n]];const o=[];for(let a=0;a<=n;a++)for(const r of totals(n-a,k-1))o.push([a,...r]);return o};
const on=(l,pseudo)=>{const n=sum(l),o=[];for(const t of totals(n,l.length)){if(!pseudo&&!leq(t,l))continue;for(const L of prod(t.map((v,i)=>i===l.length-1?[[v]]:notes(v)))){const i=info(L),c=N(t)-N(l)+i.b;o.push({L,out:i.up,cost:c,sg:(-1)**i.k,s:[0,-c],id:J(L)===J(l.map(v=>[v]))})}}return o};
const rec=(l,m)=>J(l)===J(m)?on(l):leq(l,m)?down(l):up(l);
const gf=(m,l,sw)=>{const k=J([m,l,sw]);if(memo[k])return memo[k];const T={},ord=[1,2,3,4,5,6,7];for(const w of words(l.map((x,i)=>[i+1,x]))){const s=st(m,w,ord),q=sw?s.maj+','+s.inv:s.inv+','+s.maj;T[q]=(T[q]||0)+1}return memo[k]=T};
const clean=T=>J(Object.entries(T).filter(x=>x[1]).sort());
module.exports={sum,J,parts,conj,G,st,stat,words,blocks,pairing,alpha,iota,iotaS,leq,sgn,zetaInv,gtSub,up,down,on,rec,idrec,geom,gf,N,info,notes};
if(require.main!==module)return;
let bad=0;const ok=(name,x,more='')=>{if(!x)bad++;console.log(x?'ok  ':'FAIL',name,more)};
const upto=n=>Array.from({length:n},(_,i)=>parts(i+1)).flat();
const dist=(m,c,ord,sw)=>{const T={};for(const w of words(c)){const s=st(m,w,ord),k=sw?s.maj+','+s.inv:s.inv+','+s.maj;T[k]=(T[k]||0)+1}return J(Object.entries(T).sort())};
{let g=1,n=0;for(const m of upto(5))for(const nu of parts(sum(m)))for(let bar=0;bar<1<<nu.length;bar++){const c=nu.map((x,i)=>[bar>>i&1?-(i+1):i+1,x]);const ord=[1,-1,2,-2,3,-3,4,-4,5,-5];n++;if(dist(m,c,ord,0)!==dist(conj(m),c,ord,1))g=0}
 for(const nu of parts(6))for(const m of parts(6)){n++;const c=nu.map((x,i)=>[i+1,x]);if(dist(m,c,[1,2,3,4,5,6],0)!==dist(conj(m),c,[1,2,3,4,5,6],1))g=0}ok('Theorem: exchange of inv and maj, sizes up to 6',g,n+' cases')}
{let g=1,n=0;for(const m of upto(5))for(const a of [1,-1])for(let k=1;k<=sum(m);k++)for(const w of words([[a,k],[a>0?-2:2,sum(m)-k]])){const ord=[2,-2,3,a],pos=w.map((x,i)=>x===a?i:-1).filter(i=>i>=0),base=st(m,w,ord);
  const go=(q,s)=>{if(q===k){const mx=Math.max(...pos.map(i=>s[i]));if(new Set(pos.map(i=>s[i])).size!==mx)return;n++;const v=zetaInv(m,w,s,a);if(!v){const z=stat(m,gtSub(w,s,ord,a));if(mx!==k||z.inv!==base.inv||z.maj!==base.maj)g=0;return}const s1=stat(m,gtSub(w,s,ord,a)),s2=stat(m,gtSub(w,v,ord,a)),m2=Math.max(...pos.map(i=>v[i]));if(s1.inv!==s2.inv||s1.maj!==s2.maj||Math.abs(m2-mx)!==1||J(zetaInv(m,w,v,a))!==J(s))g=0;return}for(let x=1;x<=k;x++){s[pos[q]]=x;go(q+1,[...s])}};go(0,w.map(()=>0))}ok('Claim 7: subscripts and their involution, up to 5 cells',g,n+' expansions')}
{let g=1,n=0;for(const m of upto(7)){const N=sum(m);for(let k=0;k<3**N;k++){const w=[];let x=k;for(let i=0;i<N;i++){w.push([5,1,-2][x%3]);x=x/3|0}if(N===7&&k%5)continue;n++;const v=alpha(m,w,1,2,0),s=st(m,w,[1,-2,5]),t=st(m,v,[-2,1,5]);if(s.inv!==t.inv||s.maj!==t.maj||J(s.D)!==J(t.D)||J(alpha(m,v,1,2,1))!==J(w))g=0}}ok('Claim 1: the map alpha, up to 7 cells',g,n+' fillings')}
{let g=1,n=0;for(const m of upto(6)){const N=sum(m);for(let k=0;k<3**N;k++){const w=[];let x=k;for(let i=0;i<N;i++){w.push([5,1,-2][x%3]);x=x/3|0}const P=w.map((x,i)=>x===1||x===-2?i:-1).filter(i=>i>=0);if(!P.length)continue;n++;for(const [i,ord] of [[P.at(-1),[1,-2,5]],[P[0],[-2,1,5]]]){const v=[...w];v[i]=v[i]===1?-2:1;const f=gtW(w,ord),h=gtW(v,ord);for(let a=0;a<N;a++)for(let b=a+1;b<N;b++)if(f(a,b)!==h(a,b))g=0}}}ok('Claim 2: standardization stays, up to 6 cells',g,n+' fillings')}
{let g=1,n=0;for(const m of upto(6)){const N=sum(m);for(let r=0;r<=N;r++){n++;if(dist(m,[[1,r],[2,N-r]],[1,2],0)!==dist(m,[[1,r],[2,N-r]],[2,1],0))g=0;if(r&&r<N&&dist(m,[[1,r],[-2,N-r]],[1,-2],0)!==dist(m,[[1,r],[-2,N-r]],[-2,1],0))g=0}}ok('Claim 3: exchange two neighbours without bars',g,n+' contents')}
{let g=1,n=0;for(const m of upto(5)){const h=G(m),Ni=h.A.length-sum(h.C.map((c,i)=>c[0]?h.arm[i]:0)),Nm=sum(h.C.map((c,i)=>c[0]?h.leg[i]+1:0)),N=sum(m);for(let k=0;k<4**N;k++){const w=[];let x=k;for(let i=0;i<N;i++){w.push([1,-1,2,-2][x%4]);x=x>>2}n++;const s=st(m,w,[1,-1,2,-2]),t=st(m,w.map(x=>-x),[2,-2,1,-1]);if(t.inv!==Ni-s.inv||t.maj!==Nm-s.maj)g=0}
  const O=[[1,-1,2,-2],[2,1,-1,-2],[-2,-1,2,1]];for(const c of [[2,1,1],[1,1,1,1],[1,2,1,1],[3,0,1,1]])if(sum(c)===N){const L=c.map((x,i)=>[[1,-1,2,-2][i],x]);if(new Set(O.map(o=>dist(m,L,o,0))).size>1)g=0}}ok('Claim 4: reversing the alphabet, and any order',g,n+' fillings')}
{let g=1,n=0,q=0;const o6=[1,2,3,4,5,-5,-4,-3,-2,-1],o7=[1,-1,2,-2,3,-3,4,-4,5,-5];for(const m of upto(5)){const N=sum(m);const go=w=>{if(w.length<N){for(let a=1;a<=Math.min(N,3);a++){go([...w,a]);go([...w,-a])}return}const r=[1,2,3].map(a=>w.filter(x=>Math.abs(x)===a).length),b=w=>w.filter(x=>x<0).length;
  if(!leq(r,m)){n++;const v=iota(m,w),s=st(m,w,o6),t=v&&st(m,v,o6);if(!v||s.inv!==t.inv||t.maj-s.maj!==b(v)-b(w)||J(iota(m,v))!==J(w))g=0}
  if(!leq(r,conj(m))){q++;const v=iotaS(m,w),s=st(m,w,o7),t=v&&st(m,v,o7);if(!v||s.maj!==t.maj||t.inv-s.inv!==b(v)-b(w)||J(iotaS(m,v))!==J(w))g=0}};go([])}ok('Claims 5 and 6: iota and iota*',g,n+' and '+q+' fillings')}

// Claim 8: fillings with bars against pairs (list of notes, ordinary filling)
{let g=1,n=0;for(const m of upto(4)){const N=sum(m);for(const c of totals(N,4)){const[p1,b1,p2,b2]=c,T={},add=(q,v)=>{T[q]=(T[q]||0)+v};for(const w of words([[1,p1],[-1,b1],[2,p2],[-2,b2]])){const s=st(m,w,[1,-1,2,-2]);add(s.inv+','+s.maj,(-1)**(b1+b2))}
  for(const x of comps(b1))for(const y of comps(b2)){const i=info([[p1,...x],[p2,...y]]);for(const[q,v]of Object.entries(gf(m,i.up,0)))add(q,-v*(-1)**i.k)}n++;if(clean(T)!=='[]')g=0}}ok('Claim 8: bars become lists of notes',g,n+' contents')}
// Claim 10: exchanging the ends of two sets; Claim 11: moving one number
{let g=1,n=0;for(let N=2;N<=5;N++)for(const l of parts(N)){if(l.length===1&&N>1&&l[0]===N)continue;const e=l.length,{x}=geom(l),key=(S)=>J(S);for(const r of down(l,true)){let b=null;for(let v=1;v<=e+l[0]&&!b;v++){const I=r.S.map((s,i)=>s.includes(v)?i:-1).filter(i=>i>=0);if(I.length>1)b=[v,I[0],I[1]]}if(!b)continue;const f=([v,i,j],S)=>{const T=S.map(s=>[...s]),p=S[i].indexOf(v),q=S[j].indexOf(v);T[i]=[...S[i].slice(0,p),...S[j].slice(q)];T[j]=[...S[j].slice(0,q),...S[i].slice(p)];return T};const T=f(b,r.S),pi=T.map(s=>s.at(-1)-e),L=T.map((s,i)=>{const q=[x[i],...s];return s.map((v,k)=>v-q[k])}),i=info(L);n++;if((-1)**(N+i.k)*sgn(pi)!==-r.sg||i.p!==r.cost||J(i.up)!==J(r.out)||J(f(b,T))!==J(r.S))g=0}}ok('Claim 10: exchange of ends',g,n+' pseudo-records')}
{let g=1,n=0,fix=0;const carry=L=>{for(let i=0;i<L.length-1;i++){if(sum(L[i].slice(1))+L[i+1][0]===0)continue;const M=L.map(z=>[...z]);if(M[i+1][0]){M[i].push(M[i+1][0]);M[i+1][0]=0}else M[i+1][0]=M[i].pop();return M}return null};for(let N_=1;N_<=5;N_++)for(const l of parts(N_)){let f=0;for(const r of on(l,true)){const M=carry(r.L);if(!M){f++;if(r.L[0][0]!==N_||r.s[1]!==N(l)||r.sg!==1)g=0;continue}n++;const a=info(r.L),b=info(M);if(J(a.up)!==J(b.up)||N(a.rho)+a.b!==N(b.rho)+b.b||(a.k-b.k)%2===0||J(carry(M))!==J(r.L)||M.at(-1).length!==1)g=0}if(f!==1)g=0}ok('Claim 11: move one number',g,n+' pseudo-records')}
for(let n=1;n<=6;n++){let c9=[0,0],c10=[0,0],c11=[0,0],bad=[];
 for(const l of parts(n)){const U=up(l);if(U.filter(r=>r.id).length!==1||U.some(r=>!r.id&&r.cost<=0))bad.push('up id '+l);
  let D=null;if(l[0]<=7&&l[0]<n+1&&parts(n).some(m=>J(m)!==J(l)&&leq(l,m))){D=down(l);const id=D.filter(r=>r.id);if(id.length!==1||id[0].cost||id[0].sg!==1||J(id[0].out)!==J(l))bad.push('down id '+l);for(const r of D)if(!r.id&&!r.cost&&(J(r.out)===J(l)||!leq(l,r.out)))bad.push('down zero '+l)}
  for(const m of parts(n)){const R=J(l)===J(m)?on(l):leq(l,m)?D:U,c=J(l)===J(m)?c11:leq(l,m)?c10:c9;
   if(R!==D&&R!==U){const id=R.filter(r=>r.id);if(id.length!==1||id[0].cost||id[0].sg!==1||R.some(r=>!r.id&&r.cost<=0))bad.push('on id '+l)}
   for(const [sh,sw] of [[m,0],[conj(m),1]]){const T={};for(const r of R)for(const[q,v]of Object.entries(gf(sh,r.out,sw))){const[a,b]=q.split(',').map(Number),k=(a+r.s[0])+','+(b+r.s[1]);T[k]=(T[k]||0)+r.sg*v}
    const want=J(l)===J(m)?J([['0,'+N(l),1]]):'[]';if(clean(T)!==want)bad.push('sum '+m+' '+l+' '+sw)}c[0]++;c[1]+=R.length}}
 // bounds
 let bd=0;for(const m of parts(n))for(const e of parts(n))for(const [sh,sw] of [[m,0],[conj(m),1]]){const T=gf(sh,e,sw);for(const q of Object.keys(T)){const[a,b]=q.split(',').map(Number);bd++;if(a<0||b<0||a>N(conj(m))||b>N(m))bad.push('bounds')}if(J(e)===J(m)&&T['0,'+N(m)]!==1)bad.push('one filling')}
 // archives
 let ar=0,cnt=0;for(const m of parts(n)){const A=N(conj(m)),B=N(m),M={},RR={};const H=(l,a,b)=>{const k=l+'|'+a+'|'+b;if(M[k])return M[k];const T={};let c=0;if(J(l)===J(m)){T['0,0']=1;c=1}for(const r of RR[l]||=rec(l,m)){if(r.id)continue;const a2=a-r.s[0],b2=b+r.s[1];if(a2<0||b2<0)continue;const[h,z]=H(r.out,a2,b2);c+=z;for(const[q,v]of Object.entries(h)){const[x,y]=q.split(',').map(Number),kk=(x+r.s[0])+','+(y+r.s[1]);T[kk]=(T[kk]||0)-r.sg*v}}return M[k]=[T,c]};
  for(const l of parts(n)){const[T,c]=H(l,A,B),Z={};cnt+=c;for(const[q,v]of Object.entries(T)){const[x,y]=q.split(',').map(Number);Z[x+','+(y+B)]=v}ar++;if(clean(Z)!==clean(gf(m,l,0))||clean(Z)!==clean(gf(conj(m),l,1)))bad.push('archive '+m+' '+l)}}
 ok('Claims 9 to 13, size '+n,!bad.length,c9[1]+' + '+c10[1]+' + '+c11[1]+' records for '+c9[0]+' + '+c10[0]+' + '+c11[0]+' pairs, '+ar+' pairs for the archives '+bad.slice(0,5).join('; '))}

console.log('all ones, (2,1):',J(st([2,1],[1,1,1],[1])),' barred:',J(st([2,1],[-1,-1,-1],[-1])));
console.log(bad?bad+' FAILED':'all passed');process.exit(bad?1:0);
