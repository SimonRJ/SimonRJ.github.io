// The signed walks of Sections 3 to 5 of the OPAC-001 paper, written out from the text of the paper. Used by the pictures of the reader
// and tested on its own by research/tools/originals/checks/opac_001_walks.js.
(root=>{
'use strict';
const span=n=>Array.from({length:Math.max(0,n)},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),mod=(a,p)=>(a%p+p)%p;
const T=m=>m*(m-1)/2,sg=m=>mod(m,2)?-1:1,rank=l=>l.length?l[0]-l.length:0,flip=l=>span(l[0]||0).map(i=>l.filter(v=>v>i).length);
const Q=(a,b)=>(a*a+4*a*b+b*b+a+b)/2,D=(a,b)=>(3*a*a+3*b*b+a+b)/2,cone=(a,b)=>a>=0&&b>=0||a<0&&b<0;
const PARTS={};const partitions=n=>{if(n<0)return[];return PARTS[n]??=(function f(n,m){if(!n)return[[]];const R=[];for(let k=Math.min(n,m);k;k--)for(const r of f(n-k,k))R.push([k,...r]);return R})(n,n)};
// Table 1
const TAG={Q:{k:1,f:Q,pow:(a,b)=>a-b,sh:[-1,1]},Q1:{k:2,f:Q,pow:(a,b)=>a+2*b+1,sh:[1,0]},Q2:{k:2,f:Q,pow:(a,b)=>-a-2*b,sh:[-1,0]},C:{k:3,f:D,pow:(a,b)=>1+3*(a-b),sh:[1,-1],twice:1},Dp:{k:3,f:D,pow:(a,b)=>2+3*(a+b),sh:[1,1]},Qp:{k:3,f:Q,pow:(a,b)=>2+3*(a+b),sh:[1,1]},Dm:{k:3,f:D,pow:(a,b)=>-3*(a+b),sh:[-1,-1]},Qm:{k:3,f:Q,pow:(a,b)=>-3*(a+b),sh:[-1,-1]}};
const latSign=(tag,a,b)=>TAG[tag].f===Q&&a<0?-sg(a+b):sg(a+b);
// An object of Y_k(i,N): {m,l,d} for a partition term, {tag,a,b,d} for a lattice term. i and N are kept apart.
const signY=o=>o.tag?-latSign(o.tag,o.a,o.b):sg(o.m);
const energy=o=>o.tag?TAG[o.tag].f(o.a,o.b):T(o.m)+sum(o.l);
const key=o=>o.tag?[o.tag,o.a,o.b,o.d||0].join():['p',o.m,o.d||0,o.l.join('.')].join();
function Y(k,i,N){const out=[];if(N<0)return out;const c=k===3?2:1;for(let m=0;T(m)<=N;m--)for(const l of partitions(N-T(m)))if(rank(l)+k*m<=i&&i<rank(l)+k*(1-m))for(let d=0;d<c;d++)out.push({m,l,d});for(const tag in TAG){const t=TAG[tag];if(t.k!==k)continue;const B=2*N+1;for(let a=-B;a<=B;a++)for(let b=-B;b<=B;b++)if((t.f===D||cone(a,b))&&t.f(a,b)===N&&t.pow(a,b)===i)for(let d=0;d<(t.twice?2:1);d++)out.push({tag,a,b,d})}return out}
// Column out, row in: for rank at most c. Returns null at the exposed vertex.
function colrow(l,c){if(!l.length&&c===0)return null;const w=l.length+c-1,r=l.map(v=>v-1).filter(v=>v);return w?[w,...r]:r}
function rowcol(u,c){if(!u.length&&c===2)return null;const w=u[0]||0,r=u.slice(1).map(v=>v+1);while(r.length<w-c+1)r.push(1);return r}
// Table 2: the partner of Z_m or W_m, as [side, tag, a, b]
function border(k,kind,m,d){
 if(k===1)return kind==='Z'?m<=0?[0,'Q',0,-m]:m===1?['W',-1]:[1,'Q',-1,1-m]:m<=-2?[0,'Q',m+1,-1]:m===-1?['Z',1]:[1,'Q',m,0];
 if(k===2)return kind==='Z'?m<=0?[0,'Q2',0,-m]:[1,'Q2',-1,-m]:m<-1?[0,'Q1',-1,m+1]:[1,'Q1',0,m+1];
 let r;if(kind==='Z'){if(m===0)return d?[1,'Qm',-1,-1]:[0,'Qm',0,0];r=m<0?[0,'Qm',0,-m]:[1,'Qm',-1,-m-1]}else{if(m===-2)return d?[1,'Qp',0,0]:[0,'Qp',-1,-1];r=m<-2?[0,'Qp',-1,m+1]:[1,'Qp',0,m+2]}
 return d?[r[0],r[1],r[3],r[2]]:r}
const back={};function unborder(k,side,o){if(!back[k]){back[k]={};for(let m=-60;m<=60;m++)for(const z of ['Z','W'])for(let d=0;d<(k===3?2:1);d++){const r=border(k,z,m,d);if(typeof r[0]==='number')back[k][r.join()]=[z,m,d]}}return back[k][[side,o.tag,o.a,o.b].join()]}
// Proposition 4.1 for side 0 at (i,N). Vertices: {v:'L'|'U'|'M',m,d,l} or {v:'G',side,tag,a,b,d}
function first(k,i,x){const c=i-k*x.m;
 if(x.v==='U')return{...x,v:'M'};
 if(x.v==='L'){const u=colrow(x.l,c);if(u)return{v:'M',m:x.m,d:x.d,l:u};return edge(k,'Z',x)}
 if(x.v==='M'){if(rank(x.l)<=c-3)return{...x,v:'U'};const l=rowcol(x.l,c);if(l)return{v:'L',m:x.m,d:x.d,l};return edge(k,'W',x)}
 const s=x.side?-1:1,[u,v]=TAG[x.tag].sh,a=x.a+s*u,b=x.b+s*v;
 if(TAG[x.tag].f===D||cone(a,b)&&a>=0===x.a>=0)return{...x,side:1-x.side,a,b};
 const [z,m,d]=unborder(k,x.side,x);return z==='Z'?{v:'L',m,d,l:[]}:{v:'M',m,d,l:[]}}
function edge(k,z,x){const r=border(k,z,x.m,x.d||0);if(r[0]==='W')return{v:'M',m:r[1],d:0,l:[]};if(r[0]==='Z')return{v:'L',m:r[1],d:0,l:[]};return{v:'G',side:r[0],tag:r[1],a:r[2],b:r[3],d:0}}
// The reflections that remove the extra vertices. null: the vertex is one of the objects we want.
function second(k,i,x){if(x.v==='G')return null;if(x.v==='L'){const m=1-x.m;return rank(x.l)<=i-k*m?{...x,m}:null}const m=1-x.m-2*k;if(x.v==='U')return rank(x.l)<=i-k*m-3?{...x,m}:null;return{...x,m}}
const lift=(k,side,o)=>o.tag?{v:'G',side,tag:o.tag,a:o.a,b:o.b,d:o.d||0}:side?{v:'U',m:o.m-k,d:o.d||0,l:o.l}:{v:'L',m:o.m,d:o.d||0,l:o.l};
const drop=(k,x)=>x.v==='G'?[x.side,{tag:x.tag,a:x.a,b:x.b,d:x.d}]:x.v==='U'?[1,{m:x.m+k,l:x.l,d:x.d}]:[0,{m:x.m,l:x.l,d:x.d}];
const shift=(k,i,N)=>[i+k*k-3,N+i-1+T(k)];
// theta: the involution (4.2). trace collects the vertices on the way.
function theta(k,i,side,o,trace){let x=lift(k,side,o);trace?.push(x);for(let n=0;n<1e6;n++){x=first(k,i,x);trace?.push(x);const y=second(k,i,x);if(!y)return drop(k,x);x=y;trace?.push(x)}throw Error('theta does not stop')}
// Corollary 4.2: the match on Y_1(i,N)
function one(i,N,o,trace){const side=i<=0?0:1,i0=side?i+2:i,[j,M]=side?[i+2,N-i-1]:[i-2,N+i-1];let z=o;for(let n=0;n<1e6;n++){const [s,w]=theta(1,i0,z===o&&!n?side:1-side,z);trace?.push({side:s===side?'here':'there',o:w,by:'theta'});if(s===side)return w;z=one(j,M,w);trace?.push({side:'there',o:z,by:'below'})}throw Error('one does not stop')}
// Proposition 4.3: triples (m,j,l) and lattice points of energy D
function franklin(s){const h=s.length;if(!h)return null;const e=s[h-1];let v=1;while(v<h&&s[v]===s[v-1]-1)v++;if(e<=v&&e<h)return s.slice(0,-1).map((x,i)=>i<e?x+1:x);if(e>v&&(v<h||e>v+1))return[...s.map((x,i)=>i<v?x-1:x),v];return null}
const pent=a=>a===0?[]:a>0?span(a).map(i=>2*a-i):span(-a).map(i=>-2*a-1-i),pentIndex=s=>!s.length?0:s[s.length-1]===s.length+1?s.length:-s.length;
function split(l,t){const U=[];for(let n=1;;n++){const v=(l[n-1]||0)+t-n;if(v<0)break;U.push(v)}const d=U.length,c=d-t,mu=flip(l.slice(d)),B=span(c).map(n=>(mu[n]||0)+c-n);return{U,B}}
function unite(U,B){const d=U.length,c=B.length,t=d-c,mu=flip(B.map((v,n)=>v-(c-n)).filter(v=>v));return{l:[...U.map((v,n)=>v+n+1-t),...mu].filter(v=>v),t}}
const toT=(m,j)=>j<0?m:1-m,toM=t=>Math.min(t,1-t);
function bridge(o){if('a' in o){const A=pent(o.a),B=pent(o.b);return rest(A,B)}const{U,B}=split(o.l,toT(o.m,o.j)),z=U.includes(0),A=U.filter(v=>v),u=A.length-B.length;if(o.j!==u){const r=unite(z?A:[...A,0],B);return{m:toM(r.t),j:o.j,l:r.l}}const f=franklin(A);if(f)return rest(f,B);const g=franklin(B);if(g)return rest(A,g);return{a:pentIndex(A),b:pentIndex(B)}}
function rest(A,B){const u=A.length-B.length,r=unite(u<0?A:[...A,0],B);return{m:toM(r.t),j:u,l:r.l}}
// Lemma 4.4: the weighted groups. An object is {h,M,o}: its power, its energy, the object itself.
const toU=(a,b)=>b>=0?[a+2*b,b]:[-a-2*b-1,b],fromU=(u,j)=>j>=0?[u-2*j,j]:[-u-2*j-1,j];
function weighted(k,x){const o=x.o;
 if(!o.tag){const R=rank(o.l),m=o.m;return x.h<R?{h:x.h-k*m,M:x.M+m,o:{...o,m:m+1}}:{h:x.h+k*(m-1),M:x.M-(m-1),o:{...o,m:m-1}}}
 if(k===2){const [u,j]=toU(o.a,o.b),plus=x.h===u+1&&(o.tag==='Q1')===(j>=0),make=(pl,u,j)=>{const [a,b]=fromU(u,j),tag=pl===(j>=0)?'Q1':'Q2';return{h:pl?u+1:-u,M:Q(a,b),o:{tag,a,b,d:0}}};if(plus)return make(false,u+1,j);if(u===2*Math.abs(j))return make(false,2*Math.abs(1-j),1-j);return make(true,u-1,j)}
 const n=o.tag==='Qp'?{...o,a:-1-o.a,b:-1-o.b}:{...o,a:-1-o.a},t=TAG[o.tag];return{h:t.pow(n.a,n.b),M:t.f(n.a,n.b),o:n}}
// Lemma 4.5: the fixed-energy groups of the third family, v = 1 or 2
function flat(v,N,x){const o=x.o,back=(q,copy)=>{if(q.tag||'a' in q){const tag=v===1?'C':copy?'Qp':'Dp',z={tag,a:q.a,b:q.b,d:v===1?copy:0};return{h:TAG[tag].pow(q.a,q.b),M:N,o:z}}const R=rank(q.l);return{h:R+3*q.j+mod(v-R,3),M:N,o:{m:q.m,l:q.l,d:copy}}};
 const copy=o.tag?(o.tag==='C'?o.d:o.tag==='Qp'?1:0):o.d,j=o.tag?0:Math.floor((x.h-rank(o.l))/3),q=o.tag?{a:o.a,b:o.b}:{m:o.m,j,l:o.l};
 if(v===1||!copy)return back(bridge(q),copy);
 const i=o.tag?o.a-o.b:rank(o.l)+j,w=one(i,N,o.tag?{tag:'Q',a:o.a,b:o.b,d:0}:{m:o.m,l:o.l,d:0});return back(w.tag?w:{m:w.m,j:i-rank(w.l),l:w.l},copy)}
// Splice: from x in E use f, then alternate g and f until E is reached again.
const splice=(x,f,inE,g)=>{for(let n=0;n<1e6;n++){x=f(x);if(inE(x))return x;x=g(x)}throw Error('no end')};
// Theorem 4.6: the match on Y_k(i,N)
function match(k,i,N,o){
 if(k===1)return one(i,N,o);
 const over=(side,i0,N0,j,M)=>{let z=o,s=side;for(let n=0;n<1e6;n++){[s,z]=theta(k,i0,s,z);if(s===side)return z;z=match(k,j,M,z)}},group=(f)=>splice({h:i,M:N,o},f,x=>x.h===i,x=>({...x,o:match(k,x.h,x.M,x.o)})).o;
 if(k===2){if(i===0)return group(x=>weighted(2,x));return i>0?over(1,i-1,N-i+1,i-1,N-i+1):over(0,i,N,i+1,N+i)}
 if(mod(i,3)===0){const f=o=>o.tag?o.tag==='C'?{...o,a:o.b,b:o.a}:{...o,tag:{Dp:'Dm',Dm:'Dp',Qp:'Qm',Qm:'Qp'}[o.tag]}:{...o,l:flip(o.l)};return f(match(3,2-i,N,f(o)))}
 const r=mod(i-1,3),b=[r-3,r].find(b=>mod(i-1-b,6)===0),u=(i-1-b)/6;
 if(u>0)return over(1,i-6,N-i+4,i-6,N-i+4);if(u<0)return over(0,i,N,i+6,N+i+2);
 return b<0?group(x=>weighted(3,x)):group(x=>flat(mod(i,3),N,x))}
/* ---- Section 5: from coefficients to labelled partitions ---- */
const OM={5:[1,2,2,3],7:[0,1,1,2]},LP={5:[[1,0,0,1],[1,1,0,1],[2,0,0,-1]],7:[[1,4,0,-1],[1,4,1,-1],[1,5,0,-1],[1,5,1,-1],[2,3,0,1],[2,3,1,1],[2,4,0,1],[2,4,1,1],[2,5,0,1],[2,5,1,1],[3,0,0,1]]},ORD=['Q','Q1','Q2','C','Dp','Qp','Dm','Qm'];
// The place where all choices for one problem (p, n, r) live. An object is {al,oc,e,i,o}; o is an object of Y_k at power i. An auxiliary is {al,aux:'Q'|'D',a,b}.
const world=(p,n,r)=>{const h=(p-1)/2,ga=T(h),E=n+ga,tau=r+ga,d=p===5?5:14,kOf=x=>LP[p][x.oc][0],pow=x=>mod(x.i+OM[p][x.al]+LP[p][x.oc][1]+x.e-tau,p)===0,sgn=x=>x.aux?sg(OM[p][x.al])*(x.aux==='Q'&&x.a<0?1:-1)*sg(x.a+x.b)*((x.aux==='D')!==(mod(tau-OM[p][x.al],p)===0)?-1:1):sg(OM[p][x.al])*LP[p][x.oc][3]*(x.e?-1:1)*signY(x.o);
 const ends=(m,l,k)=>[rank(l)+k*m,rank(l)+k*(1-m)],isEnd=x=>{const [lo,hi]=ends(x.o.m,x.o.l,kOf(x));return x.e?x.i===hi-1:x.i===lo};
 const A=x=>({...x,o:match(kOf(x),x.i,E,x.o)}),B=x=>x.e?{...x,e:0,i:x.i+1}:{...x,e:1,i:x.i-1},AB=x=>splice(x,A,y=>y.o.tag||isEnd(y),B);
 const balanced=(al,f,a,b)=>{const v=mod(tau-OM[p][al],p),O=a===b?[[a,b]]:[[Math.min(a,b),Math.max(a,b)],[Math.max(a,b),Math.min(a,b)]],S=[];for(const [x,y] of O){if(p===7&&(v===0||v===3))S.push({al,aux:f===Q?'Q':'D',a:x,b:y});LP[p].forEach(([k],oc)=>[0,1].forEach(e=>ORD.forEach(tag=>{const t=TAG[tag];if(t.k!==k||t.f!==f)return;for(let c=0;c<(t.twice?2:1);c++){const z={al,oc,e,i:t.pow(x,y),o:{tag,a:x,b:y,d:c}};if(pow(z))S.push(z)}})))}return S};
 const same=(x,y)=>x.aux||y.aux?x.aux===y.aux&&x.al===y.al&&x.a===y.a&&x.b===y.b:x.al===y.al&&x.oc===y.oc&&x.e===y.e&&x.i===y.i&&key(x.o)===key(y.o);
 const byOrder=(S,s,x,eq)=>{const P=S.filter(y=>s(y)>0),M=S.filter(y=>s(y)<0);if(P.length!==M.length)throw Error('not balanced');const j=P.findIndex(y=>eq(y,x));if(j>=0)return M[j];return P[M.findIndex(y=>eq(y,x))]};
 const lat=x=>{const f=x.aux?(x.aux==='Q'?Q:D):TAG[x.o.tag].f,[a,b]=x.aux?[x.a,x.b]:[x.o.a,x.o.b];return byOrder(balanced(x.al,f,a,b),sgn,x,same)};
 const aux=x=>{let q=x.aux==='Q'?null:{a:x.a,b:x.b},w=x.aux==='Q'?one(x.a-x.b,E,{tag:'Q',a:x.a,b:x.b,d:0}):null,i=x.a-x.b;for(let n=0;n<1e6;n++){if(w){if(w.tag)return{al:x.al,aux:'Q',a:w.a,b:w.b};q={m:w.m,j:i-rank(w.l),l:w.l};w=null}const z=bridge(q);if('a' in z)return{al:x.al,aux:'D',a:z.a,b:z.b};i=rank(z.l)+z.j;w=one(i,E,{m:z.m,l:z.l,d:0})}throw Error('aux')};
 const L=x=>splice(x,lat,y=>!y.aux,aux),H=x=>splice(x,AB,y=>!y.o.tag,L);
 const delta=m=>mod(m-h,p)===0?1:mod(m-1+h,p)===0?-1:0,marked=(m,l)=>delta(m)&&(mod(rank(l)-r,p)===0||mod(rank(l)-r-1,p)===0);
 const here=(m,l)=>{const S=[];if(marked(m,l)){const s=sg(m)*delta(m)*(mod(rank(l)-r,p)===0?1:-1);for(let c=0;c<d;c++)S.push({mark:c,m,l,s})}OM[p].forEach((_,al)=>LP[p].forEach(([k],oc)=>[0,1].forEach(e=>{for(let c=0;c<(k===3?2:1);c++){const [lo,hi]=ends(m,l,k),x={al,oc,e,i:e?hi-1:lo,o:{m,l,d:c}};if(pow(x))S.push(x)}})));return S};
 const eq=(x,y)=>'mark' in x||'mark' in y?x.mark===y.mark:same(x,y),local=x=>{const [m,l]='mark' in x?[x.m,x.l]:[x.o.m,x.o.l];return byOrder(here(m,l),y=>'mark' in y?y.s:sgn(y),x,eq)};
 return{p,n,r,h,E,tau,d,H,local,here,sgn,AB,A,B,L,lat,m0:1-h}};
// Theorem 1.2: the wire from (l, port) on either side of the classes r and r + 1. trace collects the outer walk.
function wire(p,n,r,l,port,trace){const w=world(p,n,r);let x={mark:port,m:w.m0,l};trace?.push({x,by:null});for(let q=0;q<1e6;q++){x=w.local(x);trace?.push({x,by:'L'});if('mark' in x){if(x.m===w.m0)return[x.l,x.mark];const [l2,c]=wire(p,sum(x.l),r,x.l,x.mark);x={mark:c,m:x.m,l:l2};trace?.push({x,by:'lower'});continue}x=w.H(x);trace?.push({x,by:'H'})}throw Error('wire')}
function triples(N){const out=[];for(let m=0;T(m)<=N;m--)for(const l of partitions(N-T(m)))for(let j=m;j<=-m;j++)out.push({m,j,l});return out}
const points=(f,N,c)=>{const out=[],B=2*N+1;for(let a=-B;a<=B;a++)for(let b=-B;b<=B;b++)if((!c||cone(a,b))&&f(a,b)===N)out.push([a,b]);return out};
const X={T,sg,rank,flip,Q,D,cone,partitions,TAG,signY,energy,key,Y,colrow,rowcol,border,first,second,shift,theta,one,franklin,pent,split,unite,bridge,triples,points,span,sum,mod,drop,lift,weighted,flat,match,world,wire,OM,LP};
if(typeof module!=='undefined')module.exports=X;else root.OPACWALK=X;
})(typeof window==='undefined'?globalThis:window);
