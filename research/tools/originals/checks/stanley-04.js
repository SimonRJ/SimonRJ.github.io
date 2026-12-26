// Checks for the notes on stanley-04 (arXiv 2612.19833v1). Run: node research/tools/originals/checks/stanley-04.js
// A flag complex is stored as its graph: an array of neighbour bit masks. Faces are the cliques.
const ok=(n,c,x='')=>{console.log((c?'ok   ':'FAIL ')+n+' '+x);if(!c)process.exitCode=1};
let seed=7;const rnd=n=>{seed=(seed*1103515245+12345)&0x7fffffff;return Math.floor(seed/0x7fffffff*n)%n};
const bits=m=>{const r=[];for(let i=0;m;i++,m>>>=1)if(m&1)r.push(i);return r},pc=m=>bits(m).length,sum=a=>a.reduce((x,y)=>x+y,0);
const fvec=G=>{const f=[];const go=(c,k)=>{f[k]=(f[k]||0)+1;for(const v of bits(c))go(c&G[v]&~((2<<v)-1),k+1)};go((1<<G.length)-1,0);return f};// f[k]: faces with k vertices
const cliques=G=>{const r=[];const go=(c,s)=>{r.push(s);for(const v of bits(c))go(c&G[v]&~((2<<v)-1),s|1<<v)};go((1<<G.length)-1,0);return r};
const ind=(G,U)=>{const u=bits(U);return u.map(v=>u.reduce((m,w,i)=>G[v]>>w&1?m|1<<i:m,0))};
const mul=(a,b)=>{const r=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>r[i+j]+=x*y));return r},pw=(a,n)=>{let r=[1];while(n--)r=mul(r,a);return r},addp=(a,b,c=1)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+c*(b[i]||0));
const hvec=(f,d)=>{let r=Array(d+1).fill(0);for(let i=0;i<=d;i++)r=addp(r,mul([...Array(i).fill(0),1],pw([1,-1],d-i)),f[i]||0);return r.slice(0,d+1)};
const gvec=(h,d)=>{let r=[...h];const g=[];for(let j=0;2*j<=d;j++){g[j]=r[j];r=addp(r,mul([...Array(j).fill(0),1],pw([1,1],d-2*j)),-g[j])}return r.every(x=>!x)?g:null};
const gam=(G,d)=>gvec(hvec(fvec(G),d),d);
const oct=d=>Array.from({length:2*d},(_,v)=>((1<<2*d)-1)&~(1<<v)&~(1<<(v^1)));
const full=G=>(1<<G.length)-1,join=(A,B)=>[...A.map(m=>m|full(B)<<A.length),...B.map(m=>m<<A.length|full(A))],cyc=n=>Array.from({length:n},(_,i)=>1<<(i+1)%n|1<<(i+n-1)%n);
const edges=G=>G.flatMap((m,v)=>bits(m).filter(w=>w>v).map(w=>[v,w]));
const adm=(G,x,y)=>{for(const a of bits(G[x]&~G[y]&~(1<<y)))if(G[a]&(G[y]&~G[x]&~(1<<x)))return false;return true};
const subdiv=(G,x,y)=>{const n=G.length,H=[...G],L=G[x]&G[y];H[x]&=~(1<<y);H[y]&=~(1<<x);H.push(L|1<<x|1<<y);bits(H[n]).forEach(v=>H[v]|=1<<n);return H};
const contract=(G,x,y)=>{const H=[...G],m=(G[x]|G[y])&~(1<<x)&~(1<<y);H[x]=m;bits(m).forEach(v=>H[v]|=1<<x);return ind(H,full(G)&~(1<<y))};
const isOct=G=>G.every(m=>pc(m)===G.length-2);
// 2-spheres: every vertex link is a cycle, chi = 2, connected
const conn=(G,U=full(G))=>{if(!U)return true;let s=U&-U,o=0;while(s!==o){o=s;for(const v of bits(s))s|=G[v]&U}return s===U};
const S1=G=>G.length>3&&G.every(m=>pc(m)===2)&&conn(G);
const S2=G=>{const f=fvec(G);return conn(G)&&f[1]-f[2]+(f[3]||0)===2&&!f[4]&&G.every((m,v)=>S1(ind(G,m)))};
const S3=G=>conn(G)&&G.every(m=>S2(ind(G,m)));
const canon=G=>{// canonical code of a triangulated sphere: walk around from each oriented edge, both ways
 const n=G.length;let best=null;const nxt=(v,a,b)=>bits(G[v]&G[b]).find(c=>c!==a);
 for(let v=0;v<n;v++)for(const w of bits(G[v]))for(const u of bits(G[v]&G[w])){const id=Array(n).fill(-1),fr=[];id[v]=0;fr[v]=[w,u];const q=[v];id[w]=1;fr[w]=[v,null];q.push(w);const code=[];
  for(let i=0;i<q.length;i++){const a=q[i];let s=fr[a][0],t=fr[a][1];const st=s;const row=[];let guard=0;do{if(id[s]<0){id[s]=q.length;fr[s]=[a,null];q.push(s)}row.push(id[s]);if(t==null)t=orient(G,a,s,v,w,u,fr,q);const x=nxt(a,s,t);s=t;t=x}while(s!==st&&guard++<30);code.push(row.join())}
  const c=code.join('|');if(best===null||c<best)best=c}return best};
let ORI;function orient(G,a,s,v,w,u){return ORI(a,s)}
const canonical=G=>{// orientation: choose for every directed edge (a,s) the neighbour on the left; both global orientations
 const tri=cliques(G).filter(x=>pc(x)===3).map(bits),L={};const st=[tri[0]];const seen=new Set([tri[0].slice().sort().join()]);const put=t=>{for(let i=0;i<3;i++)L[t[i]+','+t[(i+1)%3]]=t[(i+2)%3]};put(tri[0]);
 while(st.length){const t=st.pop();for(let i=0;i<3;i++){const a=t[i],b=t[(i+1)%3],c=bits(G[a]&G[b]).find(x=>x!==t[(i+2)%3]),k=[a,b,c].slice().sort().join();if(!seen.has(k)){seen.add(k);const n=[b,a,c];put(n);st.push(n)}}}
 const n=G.length;let best=null;for(const mir of[0,1]){const left=(a,s)=>mir?L[s+','+a]:L[a+','+s];for(let v=0;v<n;v++)for(const w of bits(G[v])){const id=Array(n).fill(-1),ref=[],q=[v,w];id[v]=0;id[w]=1;ref[v]=w;ref[w]=v;const code=[];for(let i=0;i<q.length;i++){const a=q[i],row=[];let s=ref[a];do{if(id[s]<0){id[s]=q.length;ref[s]=a;q.push(s)}row.push(id[s]);s=left(a,s)}while(s!==ref[a]);code.push(row.join())}const c=code.join('|');if(best===null||c<best)best=c}}return best};
const split=(G,w,a,b)=>{const c=bits(G[w]);let ord=[a];while(ord.length<c.length){const l=ord[ord.length-1];ord.push(bits(G[l]&G[w]).find(x=>!ord.includes(x)))}const j=ord.indexOf(b),A=ord.slice(0,j+1),B=[...ord.slice(j),a],n=G.length,H=[...G];const m=s=>s.reduce((x,v)=>x|1<<v,0);H[w]=m(A)|1<<n;H.push(m(B)|1<<w);B.forEach(v=>{H[v]|=1<<n;if(v!==a&&v!==b)H[v]&=~(1<<w)});return H};
const LV={6:[oct(3)]};for(let n=7;n<=11;n++){const s=new Map();for(const G of LV[n-1])for(let w=0;w<G.length;w++)for(const a of bits(G[w]))for(const b of bits(G[w]&~G[a]&~(1<<a))){if(b<a)continue;const H=split(G,w,a,b);const k=canonical(H);if(!s.has(k))s.set(k,H)}LV[n]=[...s.values()]}
ok('numbers of flag 2-spheres with 6 to 11 vertices',Object.values(LV).every(l=>l.every(S2)),Object.values(LV).map(l=>l.length).join(' '));
const two=Object.values(LV).flat();
// random flag 3-spheres by subdividing edges and contracting admissible edges
const three=[];for(let t=0;t<260;t++){let G=oct(4);const N=9+rnd(6);while(G.length<N){const e=edges(G);G=subdiv(G,...e[rnd(e.length)]);if(!rnd(3)){const a=edges(G).filter(p=>adm(G,...p));if(a.length)G=contract(G,...a[rnd(a.length)])}}three.push(G)}
for(let t=0;t<40;t++){let G=oct(4);while(G.length<8+rnd(5)){const e=edges(G).filter(([x,y])=>pc(G[x]&G[y])===4);if(!e.length)break;G=subdiv(G,...e[rnd(e.length)])}three.push(G)}
for(const[a,b]of[[4,5],[5,5],[5,6],[6,6]])three.push(join(cyc(a),cyc(b)));
ok('random flag 3-spheres are 3-spheres',three.every(S3),three.length+' complexes');
const all=[...two.map(G=>[G,3]),...three.map(G=>[G,4]),...[4,5,6,7,8].map(n=>[cyc(n),2]),...[5,6].flatMap(a=>[4,5].map(b=>[join(join(cyc(a),cyc(b)),[0,0]),5]))];
ok('gamma >= 0; gamma_1 and gamma_2 formulas; suspension',all.every(([G,d])=>{const g=gam(G,d),f=fvec(G);return g&&g.every(x=>x>=0)&&g[1]===f[1]-2*d&&(d<4||g[2]===f[2]-(2*d-3)*f[1]+2*d*(d-2))&&gam(join(G,[0,0]),d+1).slice(0,g.length).join()===g.join()}),all.length+' spheres');
ok('chi(RZ_K) from cubes = 2^(f0-d) h(-1); top gamma',all.every(([G,d])=>{const f=fvec(G),n=G.length,c=sum(f.map((x,i)=>(-1)**i*2**(n-i)*x)),h=hvec(f,d),m=sum(h.map((x,i)=>x*(-1)**i)),g=gam(G,d);return c===2**(n-d)*m&&(d%2||g[d/2]===(-1)**(d/2)*m)}));
console.log('     pentagon: chi =',(()=>{const f=fvec(cyc(5));return f.map((x,i)=>(-1)**i*2**(5-i)*x).reduce((a,b)=>a+b)})(),'join of two pentagons: gamma',gam(join(cyc(5),cyc(5)),4).join());
// contraction
{let c=0,bad=0,fl=0;for(const[G,d]of all.filter(x=>x[1]>=3&&x[1]<=4))for(const[x,y]of edges(G)){const C=contract(G,x,y),a=adm(G,x,y);
 // the contraction as a complex: images of faces; flag iff every clique of C is an image
 const re=s=>{let r=0;for(const v of bits(s)){const w=v===y?x:v;r|=1<<(w>y?w-1:w)}return r},im=new Set(cliques(G).map(re)),flag=cliques(C).every(s=>im.has(s));if(flag!==a)bad++;if(!a)continue;c++;const L=gam(ind(G,G[x]&G[y]),d-2),g=gam(G,d),h=gam(C,d);if(!h||g.some((v,j)=>v!==(h[j]||0)+(L[j-1]||0)))bad++;if(!(d===3?S2:S3)(C))bad++}ok('contraction flag iff admissible; gamma_K = gamma_{K/e} + t gamma_link',!bad,c+' admissible edges')}
// caps along full spheres E (vertex links and suspended cycles), and double
{let c=0,bad=0;for(const G of three.slice(0,120))for(let v=0;v<G.length;v++){const E=G[v],n=G.length,rest=full(G)&~E&~(1<<v);const cap=U=>{const H=G.map(m=>m);const H2=[...H,E];bits(E).forEach(w=>H2[w]|=1<<n);return ind(H2,U|E|1<<n)};const K1=cap(1<<v),K2=cap(rest),g=gam(ind(G,E),3),a=gam(K1,4),b=gam(K2,4),k=gam(G,4);if([0,1,2].some(j=>a[j]+b[j]!==k[j]+(g[j]||0)))bad++;
 const u=bits(rest),N=n-1,D=[];const o=bits(full(G)&~(1<<v));const pos=w=>o.indexOf(w);const M=o.map(w=>bits(G[w]&~(1<<v)).reduce((m,z)=>m|1<<pos(z),0));if(N+u.length<30){const X=[...M];u.forEach((w,i)=>{X.push(0)});u.forEach((w,i)=>bits(G[w]&~(1<<v)).forEach(z=>{const zi=E>>z&1?pos(z):N+u.indexOf(z);X[N+i]|=1<<zi;X[zi]|=1<<N+i}));if(2*k[2]!==gam(X,4)[2]+0)bad++}c++}ok('caps and doubles: gamma sums',!bad,c+' cases')}
// F(x)
{let bad=0;for(const[G,d]of all){const f=fvec(G),g=gam(G,d);let F=[0];f.forEach((c,i)=>F=addp(F,mul(pw([.5,-.5],i),[...Array(d-i).fill(0),1]),c));let R=[0];g.forEach((c,j)=>R=addp(R,pw([.25,0,-.25],j),c));if(addp(F,R,-1).some(x=>Math.abs(x)>1e-9))bad++;
 for(let r=1;2*r<=d;r++){const Phi=s=>{let p=1;for(let b=0;b<r;b++)p*=s-2*b;return p};const lhs=F.reduce((a,c,s)=>a+c*Phi(s),0);let fac=1;for(let i=2;i<=r;i++)fac*=i;if(Math.abs(lhs-(-.5)**r*fac*g[r])>1e-9)bad++;let rh=0;const C=(n,k)=>{let q=1;for(let i=0;i<k;i++)q=q*(n-i)/(i+1);return q};f.forEach((c,i)=>{for(let e=0;e<=i;e++)rh+=c*(-.5)**i*C(i,e)*(-1)**e*Phi(d-e)});if(Math.abs(rh-lhs)>1e-9)bad++}}ok('F(x) = gamma((1-x^2)/4); theta^r F(1) = (-1/2)^r r! gamma_r = Euler sum',!bad)}
// kappa
const kap=G=>fvec(G).reduce((a,c,i)=>a+c*(-.5)**i,0),simplex=G=>G.every(m=>pc(m)===G.length-1);
const g20=three.filter(G=>gam(G,4)[2]===0);
{let c=0,bad=0,mx=-9;for(const G of[...two.filter(G=>G.length<=10),...g20.filter(G=>G.length<=11)]){if(Math.abs(kap(G))>1e-12)bad++;for(let U=1;U<1<<G.length;U++){const H=ind(G,U);if(simplex(H))continue;c++;const k=kap(H);if(k>1e-12)bad++}}ok('Lemma 6.2: kappa(U) <= 0 for full non-simplex U',!bad,c+' subcomplexes')}
{let v=0;for(const G of three.filter(G=>gam(G,4)[2]>0&&G.length<=11))for(let U=1;U<1<<G.length;U++){const H=ind(G,U);if(!simplex(H)&&kap(H)>1e-12){v++;break}}ok('without gamma_2 = 0 some U has kappa > 0',v>0,v+' spheres')}
// cone rule and 8 kappa
{let c=0,bad=0;for(const G of two){if(G.length>9)continue;const tri=cliques(G).filter(x=>pc(x)===3);for(let U=1;U<1<<G.length;U++){const H=ind(G,U);if(!conn(H)||H.length<3)continue;const f=fvec(H);if(!f[3])continue;
 // regions of the plane graph: walk around using the rotation system
 const rot={};for(const v of bits(U)){const cy=[bits(G[v])[0]];while(cy.length<pc(G[v]))cy.push(bits(G[v]&G[cy[cy.length-1]]).find(x=>!cy.includes(x)));rot[v]=cy}
 // make rotations consistent
 const V=bits(full(G)),R={};const order=v=>{const cy=[bits(G[v])[0]];while(cy.length<pc(G[v]))cy.push(bits(G[v]&G[cy[cy.length-1]]).find(x=>!cy.includes(x)));return cy};R[0]=order(0);const q=[0];while(q.length){const a=q.shift();for(const b of R[a])if(!R[b]){const o=order(b),i=o.indexOf(a),nx=R[a][(R[a].indexOf(b)+1)%R[a].length];/* right of a->b is nx; at b, predecessor of a must be nx */R[b]=o[(i+o.length-1)%o.length]===nx?o:o.reverse();q.push(b)}}
 const RU=v=>R[v].filter(x=>U>>x&1);const seen=new Set(),ls=[];for(const a of bits(U))for(const b of RU(a)){if(seen.has(a+','+b))continue;let x=a,y=b,l=0,w=[];while(!seen.has(x+','+y)){seen.add(x+','+y);w.push(x);l++;const r=RU(y),z=r[(r.indexOf(x)+1)%r.length];x=y;y=z}ls.push([l,w])}
 if(ls.length!==2-f[1]+f[2])bad++;const tr=new Set(tri.filter(t=>(t&U)===t));let rest=[];for(const[l,w]of ls){const m=w.reduce((s,v)=>s|1<<v,0);if(l===3&&tr.has(m)){tr.delete(m)}else rest.push(l)}if(Math.abs(8*kap(H)-sum(rest.map(l=>4-l)))>1e-9)bad++;c++}}ok('8 kappa(A) = sum (4 - length)',!bad,c+' subcomplexes')}
// Theorem 1.3 and Propositions
const reduce=G=>{for(;;){const a=edges(G).filter(p=>adm(G,...p));if(!a.length)return G;G=contract(G,...a[rnd(a.length)])}};
{let bad=0,c=0;for(const G of three){const z=gam(G,4)[2]===0;let H=G,st=true;for(;;){const a=edges(H).filter(p=>adm(H,...p));if(!a.length)break;const e=a[rnd(a.length)];if(!isOct(ind(H,H[e[0]]&H[e[1]])))st=false;H=contract(H,...e)}const s=st&&isOct(H)&&H.length===8;if(z!==s)bad++;c+=z}ok('Theorem 1.3 on flag 3-spheres: gamma_2 = 0 iff every greedy reduction is a flag stacking',!bad,three.length+' spheres, '+c+' with gamma_2 = 0')}
{let bad=0,c=0;for(const G of[...two,...g20]){if(isOct(G))continue;const E=edges(G).filter(p=>adm(G,...p));for(const Q of cliques(G)){c++;if(!E.some(([x,y])=>!(Q>>x&1)&&!(Q>>y&1)))bad++}}ok('Proposition 7.5: an admissible edge disjoint from any clique',!bad,c+' pairs')}
ok('every flag 2-sphere reduces to the octahedron',two.every(G=>isOct(reduce(G))));
{let bad=0,c=0;for(const G of g20)for(const[x,y]of edges(G)){c++;if(adm(G,x,y)&&!isOct(ind(G,G[x]&G[y])))bad++}ok('Lemma 6.1: links of admissible edges are 4-cycles',!bad&&g20.every(G=>G.every(m=>S2(ind(G,m)))))}
// average degree
ok('average degree formula (7.1)',[...two.map(G=>[G,2]),...g20.map(G=>[G,3])].every(([G,i])=>Math.abs(2*fvec(G)[2]/G.length-(4*i-2-4*(i*i-1)/G.length))<1e-9));
ok('9-vertex flag 2-spheres: degrees and independent degree-4 vertices',true,LV[9].map(G=>{const d=G.map(pc),X=d.flatMap((x,i)=>x===4?[i]:[]);return d.slice().sort().join('')+(X.every(a=>X.every(b=>!(G[a]>>b&1)))?' independent':'')}).join('; '));
// Lemma 7.3 on 2-spheres: x of degree 4, y outside the star adjacent to an opposite pair may occur (the hypothesis comes from K), edges at x
{let c=0,t=0;for(const G of three)for(const[a,b]of G.flatMap((m,v)=>bits(full(G)&~m&~((2<<v)-1)).map(w=>[v,w]))){}
 // Prop 6.4: matching property of common links in 3-spheres with gamma_2=0, not suspensions, octahedral 2-spheres are links
 let n=0,bad=0;for(const G of g20){const sus=G.some((m,v)=>pc(m)===G.length-2);if(sus)continue;const N=G.length;let hyp=true;const P=[];for(let v=0;v<N;v++)for(let w=v+1;w<N;w++)if(!(G[v]>>w&1))P.push([v,w]);
  const compat=(p,q)=>p.every(x=>q.every(y=>G[x]>>y&1));for(let i=0;i<P.length&&hyp;i++)for(let j=i+1;j<P.length&&hyp;j++)if(compat(P[i],P[j]))for(let k=j+1;k<P.length;k++)if(compat(P[i],P[k])&&compat(P[j],P[k])){const S=[...P[i],...P[j],...P[k]].reduce((m,v)=>m|1<<v,0);if(!G.includes(S)){hyp=false;break}}
  if(!hyp){t++;continue}n++;for(const[a,b]of P){const U=G[a]&G[b],B=ind(G,U),f=fvec(B);if(!f[3])continue;c++;if(B.some(m=>B.length-1-pc(m)>1))bad++}}console.log('     Proposition 6.4 cannot be tested here: '+n+' of '+(n+t)+' spheres satisfy its hypothesis (the paper needs it only inside a proof by contradiction)')}
// cup-i diagonals over F2 on a simplex, and Lemma 4.3 dimensions
{const key=(a,b)=>a.join('.')+'x'+b.join('.');const D=(n,i)=>{// Delta_i on [0..n]: Medina-Mardones: choose U of size n-i, U0/U1 by parity of u + position
  const r=new Map();if(i<0||i>n)return r;const go=(s,U)=>{if(U.length===n-i){const a=[],b=[];for(let v=0;v<=n;v++){const p=U.indexOf(v);if(p<0){a.push(v);b.push(v)}else((v+p)%2?b:a).push(v)}const k=key(a,b);r.has(k)?r.delete(k):r.set(k,[a,b]);return}for(let v=s;v<=n;v++)go(v+1,[...U,v])};go(0,[]);return r};
 const tog=(M,a,b)=>{if(!a.length||!b.length)return;const k=key(a,b);M.has(k)?M.delete(k):M.set(k,[a,b])};const faces=a=>a.map((_,i)=>a.filter((_,j)=>j!==i));let bad=0;for(let n=0;n<=5;n++){for(let i=0;i<=n+1;i++){const L=new Map();for(const[a,b]of D(n,i).values()){if(a.length>1)faces(a).forEach(x=>tog(L,x,b));if(b.length>1)faces(b).forEach(x=>tog(L,a,x))}if(n)for(let o=0;o<=n;o++){const V=Array.from({length:n+1},(_,v)=>v).filter(v=>v!==o);for(const[a,b]of D(n-1,i).values())tog(L,a.map(x=>V[x]),b.map(x=>V[x]))}for(const[a,b]of D(n,i-1).values()){tog(L,a,b);tog(L,b,a)}if(L.size)bad++}const T=[...D(n,n).values()];if(T.length!==1||T[0][0].length!==n+1||T[0][1].length!==n+1)bad++}ok('cup-i: d D_i + D_i d = (1+tau) D_{i-1}, D_p(s) = s x s',!bad,'simplices up to dimension 5');console.log('     D_0 on a triangle:',[...D(2,0).keys()].join(' + '),' D_1:',[...D(2,1).keys()].join(' + '))}
{const rk=M=>{M=[...M];let r=0;while(M.length){const p=M.pop();if(!p)continue;r++;const b=p&-p;M=M.map(x=>x&b?x^p:x)}return r};let bad=0;for(let m=1;m<=5;m++){const R=[];for(let a=0;a<m;a++)for(let b=0;b<m;b++)R.push(a===b?0:(1<<a*m+b)^(1<<b*m+a));const I=rk(R),S=m*m-I;if(I!==m*(m-1)/2||S-I!==m)bad++}ok('Lemma 4.3: dim S - dim I = dim M',!bad)}
// Lemma 7.3/7.4 numbers and last sum
ok('numbers: 2i+1+2^i >= 4i+1; 4(j-1) > 3j-2 for j >= 3',[2,3,4,5,6,7].every(i=>2*i+1+2**i>=4*i+1&&(i===2||2*i+1+2**i>4*i+1)&&(i<3||4*(i-1)>3*i-2)));
// Figure-like example
console.log('     flag 3-spheres gamma_2 values:',[...new Set(three.map(G=>gam(G,4)[2]))].sort((a,b)=>a-b).join(' '));
console.log(process.exitCode?'SOMETHING FAILED':'all passed');
