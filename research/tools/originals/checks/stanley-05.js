// Checks for the notes on every sentence of stanley-05 (Doolittle and Goeckner). node stanley-05.js
// It runs the calculating part of the page's own pictures file and compares it with the paper and with separate calculations.
const fs=require('fs'),path=require('path'),assert=require('assert');let done=0;const ok=(v,m)=>{assert(v,m);done++},eq=(a,b,m)=>ok(JSON.stringify(a)===JSON.stringify(b),(m||'')+' '+JSON.stringify(a)+' / '+JSON.stringify(b));
const src=fs.readFileSync(path.join(__dirname,'../../../../assets/papers/stanley-05-viz.js'),'utf8'),nul=()=>{},window={};
new Function('window','W',src)(window,{widget:nul,clip:nul});const S=window.STANLEY05,{shape,fvec,fold,betti,link,blocks,solve,close,facets,minus,less,inside,join,block}=S;
// the shapes of the paper
eq(fvec(shape('sigma')),[1,6,14,14,5]);eq(fvec(shape('ups')),[1,6,9,4]);eq(shape('psi').length,20);ok(fold(shape('sigma'))===2&&fold(shape('ups'))===2);ok(solve(shape('psi'),2,false)===null);
eq(fvec(shape('gamma')),[1,8,22,24,9]);eq(fvec(shape('delta')),[1,12,60,88,39]);ok(shape('delta').length===200&&fold(shape('gamma'))===2&&fold(shape('delta'))===2);eq(shape('delta').filter(s=>inside(s,'ABCDEFGH')),shape('gamma'));
eq([0,...fvec(shape('phi')).slice(1)],[0,4,38,64,30]);ok(shape('phi').length===136);const phi=shape('phi');ok(shape('gamma').filter(s=>phi.some(t=>inside(s,t))).length===43);
eq(S.fOmega(3),[1,20,136,216,99]);eq(S.conv(S.pw(2),[1,18,99]),[1,20,136,216,99]);eq(S.conv(S.pw(2),[0,4,30]),[0,4,38,64,30]);ok(S.fOmega(17).reduce((a,b)=>a+b)===2376);
// six copies of Psi: disjoint, incomparable, and 16 other faces
const cop=S.PAIRS.map(p=>{const [a,b]=p.split(' '),U=close([...S.STRIP[p].split(' '),join(a,S.TIP[a]),join(b,S.TIP[b])]);return minus(close(S.ROWS[p].split(' ')),U)});cop.forEach(c=>eq(c.length,20));ok(new Set(cop.flat()).size===120);cop.forEach((c,i)=>cop.forEach((d,j)=>{if(i!==j)ok(!c.some(x=>d.some(y=>inside(x,y))))}));
{const H=new Set(cop.flat()),R=phi.filter(s=>!H.has(s)).sort();eq(R,['AB CD EF GH'.split(' ').flatMap(e=>block(S.TIP[e],join(e,S.TIP[e])))].flat().sort())}
// the reason for Psi: 134 and 135 allow one block, then 23 is lost
{const B=blocks(shape('psi'),2);eq(B.filter(b=>b.includes('134')).map(b=>b[0]+'-'+b[3]),['13-1234']);eq(B.filter(b=>b.includes('135')&&!b.includes('13')).map(b=>b[0]+'-'+b[3]),['35-1235']);const u=new Set([...block('13','1234'),...block('35','1235')]);ok(!B.some(b=>b.includes('23')&&!b.some(x=>u.has(x))))}
// the weights of Omega 3: every block has a sum of at least 0, all faces together -2
{const O=S.OM,K=a=>a.join(),H=new Map(O.map(a=>[K(a),S.wt(a)]));ok(O.length===472&&[...H.values()].filter(v=>v>0).length===235);let n=0;for(const a of O)for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++){const x=a.filter((_,q)=>q!==i),y=a.filter((_,q)=>q!==j),z=a.filter((_,q)=>q!==i&&q!==j);ok(H.get(K(a))+H.get(K(x))+H.get(K(y))+H.get(K(z))>=0);n++}ok(n===1378);
 for(let v=0;v<20;v++)ok(O.some(a=>a.length===1&&a[0]===v))}
// small shapes: folds, blocks whose bottoms form a complex
for(const [k,f] of Object.entries({tri:3,two:2,fan:2,bow:1,path:1,hollow:0,square:0,sub:1}))eq(fold(shape(k)),f,k);
for(const [k,r] of [['tri',1],['two',1],['two',2],['path',1],['fan',2],['ups',2],['sigma',2]]){const B=solve(shape(k),r,true),m=new Set(B.map(b=>b[0]));ok(B.flat().length===shape(k).length&&new Set(B.flat()).size===shape(k).length&&[...m].every(b=>[...b].every(c=>m.has(less(b,c)))),k)}
ok(!!solve(shape('gamma'),2,false)&&!!solve(shape('delta'),2,false));eq(link(shape('two'),'2').sort(),['','1','13','3','34','4']);
// shifted shapes: a random matrix over a prime field, computed here
const P=1000003n,md=a=>((a%P)+P)%P,inv=a=>{let r=1n,e=P-2n;a=md(a);while(e){if(e&1n)r=r*a%P;a=a*a%P;e>>=1n}return r},subs=(n,k)=>k?subs(n,k-1).flatMap(s=>Array.from({length:n-(s.at(-1)||0)},(_,i)=>[...s,(s.at(-1)||0)+1+i])):[[]];let sd=7n;let ct=0n;const rnd=()=>sd=md(sd*sd+48271n*sd+(++ct)**3n);
const det=M=>{M=M.map(r=>r.slice());let d=1n;for(let i=0;i<M.length;i++){const p=M.findIndex((r,j)=>j>=i&&r[i]);if(p<0)return 0n;if(p!==i){[M[i],M[p]]=[M[p],M[i]];d=-d}d=md(d*M[i][i]);const q=inv(M[i][i]);for(let r=i+1;r<M.length;r++){const f=M[r][i]*q%P;if(f)M[r]=M[r].map((a,c)=>md(a-f*M[i][c]))}}return md(d)};
for(const k in S.SHF){const F=shape(k),V=F.filter(s=>s.length===1),n=V.length,A=V.map(()=>V.map(rnd)),out=[];for(let z=1;z<=Math.max(...F.map(s=>s.length));z++){const G=F.filter(s=>s.length===z).map(s=>[...s].map(c=>V.indexOf(c))),piv=[];for(const T of subs(n,z).sort((a,b)=>{for(let i=0;i<z;i++)if(a[i]!==b[i])return a[i]-b[i];return 0})){let r=G.map(g=>det(T.map(i=>g.map(j=>A[i-1][j]))));for(const [c,p] of piv)if(r[c]){const q=r[c];r=r.map((a,i)=>md(a-q*p[i]))}const c=r.findIndex(a=>a);if(c>=0){const q=inv(r[c]);piv.push([c,r.map(a=>a*q%P)]);out.push(T.join(''))}}}eq(facets(out).sort(),S.SHF[k].slice().sort(),'shifted '+k);eq(fvec(close(S.SHF[k])),fvec(shape(k)))}
// the layers of Theorem 4.2 and the trees of Theorem 4.5
const cx=A=>{const H=new Set(A);return A.every(s=>[...s].every(c=>H.has(less(s,c))))},ini=T=>{let i=0;while(T.includes(String(i+1)))i++;return i};
for(const k in S.LAY)S.LAY[k].forEach((_,r)=>{const L=S.level(k,r),{B,P,low,top}=S.lay(k,r);eq([...low,...B,...top].sort(),L.slice().sort(),k+r);ok(cx(low)&&cx([...low,...B])&&P.every(([a,b])=>b.length===a.length+1&&inside(a,b)));eq(B.map(b=>b.length+r).sort(),S.SHF[k].filter(T=>ini(T)===r).map(T=>T.length).sort(),'Betti '+k+r)});
for(const k of ['two','path','fan','bow','ups','sigma'])for(let n=0;n<=fold(shape(k));n++){const T=S.grow(k,n);ok([...T.values()].every(f=>f.length===2**n)&&[...T.values()].flat().length===shape(k).length);eq([...T.keys()].sort(),S.level(k,n).slice().sort());if(n===fold(shape(k))){const {low,B}=S.lay(k,n);ok(low.length+B.length<T.size,'the printed formula leaves out partners')}}
// stacked shapes: the cutting rule in the activity gives a complex, the opposite rule does not always
let seed=5;const R=n=>{seed=(seed*16807)%2147483647;return seed%n};let other=0;for(let z=0;z<4000;z++){const d=2+R(3),k=1+R(d),F=[[...Array(d+1).keys()]],N=[null],j=2+R(5);for(let i=1;i<j;i++){const g=F[R(F.length)],y=g[R(g.length)];F.push([...g.filter(v=>v!==y),d+i]);N.push(d+i)}
 for(const way of [0,1]){const M=new Set();F.forEach((T,i)=>{const r=T.filter(v=>v!==N[i]).sort((a,b)=>a-b),q=way?r.slice(0,r.length-k):r.slice(k);for(let m=0;m<2**q.length;m++)M.add([...(i?[N[i]]:[]),...q.filter((_,x)=>m>>x&1)].sort((a,b)=>a-b).join())});const good=[...M].every(s=>{const a=s?s.split(','):[];return a.every((_,x)=>M.has(a.filter((_,y)=>y!==x).join()))});if(!way)ok(good);else if(!good)other++}}ok(other>0);
for(let d=1;d<5;d++)for(let j=1;j<9;j++){const a=S.pw(d+1),b=[0,...S.pw(d)].map(v=>v*(j-1));eq(a.map((v,i)=>v+b[i]),S.conv(S.pw(d),[1,j]))}
{const w=close(['127','237','347','457','567','167']);eq(fvec(w),[1,7,12,6]);eq(fold(w),1)}
{const T=S.DE,n=t=>T.filter(f=>inside(t,f)).length;ok(n('ABC')===3&&S.GA.filter(f=>inside('ABC',f)).length===2)}
console.log('all:',done,'- opposite cutting rule fails in',other,'of 4000');
