// Checks for the notes on every sentence of stanley-18 (Lesnevich). node stanley-18.js
// It runs the calculating part of the page's own pictures file and tests the statements and examples of the paper.
const fs=require('fs'),path=require('path'),assert=require('assert');let done=0;const ok=(v,m)=>{assert(v,m);done++},eq=(a,b,m)=>ok(JSON.stringify(a)===JSON.stringify(b),(m||'')+' '+JSON.stringify(a)+' / '+JSON.stringify(b));
const src=fs.readFileSync(path.join(__dirname,'../../../../assets/papers/stanley-18-viz.js'),'utf8'),nul=()=>{},window={};
new Function('window','W',src)(window,{widget:nul,clip:nul});const S=window.STANLEY18,{SK,idx,hat,hess,fits,cutJ,zeros,kostka,tabs,permS,subsets,gamma,gammaH,eta,phi,chi,inner,inEta,at,type,zed,csize,classes,parts,binom,inv}=S,sum=a=>a.reduce((x,y)=>x+y,0),pw=s=>[...s].map(Number);
// Example 2.1 and Lemma 2.2
eq(tabs([6,1,1],[2,2,3,1]).length,3);for(let N=2;N<8;N++)for(let k=0;k<N;k++)for(const c of parts(N))eq(kostka([N-k,...Array(k).fill(1)],c),binom(c.length-1,k));
for(const l of parts(10))eq(kostka(l,[4,2,3,1]),tabs(l,[1,2,3,4]).length);eq(tabs([4,3],[2,2,1,2]).length,4);
// characters: orthogonality, dual families, values used in the notes
for(const n of [2,3,4]){const P=parts(n);P.forEach(a=>P.forEach(b=>{ok(Math.abs(inner(chi(a),chi(b),n)-+(a===b))<1e-6);ok(Math.abs(inner(eta(a),phi(b),n)-+(a===b))<1e-6)}));P.forEach(t=>ok(csize(t)===permS(n).filter(w=>type(w).join()===t.join()).length))}
eq(phi([2,1]),[0,2,-3]);eq(eta([2,1]),[3,1,0]);eq(phi([3]),[0,0,3]);eq(zed([2,2]),8);
// Example 2.6
const X=SK('222/1'),so=L=>L.map(([l,v])=>l.join('')+':'+v).sort();eq(so(S.expandS(X,chi([1,1,1]))),['221:1']);eq(so(S.expandS(X,chi([2,1]))),['221:2','311:2','32:4','41:3','5:1']);eq(so(S.expandS(X,phi([2,1]))),['311:2','32:4','41:3','5:1']);eq(S.expandH(X,phi([2,1])).map(x=>x.join(':')).sort(),['311:2','32:2','41:-3']);eq(hat(X,[2,1,3]),[3,0,2]);
// Example 2.11: the rule gives h6, h7 in row 1 and h2 at the end of row 4
const Y=SK('32211/0');eq([1,2,3,4,5].map(j=>idx(Y,1,j)),[3,4,5,6,7]);eq(idx(Y,4,5),2);eq(hess(Y),[3,3,4,5,5]);ok(permS(5).filter(w=>fits(hess(Y),w)).length===24);
// Examples 2.13 and 2.15: 3241 has loops 3 and 1, so the last two values are 12 and 8
const h=[3,3,4,4];ok(fits(h,[1,2,3,4])&&fits(h,[3,1,4,2])&&!fits(h,[3,4,1,2]));eq(type([3,2,4,1]),[3,1]);eq(gammaH(h),[24,16,8,12,8]);eq(so(inEta(gammaH(h))),['31:4','4:8']);
// Lemma 2.12, Theorem 4.2, Corollary 4.3 with multiplicities, for all small shapes without empty rows
const down=(n,a,b)=>n?Array.from({length:b-a+1},(_,i)=>b-i).flatMap(x=>down(n-1,a,x).map(r=>[x,...r])):[[]];let cases=0;
for(const [n,w] of [[2,4],[3,3],[4,2],[4,3]])for(const mu of down(n,1,w))for(const nu of down(n,0,w-1)){if(!mu.every((m,i)=>m>nu[i]))continue;const T={n,mu,nu,N:sum(mu)-sum(nu)},H=hess(T);ok(H.every((v,i)=>v>=i+1&&(!i||v>=H[i-1])));for(const p of permS(n)){ok(hat(T,p).every(x=>x>=0)===fits(H,p));if(fits(H,p))ok(!zeros(T,p).includes(n))}
 for(let k=0;k<Math.min(n,T.N);k++){const th=[T.N-k,...Array(k).fill(1)],J=subsets(n-1,k),C=J.map(j=>cutJ(T,j));C.forEach(c=>ok(c.every((v,i)=>v>=i+1&&(!i||v>=c[i-1]))));for(const p of permS(n)){eq(C.filter(c=>fits(c,p)).length,kostka(th,hat(T,p)));cases++}
  const G=gamma(th,T),Q=C.map(gammaH);eq(G,G.map((_,i)=>sum(Q.map(q=>q[i]))));const a=[...Array(n-1).keys()].filter(i=>idx(T,H[i],i+1)>0).length;C.forEach(c=>eq(C.filter(d=>d.join()===c.join()).length,binom(a,k-c.filter((v,i)=>v!==H[i]).length)))}
 // thin staircases and boxes: a step of 3 needs a box with 4 rows and 3 columns
 ok(H.some((v,i)=>v-i-1>2)===!!S.boxIn(T,4,3));if(!S.boxIn(T,3,3))ok(!S.boxIn(T,4,3))}
// Examples 4.4 and 4.7
const Z=SK('3331/11');eq(hess(Z),h);eq(subsets(3,2).map(j=>cutJ(Z,j).join('')),['2344','2334','3334']);eq(gamma([6,1,1],Z),[72,32,8,15,4]);eq(so(inEta(gamma([6,1,1],Z))),['211:1','22:2','31:11','4:4']);
const ab=h=>h[0]===h.length||h[h[0]]===h.length,all4=[1,2,3,4];for(const [k,v,a] of [['3331/11','2334',0],['4321/0','2334',0],['2211/11','1234',0],['4444/1','3444',1],['6544/21','2444',1],['2222/0','2344',1]]){eq(cutJ(SK(k),all4).join(''),v);eq(+ab(cutJ(SK(k),all4)),a)}
// Section 3: empty row, more objects, order of the pieces, product of the pieces
const pad=(k,n)=>{const T=SK(k);return{n,mu:[...T.mu,0,0].slice(0,n),nu:[...T.nu,0,0].slice(0,n),N:T.N}};for(const t of parts(7)){eq(gamma(t,SK('54221/322')),gamma(t,pad('5421/32',5)),'empty');eq(gamma(t,SK('5421/32')),gamma(t,SK('5432/331')),'order')}
for(const k of ['222/1','32/1','21/0'])for(const t of parts(SK(k).N)){const n=SK(k).n,A=gamma(t,SK(k)),B=gamma(t,pad(k,n+1));classes(n+1).forEach((T,i)=>{const m=T.filter(x=>x===1).length,o=m?classes(n).findIndex(q=>q.join()===T.slice(0,-1).join()):-1;eq(B[i],o<0?0:A[o]*m)})}
{const A=gammaH([2,2]),v=classes(4).map(T=>{let s=0;for(const w of permS(4))if(type(w).join()===T.join()&&w[0]<3&&w[1]<3)s+=at(A,w.slice(0,2))*at(A,w.slice(2).map(x=>x-2));return s*zed(T)/4});eq(v,[24,8,8,0,0]);eq(gammaH(hess(SK('5421/32'))),v)}
for(const p of permS(4))if(hat(SK('5421/32'),p).every(x=>x>=0))ok(p[0]<3&&p[1]<3);
{const sg=[3,4,1,2],si=inv(sg);for(const p of ['1234','2134','1243','2143'].map(pw)){const u=[1,2,3,4].map(x=>sg[p[si[x-1]-1]-1]),a=hat(SK('5421/32'),p),b=hat(SK('5432/331'),u);a.forEach((v,i)=>eq(v,b[sg[i]-1]))}}
eq(hat(SK('5421/32'),[2,1,4,3]),[4,0,3,0]);eq(hat(SK('54221/322'),[2,1,3,5,4]),[4,0,0,3,0]);
console.log('all:',done,'- shuffles compared in Theorem 4.2:',cases);
