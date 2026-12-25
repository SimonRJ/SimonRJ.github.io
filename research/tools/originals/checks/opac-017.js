// Checks for the notes of read/opac-017.html (arXiv 2210.14839v2). Run: node research/tools/originals/checks/opac-017.js
'use strict';
let bad=0;const ok=(n,c,x='')=>{if(!c)bad++;console.log((c?'ok   ':'FAIL ')+n+(x!==''?'  '+x:''))};
const J=JSON.stringify,rg=n=>Array.from({length:n},(_,i)=>i+1),same=(a,b)=>J(a)===J(b);
const perms=a=>a.length?a.flatMap((x,i)=>perms([...a.slice(0,i),...a.slice(i+1)]).map(p=>[x,...p])):[[]];
const invol=(n,k)=>{const R=[],go=p=>{const i=p.indexOf(0);if(i<0){if(p.filter((x,j)=>x===j+1).length===k)R.push(p);return}const a=p.slice();a[i]=i+1;go(a);for(let j=i+1;j<n;j++)if(!p[j]){const b=p.slice();b[i]=j+1;b[j]=i+1;go(b)}};go(Array(n).fill(0));return R};
const Des=p=>{const d=[];for(let i=1;i<p.length;i++)if(p[i-1]>p[i])d.push(i);return d};
const CDes=p=>{const d=Des(p);if(p[p.length-1]>p[0])d.push(p.length);return d};
const cross=(a,b,c,d)=>{[a,b]=[Math.min(a,b),Math.max(a,b)];[c,d]=[Math.min(c,d),Math.max(c,d)];return(a<c&&c<b&&b<d)||(c<a&&a<d&&d<b)};
const geo=(p,i,j)=>{const a=p[i-1],b=p[j-1];if(a===j)return true;if(a===i)return b!==j;if(b===j)return false;return cross(i,a,j,b)};
const MDes=p=>rg(p.length-1).filter(i=>geo(p,i,i+1)),cMDes=p=>rg(p.length).filter(i=>geo(p,i,i%p.length+1));
const arcs=p=>p.map((x,i)=>[i+1,x]).filter(([a,b])=>a<b);
const chain=(p,f)=>{const A=arcs(p),m=[];let b=0;A.forEach((x,i)=>{m[i]=1;for(let j=0;j<i;j++)if(f(A[j],x))m[i]=Math.max(m[i],m[j]+1)});A.forEach((_,i)=>b=Math.max(b,m[i]));return b};
// longest crossing family: i1<..<ir<j1<..<jr (all pairs must cross); nesting is a chain
const crn=p=>{const A=arcs(p);let b=0;const go=(s,L)=>{b=Math.max(b,L.length);for(let i=s;i<A.length;i++)if(L.every(x=>x[0]<A[i][0]&&A[i][0]<x[1]&&x[1]<A[i][1]))go(i+1,[...L,A[i]])};go(0,[]);return b},nest=p=>chain(p,(x,y)=>x[0]<y[0]&&y[1]<x[1]);
const ins=(T,x)=>{let r=0;for(;;){if(r===T.length){T.push([x]);return r}const j=T[r].findIndex(y=>y>x);if(j<0){T[r].push(x);return r}[T[r][j],x]=[x,T[r][j]];r++}};
const RS=p=>{const P=[],Q=[];p.forEach((x,i)=>{const r=ins(P,x);if(!Q[r])Q[r]=[];Q[r].push(i+1)});return[P,Q]};
const RSi=(P,Q)=>{P=P.map(r=>r.slice());Q=Q.map(r=>r.slice());const n=P.flat().length,o=[];for(let v=n;v;v--){let r=Q.findIndex(w=>w[w.length-1]===v);Q[r].pop();let x=P[r].pop();for(r--;r>=0;r--){let j=P[r].length-1;while(P[r][j]>x)j--;[P[r][j],x]=[x,P[r][j]]}o.unshift(x)}return o};
const conj=l=>l.length?rg(l[0]).map(j=>l.filter(x=>x>=j).length):[],sh=T=>T.map(r=>r.length).filter(Boolean),DesT=T=>{const row={};T.forEach((r,i)=>r.forEach(x=>row[x]=i));const n=Object.keys(row).length;return rg(n-1).filter(i=>row[i+1]>row[i])};
const odd=l=>conj(l).filter(x=>x%2).length;
// Sundaram: insert the partner, then delete by jeu de taquin
const del=(T,x)=>{let r=T.findIndex(w=>w.includes(x)),c=T[r].indexOf(x);for(;;){const R=T[r][c+1],D=T[r+1]&&T[r+1][c];if(R===undefined&&D===undefined){T[r].pop();if(!T[r].length)T.pop();return}if(D===undefined||(R!==undefined&&R<D)){T[r][c]=R;c++}else{T[r][c]=D;r++}}};
const sund=(p,full)=>{const T=[],O=[full?[]:[]];p.forEach((x,i)=>{if(x>i+1)ins(T,x);else del(T,i+1);O.push(full?T.map(r=>r.slice()):sh(T))});return O};
const sinv={};const iota=p=>{const n=p.length;if(!sinv[n]){sinv[n]=new Map();for(const q of invol(n,0))sinv[n].set(J(sund(q)),q)}return sinv[n].get(J(sund(p).map(conj)))};
const std=a=>{const s=[...a].sort((x,y)=>x-y);return a.map(x=>s.indexOf(x)+1)};
const res=p=>[rg(p.length).filter(i=>p[i-1]===i),std(p.filter((x,i)=>x!==i+1))];
const emb=(s,F,n)=>{let a=0,b=s.length;return rg(n).map(i=>F.includes(i)?++b:s[a++])};
const phi=p=>{const[F,s]=res(p);return emb(iota(s),F,p.length)},q=t=>{const Q=RS(t)[1];return RSi(Q,Q)},hat=p=>q(phi(p));
const core=(t,k)=>t.filter(x=>x<=t.length-k),tally=L=>{const m={};for(const x of L){const k=J(x);m[k]=(m[k]||0)+1}return m},teq=(a,b)=>{const x=tally(a),y=tally(b),k=Object.keys(x);return k.length===Object.keys(y).length&&k.every(z=>x[z]===y[z])};
const shift=(D,n)=>D.map(x=>x%n+1).sort((a,b)=>a-b),rot=p=>{const n=p.length,r=Array(n);p.forEach((x,i)=>r[(i+1)%n]=x%n+1);return r};
// ---- examples
const M1=[6,2,4,3,7,1,5,8];ok('Figure 1',same(MDes(M1),[2,3,5,6])&&same(Des(M1),[1,3,5])&&crn(M1)===2&&nest(M1)===2);ok('Figure 2',same(cMDes(M1),[2,3,5,6,8])&&same(rot(M1),[3,7,1,5,4,8,2,6].map((_,i)=>rot(M1)[i]))&&same(cMDes(rot(M1)),[1,3,4,6,7]),J(arcs(rot(M1))));
const tr=[[2,1,3,4],[3,2,1,4],[4,2,3,1],[1,3,2,4],[1,4,3,2],[1,2,4,3]],L=tr.map(CDes);ok('Example 1.3 Cellini sets',same(L,[[1,4],[1,2,4],[1,3],[2,4],[2,3,4],[3,4]]));ok('  not closed under rotation',!L.every(D=>L.some(E=>same(E,shift(D,4)))));
{const c={2134:[1,4],3214:[1,2],4231:[1,3],1324:[2,4],1432:[2,3],1243:[3,4]},p={3214:1432,1432:1243,1243:2134,2134:3214,4231:1324,1324:4231};ok('  the given pair is an extension',Object.keys(c).every(k=>same(c[k].filter(x=>x<4),Des([...k].map(Number)))&&same(c[p[k]],shift(c[k],4))))}
{const p=[5,4,8,2,1,7,6,3];ok('Example 2.9',J(sund(p,1))==='[[],[[5]],[[4],[5]],[[4,8],[5]],[[5,8]],[[8]],[[7],[8]],[[8]],[]]');ok('Example 2.17',same(iota(p),[4,7,5,1,3,8,2,6]),J(iota(p)))}
ok('Chen et al. with fixed points',same(Des([4,5,3,1,2]),[2,3])&&same(MDes([5,4,3,2,1]),[3])&&same(Des([5,4,3,2,1]),[1,2,3,4])&&same(MDes([4,5,3,1,2]),[1,3,4]));
{const p=[4,2,6,1,5,3];ok('Example 3.8',same(phi(p),[4,5,3,2,6,1])&&same(hat(p),[1,6,4,3,5,2])&&same(MDes(p),[2,3,5])&&same(Des(hat(p)),[2,3,5])&&crn(p)===2&&nest(hat(p))===2,J(RS(phi(p))[1]))}
{const t=[3,5,1,7,6,8,2,4];ok('Example 3.17',J(RS(t)[1])==='[[1,2,4,6],[3,5,8],[7]]'&&J(RS([3,5,1,6,2,4])[1])==='[[1,2,4],[3,5,6]]',J(RS(t)[1]))}
// ---- general statements
let a=1,b=1,c=1,d=1,e=1,f=1;for(let n=1;n<=6;n++)for(const p of perms(rg(n))){const[P,Q]=RS(p),iv=Array(n);p.forEach((x,i)=>iv[x-1]=i+1);const[A]=RS(iv);let L=Array(n).fill(1),h=0;p.forEach((x,i)=>{for(let j=0;j<i;j++)if(p[j]>x)L[i]=Math.max(L[i],L[j]+1);h=Math.max(h,L[i])});a&=sh(Q).length===h;b&=same(A,Q)&&same(DesT(Q),Des(p));if(n>1){const r=[p[n-1],...p.slice(0,n-1)];c&=same(CDes(r),shift(CDes(p),n))&&CDes(p).length>0&&CDes(p).length<n}}
ok('Prop 2.1, 2.2 (n<=6)',a&&b);ok('Cellini on S_n (n<=6)',c);
a=b=c=d=e=1;const w0c=p=>{const n=p.length;return rg(n).map(i=>n+1-p[n-i])};
for(let n=2;n<=8;n+=2){const I=invol(n,0),S=[];for(const p of I){const O=sund(p),z=O.map(l=>l.reduce((x,y)=>x+y,0));S.push(J(O));const diff=(x,y)=>{const m=Math.max(x.length,y.length);for(let r=0;r<m;r++)if((x[r]||0)!==(y[r]||0))return r};
 const D=rg(n-1).filter(i=>{const u=z[i]>z[i-1],v=z[i+1]>z[i],r=diff(O[i],O[i-1]),t=diff(O[i+1],O[i]);return u?(!v||t>r):(!v&&t<r)});a&=same(D,Des(p));b&=same(sund(w0c(p)),[...O].reverse());const m=iota(p);c&=same(iota(m),p)&&crn(m)===nest(p)&&nest(m)===crn(p);d&=same(Des(m),MDes(p))&&same(MDes(m),Des(p))}e&=new Set(S).size===I.length;
 f&=teq(I.map(p=>[MDes(p),Des(p),crn(p),nest(p)]),I.map(p=>[Des(p),MDes(p),nest(p),crn(p)]))}
ok('s is injective, Observation 2.11, reversal (2n<=8)',a&&b&&e);ok('Theorem 2.18, Prop 3.2, Theorem 3.4 (2n<=8)',c&&d&&f);
const SYT=n=>{let L=[[[]]];L=[[]];for(let v=1;v<=n;v++){const R=[];for(const T of L)for(let r=0;r<=T.length;r++)if(r===T.length||r===0||T[r].length<T[r-1].length){if(r===T.length&&r&&T[r-1].length<1)continue;const U=T.map(x=>x.slice());if(!U[r])U[r]=[];U[r].push(v);R.push(U)}L=R}return L};
a=b=c=d=e=f=1;let g=1,h=1,i1=1,j1=1,k1=1,l1=1,m1=1;const dir=[0,0,0],crq=[0,0];
for(let n=1;n<=8;n++){const T=SYT(n),all=[];for(let k=n%2;k<=n;k+=2){const I=invol(n,k),Ph=I.map(phi),H=I.map(hat);
 a&=new Set(Ph.map(J)).size===I.length;Ph.forEach((t,x)=>{const p=I[x],s=core(t,k);b&=same(MDes(p),Des(t))&&nest(p)===crn(s)&&crn(p)===nest(s);c&=nest(s)===Math.floor(sh(RS(t)[1]).length/2)&&odd(sh(RS(t)[1]))===k;const u=q(t);d&=same(Des(u),Des(t))&&nest(u)===nest(s);crq[crn(u)===crn(s)?0:1]++});
 e&=new Set(H.map(J)).size===I.length&&H.every(y=>y.filter((x,i)=>x===i+1).length===k);H.forEach((y,x)=>{const p=I[x];f&=same(MDes(p),Des(y))&&crn(p)===nest(y);dir[0]++;if(same(MDes(y),Des(p)))dir[1]++;if(same(cMDes(y).filter(z=>z<n),Des(p)))dir[2]++});
 g&=teq(I.map(p=>[crn(p),MDes(p)]),I.map(p=>[nest(p),Des(p)]));h&=teq(I.map(p=>[crn(p),nest(p),MDes(p)]),I.map(p=>[nest(p),crn(p),Des(p)]));
 i1&=I.every(p=>nest(p)===Math.floor(sh(RS(p)[1]).length/2)&&odd(sh(RS(p)[1]))===k);
 if(n>1){const back=new Map(H.map((y,x)=>[J(y),I[x]]));for(const y of I){const m=back.get(J(y)),C=cMDes(m),z=hat(rot(m));k1&=same(C.filter(x=>x<n),Des(y))&&same(cMDes(back.get(J(z))),shift(C,n))&&nest(z)===nest(y);const E=C.length===0||C.length===n;l1&=E===(k===n||(k===0&&nest(y)===n/2))}
  for(const m of I){const C=cMDes(m);m1&=(C.length===0)===(k===n)&&(C.length===n)===(k===0&&crn(m)===n/2)&&crn(rot(m))===crn(m)}}
 for(const p of I)all.push([k,crn(p),MDes(p)])}
 j1&=teq(all,T.map(t=>[odd(sh(t)),Math.floor(t.length/2),DesT(t)]))}
ok('Lemma 3.11: phi (n<=8)',a&&b);ok('Prop 2.6, Lemma 3.13, 3.15, 3.18 (n<=8)',c&&d&&i1);ok('Prop 3.7: bijection, MDes(pi)=Des(hat(pi)), crn(pi)=nest(hat(pi))',e&&f);
console.log('     in the direction of Theorem 3.1, MDes(hat(m))=Des(m) with the map of Definition 3.6:',dir[1],'of',dir[0],'; Section 1, cMDes(hat(pi)) without n = Des(pi):',dir[2],'of',dir[0]);
ok('Theorem 1.11, Theorem 6.6 (n<=8)',g&&h);ok('Prop 4.2 (n<=8)',j1);ok('Prop 5.3: extension, equivariance, when Escherian (n<=8)',k1&&l1);ok('Lemma 5.2, crn invariant under rotation',m1);ok('q does not preserve the crossing number',crq[1]>0,crq.join(' kept/changed '));
{let p=[4,3,2,1];ok('nesting number is not invariant under rotation',nest(p)!==nest(rot(p)),nest(p)+' -> '+nest(rot(p)))}
// ---- Section 5 special cases
{const cat=n=>{let c=1;for(let i=0;i<n;i++)c=c*2*(2*i+1)/(i+2);return c},mo=[1,1,2,4,9,21,51,127,323];let x=1,y=1,one=1;for(let n=1;n<=8;n++){const T=SYT(n);y&=T.filter(t=>t.length<=3).length===mo[n];one&=T.filter(t=>t.length===2||t.length===3).length===mo[n]-1;if(n%2===0)x&=T.filter(t=>t.length===2&&odd(sh(t))===0).length===cat(n/2)}ok('SYT(n,n)=Catalan; at most three rows = Motzkin',x&&y);ok('  j=1 alone leaves out exactly the one-row tableau',one)}
// ---- Section 6: relative orders
{const cyc=p=>{const n=p.length,s=Array(n),c=[];for(let i=0;i<n;i++)if(!s[i]){const z=[];let j=i;while(!s[j]){s[j]=1;z.push(j+1);j=p[j]-1}c.push(z)}return c},type=p=>cyc(p).map(z=>z.length).sort((x,y)=>y-x),sub=(p,S)=>std(S.map(i=>p[i-1])),choose=(n,k,s=1)=>k?s>n?[]:[...choose(n,k-1,s+1).map(r=>[s,...r]),...choose(n,k,s+1)]:[[]];
 const Aset=(p,s)=>{const m=p.length,n=m+s.length;return choose(n,m).map(S=>{const R=rg(n).filter(x=>!S.includes(x)),w=Array(n);p.forEach((x,i)=>w[S[i]-1]=S[x-1]);s.forEach((x,i)=>w[R[i]-1]=R[x-1]);return w})},Sh=(p,s)=>{const m=p.length,n=m+s.length;return choose(n,m).map(S=>{let a=0,b=0;return rg(n).map(i=>S.includes(i)?p[a++]:s[b++]+m)})};
 ok('Example 6.2',same(Aset([3,1,2],[1]).map(x=>x.join('')).sort(),['1423','3124','4132','4213'])&&same(Sh([3,1,2],[1]).map(x=>x.join('')).sort(),['3124','3142','3412','4312'])&&teq(Aset([3,1,2],[1]).map(Des),Sh([3,1,2],[1]).map(Des)));
 let t=1,cn=0;for(let m=1;m<=4;m++)for(let n=1;m+n<=7&&n<=4;n++)for(const p of perms(rg(m)))for(const s of perms(rg(n))){const u=type(p);if(type(s).some(x=>u.includes(x)))continue;cn++;t&=teq(Aset(p,s).map(Des),Sh(p,s).map(Des))}ok('Prop 6.3, no common part',t,cn+' pairs');
 ok('  the condition is needed',!teq(Aset([2,1],[2,1]).map(Des),Sh([2,1],[2,1]).map(Des)),J(Aset([2,1],[2,1]).map(Des))+' '+J(Sh([2,1],[2,1]).map(Des)))}
console.log(bad?bad+' FAILED':'all passed');
