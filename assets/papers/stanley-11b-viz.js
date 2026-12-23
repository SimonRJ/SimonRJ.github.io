// Pictures for the Stanley-11B explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const inv=w=>{const D=[];w.forEach((a,i)=>w.forEach((b,j)=>{if(i<j&&a>b)D.push([i+1,j+1])}));return D};
const Cc=w=>inv(w).reduce((p,[i,j])=>p*(w[i-1]-w[j-1]),1),key=S=>S.map(p=>p.join('')).join(',');
function sort(L){L=L.slice();let s=1;for(let i=0;i<L.length;i++)for(let j=i+1;j<L.length;j++){if(L[i]===L[j])return[0];if(L[i]>L[j])s=-s}return[s,L.sort()]}
function theta(a,b,z){const o={};for(const k in z){const S=k.split(',');S.forEach((p,x)=>{let r,e;if(+p[0]===b){r=a+p[1];e=1}else if(+p[1]===a){r=p[0]+b;e=-1}else return;const T=S.slice();T[x]=r;const [s,U]=sort(T);if(s)o[U.join()]=(o[U.join()]||0)+s*e*z[k]})}for(const k in o)if(!o[k])delete o[k];return o}
const bad=(S,i,j,k)=>{const h=(a,b)=>S.includes(''+a+b);return h(i,k)?!h(i,j)&&!h(j,k):h(i,j)&&h(j,k)};
const triples=n=>{const R=[];for(let i=1;i<=n;i++)for(let j=i+1;j<=n;j++)for(let k=j+1;k<=n;k++)R.push([i,j,k]);return R};
const defect=(S,n)=>triples(n).filter(t=>bad(S,...t)).length;
function routes(w){const n=w.length,R=[],todo=[[[],{[key(inv(w))]:1},1]];while(todo.length){const [g,z,q]=todo.pop();R.push([g,z,q]);for(let a=1;a<n;a++)for(let b=a+1;b<=n;b++){const y=theta(a,b,z),k=Object.keys(y);if(k.length)todo.push([[...g,''+a+b],y,q/defect(k[0].split(','),n)])}}return R}
function terms(u,v,w){const R=[];for(const A of routes(u))for(const B of routes(v))for(const c of routes(w)){let d=0;for(const a in A[1])for(const b in B[1])for(const e in c[1]){const L=[a,b,e].filter(Boolean).join().split(','),[s]=sort(L);if(s)d+=s*A[1][a]*B[1][b]*c[1][e]}if(d)R.push([A[0],B[0],c[0],A[2]*B[2]*c[2],d])}return R}
steps('moves','Two moves for 1423',['Start with the inversions of 1423: the pairs 23 and 24.','The move θ₁₂ makes a pair begin at 1 in place of 2. It can act on 23 or on 24.','Apply θ₁₂ again. Each branch has one pair left that begins at 2.','Both branches end at the pairs 13 and 14 with a plus sign. Together: 2 times E₁₃E₁₄.'],(i,g)=>{
 const N=(x,y,s,c)=>g.cell(x-36,y-13,72,26,s,c||'mist',c?'white':'ink',14);
 if(i>0){g.arrow(160,34,84,66,'muted',1.8,3);g.arrow(160,34,236,66,'muted',1.8,3);N(80,82,'+ 13, 24','teal');N(240,82,'− 14, 23','purple');g.text(92,44,'23 → 13','muted',12);g.text(230,44,'24 → 14','muted',12)}
 if(i>1){g.arrow(80,96,124,132,'muted',1.8,3);g.arrow(240,96,196,132,'muted',1.8,3);g.text(66,118,'24 → 14','muted',12);g.text(256,118,'23 → 13','muted',12);N(160,148,i>2?'2 · 13, 14':'13, 14','gold')}
 N(160,20,'23, 24','ink');
},170);
widget('defect','Build a set of pairs',t=>{
 const c=t.canvas(132);let n=4,S=['14'],out;const all=['12','23','34','13','24','14'];
 const go=()=>{const g=c.clear(),x=k=>40+80*(k-1),y=104;const T=triples(4).filter(t=>bad(S,...t));
  all.forEach(p=>{const a=x(+p[0]),b=x(+p[1]),h=(b-a)*.36,on=S.includes(p);g.path(`M${a} ${y-14} Q${(a+b)/2} ${y-14-h*2} ${b} ${y-14}`,on?'teal':'line',on?3.5:1.4)});for(let k=1;k<5;k++)g.node(x(k),y,k,'white',12,'ink');
  let m='';if(!T.length){const w=[1,2,3,4].map(i=>1+[1,2,3,4].filter(j=>j!==i&&(i<j?S.includes(''+i+j):!S.includes(''+j+i))).length);m='Defect 0. These are the inversions of the permutation '+w.join('')+'.'}else m='Defect '+T.length+'. Defective triples: '+T.map(t=>t.join('')).join(', ')+'.';out('Your set: '+(S.length?S.join(', '):'empty')+'. '+m)};
 const r=t.row();all.slice().sort().forEach(p=>t.button(p,()=>{S=S.includes(p)?S.filter(q=>q!==p):[...S,p].sort();go()},r));out=t.say();go();
});
const ex={'1423, 1423, 2143':[[1,4,2,3],[1,4,2,3],[2,1,4,3]],'1324, 2314, 3142':[[1,3,2,4],[2,3,1,4],[3,1,4,2]],'1243, 2143, 2413':[[1,2,4,3],[2,1,4,3],[2,4,1,3]],'2143, 2143, 2314':[[2,1,4,3],[2,1,4,3],[2,3,1,4]],'1342, 1342, 1423':[[1,3,4,2],[1,3,4,2],[1,4,2,3]],'132, 132, 213':[[1,3,2],[1,3,2],[2,1,3]]};
const fr=(x)=>{for(const d of [1,2,3,4,6,8,12,16,24])if(Math.abs(x*d-Math.round(x*d))<1e-9)return Math.round(x*d)+(d>1?'/'+d:'');return x.toFixed(3)};
widget('squares','The sum of squares',t=>{
 const c=t.canvas(170);let k=Object.keys(ex)[0],out;
 const go=()=>{const g=c.clear(),[u,v,w]=ex[k],T=terms(u,v,w),n=u.length,f=Cc(u)*Cc(v)*Cc(w)/Cc([...Array(n)].map((_,i)=>n-i));const sum=T.reduce((a,[,,,q,d])=>a+q*d*d,0),m=Math.max(1,...T.map(([,,,q,d])=>q*d*d)),b=Math.min(44,290/Math.max(1,T.length));
  T.forEach(([,,,q,d],i)=>{const h=100*q*d*d/m,x=160-T.length*b/2+i*b;g.rect(x+2,128-h,b-4,h,d<0?'purple':'teal','none',3);if(b>17){g.text(x+b/2,142,'d='+d,d<0?'purple':'teal',Math.min(12,b*.42));if(b>30)g.text(x+b/2,157,fr(q),'muted',12)}});g.line(10,128,310,128,'line',1.5);if(!T.length)g.text(160,80,'no squares: the number is 0','muted',14);
  out(T.length+' terms with d ≠ 0. Sum of weights times squares: '+fr(sum)+'. Factor in front: '+fr(f)+'. The number is '+fr(f)+' · '+fr(sum)+' = '+fr(f*sum)+'. Purple bars have a negative d, but their squares are positive.')};
 t.pick('u, v, w',Object.keys(ex),v=>{k=v;go()});out=t.say();go();
});
steps('average','Averaging on a chain of three',['A chain of three vectors. The move e goes up, the move f goes down.','The products of mirror vectors and vectors form a 3 × 3 table. Our square is the entry in one corner.','Averaging over all mixtures of the chain keeps the total 1 on the diagonal, but spreads it out evenly.'],(i,g)=>{
 ['v₀','v₁','v₂'].forEach((s,k)=>{g.node(56,140-k*52,s,k===2&&i?'gold':'teal',16,'white');if(k){g.arrow(44,140-(k-1)*52-14,44,140-k*52+16,'purple',2,2);g.arrow(68,140-k*52+14,68,140-(k-1)*52-16,'blue',2,2)}});g.text(26,88,'e','purple',14);g.text(86,88,'f','blue',14);
 if(i)for(let a=0;a<3;a++)for(let b=0;b<3;b++){const on=a===b&&(i===2||a===2);g.cell(150+b*46,24+a*42,43,39,i===2?(a===b?'⅓':'0'):(a===2&&b===2?'1':'0'),on?'gold':'mist',on?'white':'muted',17)}
},172);
steps('chain','From 2431 to 4231',['Take w = 4231 and exchange the first two values: 2431. The difference of the values is g = 2.','These are the inversions of 2431: the pairs 14, 23, 24, 34. The value 3 at place 3 lies between 2 and 4. So only one of the pairs 13 and 23 is there.','The move θ₁₂ replaces 23 by 13. Now the chain has reached its end.','Add the pair 12. We get all inversions of 4231. A chain of length 2 lies between the two sets, so averaging gives the factor 1/2.'],(i,g)=>{
 const w=[4,2,3,1],t=[2,4,3,1];w.forEach((v,k)=>g.cell(12+k*30,20,27,28,v,k<2?'gold':'mist',k<2?'white':'ink',15));t.forEach((v,k)=>g.cell(180+k*30,20,27,28,v,k<2?'gold':'mist',k<2?'white':'ink',15));g.arrow(136,34,174,34,'purple',2.5);
 if(i){const S=[,['14','23','24','34'],['13','14','24','34'],['12','13','14','24','34']][i],x=k=>70+60*(k-1),y=148;['12','13','14','23','24','34'].forEach(p=>{const a=x(+p[0]),b=x(+p[1]),on=S.includes(p),hot=(i===2&&p==='13')||(i===3&&p==='12')||(i===1&&p==='23');g.path(`M${a} ${y-12} Q${(a+b)/2} ${y-12-(b-a)*.75} ${b} ${y-12}`,on?(hot?'gold':'teal'):'line',on?3.2:1.2)});for(let k=1;k<5;k++)g.node(x(k),y,k,'white',11,'ink')}
},166);
steps('ladder','Two ladders',['At the top both families have the same element.','The operator D₁ leads down on both sides. On the left it is exact.','On the right it is a divided difference, up to an exact sum.','In this way we reach every permutation. So the two families agree up to exact sums.'],(i,g)=>{
 const L=['321','231','213','123'];L.slice(0,i+1).forEach((s,k)=>{g.cell(30,8+k*42,96,28,'ŝ('+s+')','teal','white',14);g.cell(194,8+k*42,96,28,'S('+s+')','purple','white',14);g.text(160,22+k*42,k?'≈':'=','gold',20);if(k){g.arrow(78,8+k*42-13,78,8+k*42-1,'teal',2);g.arrow(242,8+k*42-13,242,8+k*42-1,'purple',2);const d='₁₂₁'[k-1];g.text(16,2+k*42,'D'+d,'teal',12);g.text(306,2+k*42,'∂'+d,'purple',12)}});
},170);
lesson({scene:'moves',frames:[0,1,2,3],title:'Why squares help',question:'Why can the formula never give a negative number?',options:['It adds squares with positive weights','All numbers d are positive','There are no minus signs in the moves'],correct:0,link:'The numbers d can be negative. Their squares cannot.',next:['squares','defect','chain']});
})();
