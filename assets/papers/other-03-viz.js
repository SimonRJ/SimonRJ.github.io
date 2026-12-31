// Pictures for the Other-03 explanation. All numbers are calculated here from the definitions.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const at=(t,...d)=>{const a=String(t.arg??'').split(',');return d.map((v,i)=>a[i]!==undefined&&a[i]!==''&&!isNaN(+a[i])?+a[i]:v)}; // the starting state a note asks for: picture@a,b
const parts=(n,m=n)=>n?Array.from({length:Math.min(n,m)},(_,i)=>Math.min(n,m)-i).flatMap(k=>parts(n-k,k).map(p=>[k,...p])):[[]];
const memo={};
function chi(row,col){if(!col.length)return 1;const key=row+'|'+col;if(key in memo)return memo[key];const k=col[0],m=row.length,b=row.map((x,i)=>x+m-1-i);let t=0;
 b.forEach((x,i)=>{const y=x-k;if(y<0||b.includes(y))return;const over=b.filter(z=>z>y&&z<x).length,c=b.slice();c[i]=y;c.sort((u,v)=>v-u);t+=(over%2?-1:1)*chi(c.map((z,j)=>z-(m-1-j)),col.slice(1))});return memo[key]=t}
const sup='⁰¹²³⁴⁵⁶⁷⁸⁹',name=p=>{const o=[];p.forEach(x=>{const l=o[o.length-1];l&&l[0]===x?l[1]++:o.push([x,1])});return o.map(([x,c])=>x+(c>1?[...String(c)].map(d=>sup[d]).join(''):'')).join(' ')};
const pc=x=>(100*x).toFixed(1)+'%',al=Math.PI/Math.sqrt(6);
let seed=11;const rnd=()=>{seed=(seed*1664525+1013904223)%4294967296;return seed/4294967296},ex=()=>-Math.log(1-rnd());
const TB={};const table=n=>TB[n]||(TB[n]=(ps=>({ps,T:ps.map(a=>ps.map(b=>chi(a,b)))}))(parts(n)));
widget('table','Hunt for the extreme rows',t=>{
 const c=t.canvas(236);let [n,r]=at(t,6,10),out;
 const share=(q,f)=>q.filter(f).length/q.length,NEG=v=>v<0,ZERO=v=>v===0;
 const go=()=>{const {ps,T}=table(n),m=ps.length;r=Math.min(r,m-1);const g=c.clear(),w=Math.min(34,240/m),h=Math.min(22,216/m),X=70,Y=10;T.forEach((q,i)=>{if(m<16)g.text(X-6,Y+(i+.5)*h,name(ps[i]),i===r?'ink':'muted',Math.min(11,h*.75),'end',i===r?'700':undefined);q.forEach((v,j)=>g.cell(X+j*w,Y+i*h,w-1,h-1,m<16?v:'',v<0?'rose':v?'mint':'sand','ink',Math.min(11,h*.6)))});
  g.rect(X-2,Y+r*h-1.5,m*w+3,h+2,'none','purple',4);out('Row '+name(ps[r])+': '+pc(share(T[r],NEG))+' negative (red) and '+pc(share(T[r],ZERO))+' zero (yellow).')};
 const best=f=>{const {T}=table(n);let b=0;T.forEach((q,i)=>{if(share(q,f)>=share(T[b],f))b=i});r=b;go()};
 t.slider('n',3,9,n,v=>{n=v;r=99;go()});const q=t.row();t.button('Most negatives',()=>best(NEG),q);t.button('Most zeros',()=>best(ZERO),q);t.button('Next row',()=>{r=(r+1)%table(n).ps.length;go()},q);out=t.say();go();
});
steps('history','One month in 2026',['Before December: no row was known to stay above one half for all large n.','15 December: block rows at one ratio reach 56.0%, checked in Lean.','30 December: block rows at all ratios reach every share below 63.2%.','30 December: eight more short parts reach every share below 100%.'],(i,g)=>{
 [['sign row',.5,'muted'],['Theorem A',.5599,'gold'],['Other-04',1-1/Math.E,'teal'],['this page',1,'purple']].forEach(([s,v,k],j)=>{const x=36+j*68;g.rect(x,150-120,48,120,'mist');if(j>i)return;g.rect(x,150-120*v,48,120*v,k);g.text(x+24,166,s,'ink',12);g.text(x+24,150-120*v+13,j===3?'→ 100%':pc(v),'white',11,'middle','700')});
},180);
widget('box','Does the strip fit?',t=>{
 const c=t.canvas(200);let [n,k]=at(t,30,9),out;
 const go=()=>{const s=Math.floor(Math.sqrt(n)),b=n-s*s,rim=2*s+b-1,row=[s+b,...Array(s-1).fill(s)],g=c.clear(),u=Math.min(26,280/(s+b),150/s),cells=[];for(let i=s-1;i>=0;i--)cells.push([i,0]);
  const path=[];for(let j=0;j<s;j++)path.push([s-1,j]);for(let i=s-2;i>=1;i--)path.push([i,s-1]);if(s>1)for(let j=s-1;j<s+b;j++)path.push([0,j]);const on=new Set(path.slice(0,k).map(String));
  g.shape(row,{x:16,y:12,s:u,paint:(i,j)=>on.has(i+','+j)?[k>rim?'rose':'gold']:['mist']});g.text(16,186,'longest rim strip: '+rim+' boxes','muted',12,'start');out('Row '+name(row)+', n = '+n+'. A part of '+k+' '+(k>rim?'is longer than every rim strip. So every column with this part has a zero here.':'can still be removed as a strip along the rim.'))};
 t.slider('n',9,60,n,v=>{n=v;go()});t.slider('Part of the column',1,40,k,v=>{k=v;go()});out=t.say();go();
});
widget('avoid','A very long part is almost certain',t=>{
 const c=t.canvas(190);let [e]=at(t,2),out;const q=Math.exp(-4*al);const go=()=>{const m=Math.round(10**e),g=c.clear(),v=(1-q)**m,X=x=>34+264*x/4,Y=y=>160-138*y;g.line(34,160,304,160,'ink',1.5);g.path('M'+Array.from({length:81},(_,i)=>X(i/20)+' '+Y((1-q)**(10**(i/20)))).join(' L'),'teal',3);g.circle(X(e),Y(v),6,'gold');[0,1,2,3,4].forEach(i=>g.text(X(i),172,(10**i).toLocaleString('en'),'muted',11));g.text(168,186,'number m of sizes just above 4√n','muted',11);out('Share of columns that avoid all '+m.toLocaleString('en')+' sizes: '+(v<1e-4?v.toExponential(1):pc(v))+'. As n grows, m may grow without bound.')};
 t.slider('log₁₀ m',0,4,e,v=>{e=v;go()},.05);out=t.say();go();
});
widget('shape','Core and tail',t=>{
 const c=t.canvas(206);let [L]=at(t,5),out;const go=()=>{const g=c.clear(),B=[[3,250],[2,205],[3,170],[4,140],[5,118]];let y=10;B.forEach(([m,w],i)=>{for(let j=0;j<m;j++){g.rect(20,y,w,5,i%2?'mint':'teal','none',1);y+=6}});y+=5;const T=[66+3*(L-1),66,56+3*(L-3),56,56,56,56,56];T.forEach((w,i)=>{g.rect(20,y,w,8,i<2?'purple':'gold','none',1);y+=9.4});
  g.text(150,122,'two parts: t₁ + '+(L-1)+' and t₁','purple',12,'start');g.text(150,152,'six: t₂ + '+(L-3)+', then 5 × t₂','gold',12,'start');out('L = '+L+'. The teal core has r parts. Its last block is still much longer than the tail.')};
 t.slider('L',3,12,L,v=>{L=v;go()});out=t.say();go();
});
// The random function and its critical points.
const K=90;let X=[];const fresh=()=>{X=[0];for(let k=1;k<=K;k++)X.push(ex())};fresh();
const hv=(x,y)=>{let a=1,b=0,s=0;for(let k=1;k<=K;k++){const c=a*x-b*y;b=a*y+b*x;a=c;s+=(X[k]-1)*a/k}return s};
const wh=(x,y)=>{let a=1,b=0,s=0,u=0;for(let k=1;k<=K;k++){const c=a*x-b*y;b=a*y+b*x;a=c;s+=(X[k]-1)*a;u+=(X[k]-1)*b}return [s,u]};
// Lowest level at which the region {u >= level} still separates 0 from the unit circle: a minimax path on a polar grid.
function pass(q){const A=120,R=70,r=j=>.06+.93*j/(R-1),H=[];for(let i=0;i<A;i++){H.push([]);for(let j=0;j<R;j++){const a=Math.PI*(i+.5)/A;H[i].push(hv(r(j)*Math.cos(a),r(j)*Math.sin(a))-q*Math.log(r(j)))}}
 // the loop crosses every angle; by symmetry a path from angle 0 to pi in the upper half is enough
 let best=H[0].slice(),from=[];for(let i=1;i<A;i++){const nx=Array(R).fill(1/0),f=Array(R).fill(0);for(let j=0;j<R;j++)for(let d=-3;d<=3;d++){const k=j+d;if(k<0||k>=R)continue;const v=Math.max(best[k],H[i][j]);if(v<nx[j]){nx[j]=v;f[j]=k}}best=nx;from.push(f)}
 let j=best.indexOf(Math.min(...best)),top=-1/0,at=0;const path=[];for(let i=A-1;i>=0;i--){const v=H[i][j];path.push([Math.PI*(i+.5)/A,r(j)]);if(v>top){top=v;at=i}if(i)j=from[i-1][j]}return {path:path.reverse(),top,th:Math.PI*(at+.5)/A,rho:path[at][1]}}
function land(g,q,cx,cy,R){const n=34,s=2*R/n,v=[];for(let i=0;i<n;i++)for(let j=0;j<n;j++){const x=(j+.5)/n*2-1,y=1-(i+.5)/n*2,d=Math.hypot(x,y);if(d<.985&&d>.12)v.push([i,j,hv(x,y)-q*Math.log(d)])}
 const z=v.map(a=>a[2]).sort((a,b)=>a-b),rank=u=>{let a=0,b=z.length;while(a<b){const m=a+b>>1;z[m]<u?a=m+1:b=m}return a/z.length},pal=['#dfe9f8','#c6eae0','#e8efc4','#fae7b9','#f6cfa6','#efaaa0','#dc7f83'];v.forEach(([i,j,u])=>g.rect(cx-R+j*s,cy-R+i*s,s+.4,s+.4,pal[Math.min(6,Math.floor(rank(u)*7))],'none',0));g.circle(cx,cy,R,'none','ink')}
widget('function','A random column and its landscape',t=>{
 const c=t.canvas(214);let [q]=at(t,1),out;const go=()=>{const g=c.clear();land(g,q,104,104,94);for(let k=1;k<=8;k++){g.rect(214,16+(k-1)*22,Math.min(90,26*X[k]),15,'mint');g.text(210,24+(k-1)*22,'X'+'₀₁₂₃₄₅₆₇₈₉'[k],'muted',11,'end');g.text(218,24+(k-1)*22,X[k].toFixed(2),'ink',11,'start')}out('The first eight random numbers of this column, and Re h(w) − '+q+' log|w| on the disk. Red is high, blue is low.')};
 t.button('New column',()=>{fresh();go()});t.slider('q',0,8,q,v=>{q=v;go()});out=t.say();go();
});
widget('passes','The best loop',t=>{
 const c=t.canvas(214);let [q]=at(t,3),out;const go=()=>{const g=c.clear(),cx=160,cy=104,R=94,p=pass(q);land(g,q,cx,cy,R);const up=p.path.map(([a,r])=>[cx+R*r*Math.cos(a),cy-R*r*Math.sin(a)]),dn=p.path.slice().reverse().map(([a,r])=>[cx+R*r*Math.cos(a),cy+R*r*Math.sin(a)]);g.path('M'+[...up,...dn].map(a=>a.map(v=>v.toFixed(1)).join(' ')).join(' L')+' Z','ink',2.5);
  const x=p.rho*Math.cos(p.th),y=p.rho*Math.sin(p.th),d=p.th*180/Math.PI,real=d<4||d>176;[1,-1].forEach(s=>g.circle(cx+R*x,cy-s*R*y,6,'purple','white'));const w=wh(x,y);out(real?'q = '+q+': here the highest point of the best loop lies on the real line.':'q = '+q+': the loop rests on two mirror points at the angles ±'+d.toFixed(0)+'°, at the distance '+p.rho.toFixed(2)+' from 0.')};
 t.slider('q',1,12,q,v=>{q=v;go()});t.button('New column',()=>{fresh();go()});out=t.say();go();
});
widget('balance','Six variables, two seats',t=>{
 const c=t.canvas(184);let [k]=at(t,1),out;const e=k=>(k*k+(6-k)**2)/2;const go=()=>{const g=c.clear();g.circle(70,88,60,'none','line');g.line(6,88,134,88,'line',1.5);const s=[[70+60*Math.cos(1.05),88-60*Math.sin(1.05)],[70+60*Math.cos(1.05),88+60*Math.sin(1.05)]];[k,6-k].forEach((m,i)=>{for(let j=0;j<m;j++)g.circle(s[i][0]+(j-(m-1)/2)*9,s[i][1]+(j%2?5:-5),4.6,i?'gold':'purple');g.text(s[i][0]+44,s[i][1],m,'ink',14,'start','700')});
  for(let j=0;j<=6;j++){const h=5.6*e(j);g.rect(172+j*19,150-h,14,h,j===k?'purple':j===3?'teal':'mist');g.text(179+j*19,162,j,'muted',11)}g.text(236,176,'exponent (k² + (6−k)²)/2','muted',11);out(k+' above and '+(6-k)+' below: size r^(−'+e(k)+'). '+(k===3?'This is the largest term.':'It is smaller than the even split by the factor r^'+(e(k)-9)+'.'))};
 t.slider('Variables at the upper point',0,6,k,v=>{k=v;go()});out=t.say();go();
});
const Ud=(d,x)=>{let a=1,b=2*x;if(d===0)return 1;for(let i=1;i<d;i++)[a,b]=[b,2*x*b-a];return b};
const Cd=(d,x)=>{const u=[];for(let i=0;i<=d;i++)u.push(Ud(i,x));const m=(a,b)=>a.map((_,i)=>a.slice(0,i+1).reduce((s,v,j)=>s+v*b[i-j],0));return m(m(u,u),u)[d]};
widget('waves','Two waves of opposite sign',t=>{
 const c=t.canvas(196);let [L]=at(t,9),out;const go=()=>{const g=c.clear(),N=260,X=i=>30+i,Y=v=>92-58*v,a=[],b=[];for(let i=1;i<N;i++){const x=Math.cos(Math.PI*i/N);a.push(Ud(L-1,x));b.push(Cd(L-3,x))}const nm=v=>Math.sign(v)*Math.sqrt(Math.abs(v));const ma=Math.max(...a.map(Math.abs)),mb=Math.max(...b.map(Math.abs));let neg=0;a.forEach((u,i)=>{const bad=u*b[i]>=0;if(!bad)neg++;g.rect(X(i+1),160,1.3,14,bad?'teal':'red','none',0)});
  g.line(30,92,290,92,'line',1.5);g.path('M'+a.map((v,i)=>X(i+1)+' '+Y(nm(v/ma))).join(' L'),'purple',2.5);g.path('M'+b.map((v,i)=>X(i+1)+' '+Y(nm(v/mb))).join(' L'),'gold',2.5);g.text(34,14,'U of degree '+(L-1),'purple',12,'start');g.text(150,14,'C of degree '+(L-3),'gold',12,'start');g.text(160,186,'angle θ from 0 to π','muted',11);out('For L = '+L+' the product is negative for '+pc(neg/a.length)+' of the angles. (Heights are drawn on a square-root scale.)')};
 t.slider('L',3,60,L,v=>{L=v;go()});out=t.say();go();
});
widget('choose','One step size for everybody',t=>{
 const c=t.canvas(190);let [L]=at(t,6),out,A=[];const draw=()=>{A=Array.from({length:240},()=>.15+rnd()*(Math.PI-.3))};draw();const good=(a,L)=>Ud(L-1,Math.cos(a))*Cd(L-3,Math.cos(a))<0;
 const go=()=>{const g=c.clear();let n=0;A.forEach((a,i)=>{const k=good(a,L);n+=k;g.circle(20+(i%24)*12.2,14+Math.floor(i/24)*13,4.4,k?'red':'teal')});g.text(20,156,'red: the entry is negative for this column','muted',12,'start');out('L = '+L+': '+n+' of 240 random angles give a negative sign ('+pc(n/240)+').')};
 t.slider('L',3,80,L,v=>{L=v;go()});t.button('New angles',()=>{draw();go()});out=t.say();go();
});
widget('price','The price must beat a fixed gain',t=>{
 const c=t.canvas(186);let [m,C]=at(t,30,10),r=1e6,out;const go=()=>{const g=c.clear(),x=C-m+Math.log(r),X=v=>160+Math.max(-140,Math.min(140,v*2.2)),v=x>50?1/0:Math.expm1(r*Math.log1p(Math.exp(C-m)));g.line(20,96,300,96,'ink',2);g.line(160,84,160,108,'ink',2);g.text(160,122,'same size as the core','muted',11);g.rect(Math.min(160,X(x)),74,Math.abs(X(x)-160),18,x>0?'rose':'mint');g.circle(X(x),83,7,x>0?'red':'teal');g.text(60,60,'negligible','teal',12);g.text(256,60,'out of control','red',12);
  out('Gain at most e^'+C+' and price e^−'+m+' for each misplaced variable: all patterns together are '+(v>1e9?'far larger than the core':v<1e-2?v.toExponential(1)+' times the core':v.toPrecision(3)+' times the core')+'. In the proof C is fixed, and the price grows with n.')};
 t.slider('Price m',10,100,m,v=>{m=v;go()});t.slider('Gain C',0,40,C,v=>{C=v;go()});t.pick('r',[[1e4,'10,000'],[1e6,'a million'],[1e9,'a billion']],v=>{r=+v;go()}).value=1e6;out=t.say();go();
});
steps('chain','First q, then L, then j, then n',['Start with the allowed loss ε. Here ε = 8%.','Choose q: for 98% of the random functions the best loop rests on two mirror points.','Choose L: for 96% the two signs also disagree.','Choose j: 94% remain when the two ratios differ by 1/j.','Let n grow: more than 92% of the entries of the row are negative.'],(i,g)=>{
 const v=[1,.98,.96,.94,.92];['ε','q','L','j','n'].forEach((s,j)=>{const x=36+j*62,on=j<=i;g.node(x,34,s,on?j===4?'purple':'teal':'line',15);if(j<4)g.arrow(x+18,34,x+44,34,j<i?'teal':'line',2.5);if(on){const h=760*(v[j]-.88);g.rect(x-16,160-h,32,h,j===4?'purple':'mint');g.text(x,160-h-9,Math.round(100*v[j])+'%','ink',12)}});g.line(12,160,308,160,'ink',1.5);g.text(160,174,'axis starts at 88%','muted',11);
},184);
const MAP=[['Column = random function',84,24,'teal'],['Mirror points for large q',84,66,'teal'],['One L for almost all',84,108,'teal'],['Block core, Other-04',240,24,'gold'],['One price per pattern',240,66,'gold'],['Eight tail integrals',240,108,'gold'],['Sign of almost every entry',162,158,'purple']];
steps('proofmap','Seven steps',['The random side: columns become random functions.','For large q the best loop rests on two mirror points.','One step size L gives opposite signs for almost all of them.','The analytic side: the block core from Other-04.','Its bound holds for every pattern of misplaced variables.','The eight tail integrals are computed at the saddle points.','Together they give the sign of almost every entry.'],(i,g)=>{
 [[0,1],[1,2],[3,4],[4,5],[2,6],[5,6]].forEach(([a,b])=>{const A=MAP[a],B=MAP[b];g.arrow(A[1],A[2]+15,B[1]+(b===6?(a===2?-40:40):0),B[2]-16,Math.max(a,b)<=i?'ink':'line',2)});MAP.forEach(([s,x,y,k],j)=>{g.rect(x-72,y-14,144,28,j===i?k:j<i?'mist':'white',j<=i?k:'line',6);g.text(x,y,s,j===i?'white':j<i?'ink':'muted',11)});
},184);
window.O3={parts,chi,name,al,hv,wh,pass,land,Ud,Cd,K,X:X.slice(),at,pc,table};
lesson({title:'How eight short lines choose the sign',scene:'chain',frames:[0,1,2,4],question:'Why must the two mirror points be off the real line?',options:['Only then can the small steps between the short parts flip the sign','Real points do not exist','Otherwise the row has too many boxes'],correct:0,link:'At a real point the two polynomials would be positive.',next:['passes','waves','balance']});
})();
