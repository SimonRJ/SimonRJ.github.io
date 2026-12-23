// Pictures for the Stanley-14 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const cells=m=>m.flatMap((r,i)=>Array.from({length:r},(_,j)=>[i,j])),order=m=>cells(m).sort((a,b)=>b[0]-a[0]||a[1]-b[1]),id=u=>u.join();
const k1=a=>2*Math.abs(a)+(a<0?1:0),k2=a=>a>0?a:100+a,I=(x,y,k)=>k(x)>k(y)||(x===y&&x<0)?1:0;
const sees=(u,v)=>(u[0]===v[0]&&u[1]<v[1])||(u[0]===v[0]+1&&v[1]<u[1]);
const leg=(m,u)=>m.slice(u[0]+1).filter(r=>r>u[1]).length;
function count(m,s,k=k1){const O=order(m),des=O.filter(u=>u[0]&&I(s[id(u)],s[id([u[0]-1,u[1]])],k));let maj=0;des.forEach(u=>maj+=leg(m,u)+1);const tr=[];
 for(const [i,j] of cells(m))if(i)for(let c=j+1;c<m[i];c++){const x=s[id([i,j])],y=s[id([i-1,j])],z=s[id([i,c])];if(I(x,z,k)+I(z,y,k)-I(x,y,k)===1)tr.push([[i,j],[i-1,j],[i,c]])}
 const row=[];for(let a=0;a<m[0];a++)for(let b=a+1;b<m[0];b++)if(I(s[id([0,a])],s[id([0,b])],k))row.push([[0,a],[0,b]]);return{maj,inv:tr.length+row.length,des,tr,row}}
const sup=n=>[...''+n].map(d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join(''),pw=(b,e)=>e?b+(e>1?sup(e):''):'',mono=(a,b)=>pw('q',a)+pw('t',b)||'1';
const poly=l=>{const o={};l.forEach(([a,b])=>o[mono(a,b)]=(o[mono(a,b)]||0)+1);return Object.keys(o).map(k=>k==='1'?''+o[k]:(o[k]>1?o[k]:'')+k).join(' + ')};
const letter=a=>a<0?-a+'\u0305':''+a;
function draw(g,m,s,x,y,w,o={}){cells(m).forEach(u=>{const f=o.fill?.(u);g.cell(x+u[1]*w,y-(u[0]+1)*w,w-3,w-3,s?letter(s[id(u)]):'',f||'mist',f?'white':'ink',Math.min(18,w*.5))})}
const shapes={'21':[2,1],'32':[3,2],'222':[2,2,2],'321':[3,2,1],'43':[4,3]};
widget('fill','Two counts',t=>{
 const c=t.canvas(150);let k='32',s={'0,0':2,'0,1':1,'0,2':3,'1,0':1,'1,1':4},out,row;
 const go=()=>{const g=c.clear(),m=shapes[k],w=Math.min(44,140/m.length),r=count(m,s);const x=160-m[0]*w/2;draw(g,m,s,x,146,w,{fill:u=>r.des.some(d=>id(d)===id(u))?'gold':null});
  const N=u=>s[id(u)];out('Descents (gold): '+(r.des.map(u=>N(u)+' above '+N([u[0]-1,u[1]])).join(', ')||'none')+', so maj = '+r.maj+'. Inversion triples (upper left, right, lower): '+(r.tr.map(a=>[N(a[0]),N(a[2]),N(a[1])].join('-')).join(', ')||'none')+'. Pairs in the bottom row: '+(r.row.map(a=>N(a[0])+' before '+N(a[1])).join(', ')||'none')+'. So inv = '+r.inv+'. The term is '+mono(r.inv,r.maj)+'.')};
 const buttons=()=>{row.replaceChildren();order(shapes[k]).forEach(u=>t.button('Row '+(u[0]+1)+', box '+(u[1]+1),()=>{s[id(u)]=s[id(u)]%5+1;go()},row))};
 t.pick('Shape',Object.keys(shapes),v=>{k=v;s={};order(shapes[k]).forEach((u,i)=>s[id(u)]=(i*2)%5+1);buttons();go()}).value=k;row=t.row();buttons();out=t.say();go();
});
scene('six','Six fillings of the shape 21',1,(i,g)=>{
 const P=[[1,2,3],[1,3,2],[2,1,3],[2,3,1],[3,1,2],[3,2,1]];P.forEach(([a,b,c],n)=>{const s={'1,0':a,'0,0':b,'0,1':c},r=count([2,1],s),x=22+(n%3)*102,y=84+(n>2?98:0);draw(g,[2,1],s,x,y,34,{fill:u=>r.des.some(d=>id(d)===id(u))?'gold':null});g.text(x+53,y-50,mono(r.inv,r.maj),'purple',17)});return 'The sum of the six terms is 1 + 2q + 2t + qt.'
},186);
widget('line','Points that see each other',t=>{
 const c=t.canvas(158);const b=[0,.45,.8,1.25];let last=1.5,out;
 const go=()=>{const g=c.clear(),B=[...b,last],n=5,X=v=>18+v*118;g.line(10,44,312,44,'line',1.5);B.forEach((p,i)=>{if(i<4&&last-p<1)g.path(`M${X(p)} 34 Q${(X(p)+X(last))/2} ${2} ${X(last)} 34`,'gold',1.8)});B.forEach((p,i)=>g.node(X(p),44,i+1,i===4?'gold':'teal',11,'white'));
  const T={};let M=0;for(let w=0;w<32;w++){let ones=0,e=0;for(let i=0;i<n;i++){const a=w>>i&1;if(!a)ones++;for(let j=i+1;j<n;j++)if(a&&!(w>>j&1)&&B[j]-B[i]<1)e++}T[ones+','+e]=(T[ones+','+e]||0)+1;M=Math.max(M,e)}
  const cols=M+1,w=Math.min(28,250/cols);for(let k=0;k<=n;k++){g.text(30,76+k*14,k+' ones','muted',10);for(let e=0;e<cols;e++){const v=T[k+','+e];g.cell(56+e*w,69+k*14,w-2,12.5,v||'',v?(k<3?'teal':'purple'):'mist',v?'white':'muted',10)}}
  out('The last point sees '+b.filter(p=>last-p<1).length+' other points. Each row belongs to a number of ones, each column to a number of inversions. The rows for 0 and 5, for 1 and 4, for 2 and 3 agree.')};
 t.slider('Position of the last point',1.3,2.4,last,v=>{last=v;go()},.05);out=t.say();go();
});
function psi(m,s){const O=order(m),A=[];O.forEach((u,i)=>O.forEach((v,j)=>{if(sees(u,v)&&Math.abs(s[id(u)])===Math.abs(s[id(v)]))A.push([i,j])}));if(!A.length)return null;const z=i=>Math.abs(s[id(O[i])]),a=Math.min(...A.map(p=>z(p[0]))),v=Math.max(...A.filter(p=>z(p[0])===a).map(p=>p[1])),u=Math.max(...A.filter(p=>p[1]===v).map(p=>p[0]));return O[u]}
function phi(m,s){const O=order(m),B=O.filter(u=>Math.abs(s[id(u)])<u[0]+1);if(!B.length)return null;const a=Math.min(...B.map(u=>Math.abs(s[id(u)])));return O.find(u=>Math.abs(s[id(u)])===a)}
widget('cancel','Pairs that cancel',t=>{
 const c=t.canvas(156);const m=[3,2,1];let rule='First test',s={'0,0':2,'0,1':-3,'0,2':2,'1,0':1,'1,1':2,'2,0':-1},out;
 const go=()=>{const g=c.clear(),k=rule==='First test'?k1:k2,u=(rule==='First test'?psi:phi)(m,s);const f=v=>u&&id(v)===id(u)?'gold':null,term=z=>{const r=count(m,z,k),V=Object.values(z),p=V.filter(a=>a>0).length;return[(6-p)%2?'−':'+',rule==='First test'?r.inv+p:r.inv,rule==='First test'?r.maj:r.maj+p]};
  const A=term(s);draw(g,m,s,u?18:104,120,38,{fill:f});g.text(u?74:160,142,A[0]+' '+mono(A[1],A[2]),A[0]==='+'?'teal':'red',16);
  if(u){const z={...s,[id(u)]:-s[id(u)]},Z=term(z);g.arrow(140,82,176,82,'gold',2.5);draw(g,m,z,190,120,38,{fill:f});g.text(246,142,Z[0]+' '+mono(Z[1],Z[2]),Z[0]==='+'?'teal':'red',16);out('A line over a number means negative. The box in gold changes its sign. The two terms cancel.')}else out('This filling has no partner. It survives the '+rule.toLowerCase()+'.')};
 t.pick('Rule',['First test','Second test'],v=>{rule=v;go()});const r=t.row();t.button('Another filling',()=>{cells(m).forEach(u=>s[id(u)]=(1+Math.floor(Math.random()*3))*(Math.random()<.5?1:-1));go()},r);t.button('A survivor',()=>{const S=rule==='First test'?[1,-2,3,3,-1,2]:[2,1,-3,-2,3,3];cells(m).forEach((u,i)=>s[id(u)]=S[i]);if((rule==='First test'?psi:phi)(m,s)){for(let n=0;n<4000;n++){cells(m).forEach(u=>s[id(u)]=(1+Math.floor(Math.random()*3))*(Math.random()<.5?1:-1));if(!(rule==='First test'?psi:phi)(m,s))break}}go()},r);out=t.say();go();
});
widget('hook','Powers in the boxes',t=>{
 const c=t.canvas(150);const S={'21':[2,1],'31':[3,1],'22':[2,2],'32':[3,2],'311':[3,1,1],'221':[2,2,1]};let k='32',d=1,out,sl;
 const go=()=>{const g=c.clear(),m=S[k],n=m.reduce((a,b)=>a+b),w=44;cells(m).forEach(u=>g.cell(26+u[1]*w,146-(u[0]+1)*w,w-3,w-3,mono(u[1],u[0]),id(u)==='0,0'?'mist':'teal',id(u)==='0,0'?'muted':'white',16));const e=Math.min(d,n-1);for(let i=0;i<n-e;i++)g.rect(200+i*18,128,16,16,'gold','none',2);for(let i=1;i<=e;i++)g.rect(200,128-i*18,16,16,'purple','none',2);
  const B=cells(m).filter(u=>id(u)!=='0,0'),L=[];(function f(i,a,b,r){if(!r){L.push([a,b]);return}for(let j=i;j<B.length;j++)f(j+1,a+B[j][1],b+B[j][0],r-1)})(0,0,0,e);out('The hook has '+n+' boxes, '+e+' of them above the bottom row. The Macdonald number is '+poly(L)+'.')};
 t.pick('Shape μ',Object.keys(S),v=>{k=v;go()}).value=k;t.slider('Boxes above the bottom row',0,4,d,v=>{d=v;go()});out=t.say();go();
});
widget('two','Voting fillings',t=>{
 const c=t.canvas(170);const S={'21':[2,1],'22':[2,2],'211':[2,1,1],'221':[2,2,1],'222':[2,2,2]};let k='221',l='32',out,sel;const parts=(n,m=n)=>n?Array.from({length:Math.min(n,m)},(_,i)=>Math.min(n,m)-i).flatMap(a=>parts(n-a,a).map(r=>[a,...r])):[[]];
 const go=()=>{const g=c.clear(),m=S[k],O=order(m),lam=[...l].map(Number),F=[];(function f(i,left,s){if(i<0){F.push({...s});return}for(let a=1;a<=lam.length;a++){if(!left[a-1])continue;const used=lam[a-1]-left[a-1];if(a>1&&lam[a-2]-left[a-2]<=used)continue;const L=left.slice();L[a-1]--;s[id(O[i])]=a;f(i-1,L,s)}})(O.length-1,lam.slice(),{});
  const per=Math.min(6,Math.max(F.length,1)),w=Math.min(24,300/per/2.5,120/m.length);F.slice(0,6).forEach((s,i)=>{const x=160-per*(2*w+14)/2+i*(2*w+14)+7,r=count(m,s);draw(g,m,s,x,138,w,{fill:u=>r.des.some(d=>id(d)===id(u))?'gold':null});g.text(x+w-1,154,mono(r.inv,r.maj),'purple',13)});
  const T=F.map(s=>{const r=count(m,s);return[r.inv,r.maj]});out(F.length+' fillings with the content '+l+'. The Macdonald number for λ = '+l+' and μ = '+k+' is '+(T.length?poly(T):'0')+'.')};
 const fill=()=>{const n=S[k].reduce((a,b)=>a+b),L=parts(n).map(p=>p.join(''));sel.replaceChildren(...L.map(v=>{const o=document.createElement('option');o.value=o.textContent=v;return o}));if(!L.includes(l))l=L[1];sel.value=l};
 t.pick('Shape μ',Object.keys(S),v=>{k=v;fill();go()}).value=k;sel=t.pick('Shape λ',['32'],v=>{l=v;go()});out=t.say();fill();go();
});
steps('turn','A triple is a circle',['Upper left 1, right 3, lower 2. Going round 1, 3, 2 and back to 1, the numbers fall except once.','Make the smallest number the largest: replace 1 by 4. Now we go round 4, 3, 2.','The direction of rotation is the same. So an inversion triple stays an inversion triple.'],(i,g)=>{
 const v=i?[4,3,2]:[1,3,2],P=[[90,40],[230,40],[90,130]];g.arrow(112,40,206,40,'purple',2.5);g.arrow(212,54,110,120,'purple',2.5);g.arrow(90,108,90,62,'purple',2.5);P.forEach(([x,y],k)=>g.node(x,y,v[k],k===0?'gold':'teal',19,'white'));if(i>1)g.text(168,84,'↻','red',30);
},166);
lesson({scene:'turn',frames:[0,0,1,2],title:'Fill, count, add',question:'In the shape 21 the upper number is 3 and the two lower numbers are 1 and 2. What is the term?',options:['t','q','1'],correct:0,link:'3 stands above 1, so there is one descent and maj = 1. In the bottom row 1, 2 no left number is larger. The upper row has only one box, so there is no triple and inv = 0.',next:['fill','line','cancel']});
})();
