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
// ---- second pass ----
steps('score','Score one filling, step by step',['A filling of the shape 3, 2. Below stand 2, 1, 3, above 1 and 4.','First column: 1 stands above 2. The upper number is not larger, so there is no descent.','Second column: 4 stands above 1. The upper number is larger: a descent. It is the top box, so it gives 1 point. maj = 1.','Now the only triple: upper left 1, right 4, lower 2. Go round: 1, 4, 2, back to 1. From 4 it falls to 2 and to 1: an inversion triple.','The bottom row 2, 1, 3: only 2 before 1 is in the wrong order. One more point.','So inv = 2 and maj = 1. The term of this filling is q²t, times x₁²x₂x₃x₄.'],(i,g)=>{
 const s={'0,0':2,'0,1':1,'0,2':3,'1,0':1,'1,1':4},on={1:['1,0','0,0'],2:['1,1','0,1'],3:['1,0','1,1','0,0'],4:['0,0','0,1']}[i]||[];draw(g,[3,2],s,60,150,58,{fill:u=>on.includes(id(u))?(i===1?'muted':i===2?'gold':'purple'):null});
 g.text(276,40,'maj '+(i>1?1:0),'gold',18,'middle',700);g.text(276,74,'inv '+(i>4?2:i>3?2:i>2?1:0),'purple',18,'middle',700);if(i===5)g.text(276,112,'q²t','red',22,'middle',700)
},164);
widget('attack','Which boxes does it attack?',t=>{
 const c=t.canvas(176),m=[5,4,2];let u=[1,2],out;const go=()=>{const g=c.clear(),w=48,V=cells(m).filter(v=>sees(u,v)),D=u[0]?[u[0]-1,u[1]]:null;cells(m).forEach(v=>{const me=id(v)===id(u),at=V.some(z=>id(z)===id(v)),d=D&&id(v)===id(D),n=order(m).findIndex(z=>id(z)===id(v))+1;const el=g.svg;g.cell(40+v[1]*w,160-(v[0]+1)*w,w-3,w-3,n,me?'gold':at?'purple':d?'sand':'mist',me||at?'white':'ink',16)});
  out('The numbers show the reading order. The gold box attacks the '+V.length+' purple ones: the rest of its row, and in the row below those further left. '+(D?'The box directly below (yellow) is just out of reach. ':'')+'Arm: '+(m[u[0]]-1-u[1])+'.')};
 const r=t.row();t.button('Next box',()=>{const O=order(m),i=O.findIndex(z=>id(z)===id(u));u=O[(i+1)%O.length];go()},r);t.button('Previous box',()=>{const O=order(m),i=O.findIndex(z=>id(z)===id(u));u=O[(i+O.length-1)%O.length];go()},r);out=t.say();go();
});
widget('truth','A triple counts 0 or 1',t=>{
 const c=t.canvas(170);let x=1,y=2,z=3,out;const go=()=>{const g=c.clear(),i=(a,b)=>a>b?1:0,A=i(x,z),B=i(z,y),D=i(x,y),T=A+B-D;g.arrow(76,40,146,40,A?'purple':'line',3);g.arrow(158,58,72,122,B?'purple':'line',3);g.line(54,64,54,112,D?'gold':'line',4);g.node(54,40,x,'teal',20);g.node(170,40,z,'teal',20);g.node(54,136,y,'teal',20);
  [['x > z ?',A,'purple',1],['z > y ?',B,'purple',1],['x > y ?',D,'gold',-1]].forEach(([s,v,k,f],j)=>{g.text(236,30+j*30,s,'ink',14);g.text(292,30+j*30,v?(f>0?'+1':'−1'):'0',v?k:'muted',17,'middle',700)});g.line(262,118,306,118,'ink',1.5);g.text(292,138,T,T?'red':'ink',22,'middle',700);
  out('Together '+T+'. '+(T?'An inversion triple: going x → z → y the numbers fall round the circle.':'Not an inversion triple.')+' Try to get 2 or −1: it is impossible.')};
 t.slider('x, upper left',1,4,x,v=>{x=v;go()});t.slider('z, right',1,4,z,v=>{z=v;go()});t.slider('y, below',1,4,y,v=>{y=v;go()});out=t.say();go();
});
widget('dominate','Compare two shapes row by row',t=>{
 const c=t.canvas(176),parts=(n,m=n)=>n?Array.from({length:Math.min(n,m)},(_,i)=>Math.min(n,m)-i).flatMap(a=>parts(n-a,a).map(r=>[a,...r])):[[]],P=parts(6).map(p=>p.join(','));let a=t.arg||'3,2,1',b='4,2',out;const go=()=>{const g=c.clear(),A=a.split(',').map(Number),B=b.split(',').map(Number),S=(p,j)=>p.slice(0,j).reduce((x,y)=>x+y,0);g.shape(A,{x:8,y:14,s:11,paint:()=>['teal']});g.shape(B,{x:8,y:96,s:11,paint:()=>['gold']});let ok=true,ge=true;for(let j=1;j<=6;j++){const u=S(A,j),v=S(B,j);if(u>v)ok=false;if(v>u)ge=false;const X=150+(j-1)*28;g.rect(X,140-u*18,11,u*18,'teal','none',2);g.rect(X+12,140-v*18,11,v*18,'gold','none',2);g.text(X+11,152,j,'muted',11)}g.text(230,166,'boxes in the first j rows','muted',11);
  out('Green ('+a+'), gold ('+b+'). '+(a===b?'The same shape.':ok?'Green is never higher, so green ≤ gold.':ge?'Gold is never higher, so gold ≤ green.':'Each is higher somewhere: the two shapes cannot be compared.'))};
 const s=t.pick('Green',P,v=>{a=v;go()});s.value=a;const q=t.pick('Gold',P,v=>{b=v;go()});q.value=b;out=t.say();go();
});
widget('powers','The unusual operation',t=>{
 const c=t.canvas(170);let q=.5,k='h2',out;const F={h2:['x₁² + x₂² + x₁x₂ + …',.5,.5,'½ p₁² + ½ p₂'],e2:['x₁x₂ + x₁x₃ + …',.5,-.5,'½ p₁² − ½ p₂'],H11:['H for the column (1,1)',null]};
 const go=()=>{const g=c.clear();let A=F[k][1],B=F[k][2],txt=F[k][3];const a=A*(q-1)**2,b=B*(q*q-1),before=[A+B,2*A],after=[a+b,2*a];[['before',before,20],['after',after,180]].forEach(([s,v,x])=>{g.text(x+60,10,s,'muted',13);['x₁²','x₁x₂'].forEach((n,i)=>{const h=v[i]*46;g.rect(x+12+i*54,h<0?90:90-h,42,Math.max(1,Math.abs(h)),h<0?'red':i?'purple':'teal','none',2);g.text(x+33+i*54,h<0?90-10:90-h-10,sm(v[i]),'ink',13);g.text(x+33+i*54,158,n,'ink',14)});g.line(x,90,x+124,90,'line',1.5)});g.arrow(146,60,176,60,'gold',2.5);
  out(F[k][0]+' = '+txt+'. After the operation: p₁² is multiplied by (q − 1)², p₂ by q² − 1. The two bars are the coefficients of x₁² and x₁x₂ for q = '+q+'.')};
 const sm=x=>Math.abs(x)<5e-4?'0':x.toFixed(2).replace('-','−');const s=t.pick('Polynomial',[['h2','x₁² + x₁x₂ + …'],['e2','x₁x₂ + …']],v=>{k=v;go()});t.slider('q',0,2,q,v=>{q=v;go()},.1);out=t.say();go();
});
steps('push','The last point loses sight of b',['Five points. The last one sees b and two points in between; the first point is out of its sight.','Look at a word with 2 at b and 1 at the end: this pair is an inversion.','A point in between holds 1: together with the 2 at b it is one inversion. If it holds 2, it is one with the 1 at the end. Always exactly one.','Now the last point moves on and loses b. Only the inversion between these two disappears.','So these words had r = 3 inversions with b and the end, and now r − 1 = 2. All other words stay as they were.'],(i,g)=>{
 const L=i>2?292:262,X=[26,112,160,214,L],V=['·','2','1','2','1'],y=90;g.line(8,y,314,y,'line',1.5);const arc=(a,b,c,w)=>g.path(`M${X[a]} ${y-16}Q${(X[a]+X[b])/2} ${y-26-(X[b]-X[a])*.42} ${X[b]} ${y-16}`,c,w);if(i===1||i===2)arc(1,4,'red',2.5);if(i>1){arc(1,2,'purple',2.5);arc(3,4,'purple',2.5)}g.rect(L-152,y+28,152,5,'gold','none',2);g.text(L-76,y+44,'what the last point sees','muted',11);X.forEach((x,k)=>g.node(x,y,i?V[k]:k===1?'b':'',k===4?'gold':k===1?'teal':'muted',14));if(i>0)g.text(X[1]-22,y-14,'b','teal',15,'middle',700);if(i===3)g.text(200,16,'lost: 1 inversion','red',14,'middle',700);if(i===4)g.text(160,16,'q³ becomes q²','purple',17,'middle',700)
},150);
steps('unroll','From the shape to points on a line',['The shape 3, 2 with its reading order: the upper row first, then the lower one.','All boxes go onto one line, evenly spaced, three to a unit.','A box and the one below it are exactly one unit apart. They do not see each other.','Box 2 sees everything less than one unit to its right: its row (nothing more) and box 3, below and further left. These are exactly the boxes it attacks.'],(i,g)=>{
 const O=[[1,0],[1,1],[0,0],[0,1],[0,2]],P=i===0?O.map(([r,c])=>[100+c*42,96-r*42]):[[20,100],[72,100],[176-0,100],[228,100],[280,100]].map((p,k)=>[20+[0,1,3,4,5][k]*50,100]);if(i>0){g.line(6,124,314,124,'line',1.5);for(let k=0;k<6;k++)g.line(38+k*50,120,38+k*50,128,'line',1.5)}
 O.forEach((u,k)=>{const f=i===3?(k===1?'gold':k===2?'purple':'mist'):i===2&&(k===0||k===2)?'gold':u[0]?'teal':'blue';g.cell(P[k][0],P[k][1]-(i?18:0),36,36,k+1,f,f==='mist'?'ink':'white',17)});if(i===2){g.path('M38 74Q113 30 188 74','gold',2.5);g.text(113,38,'distance 1','gold',14,'middle',700)}if(i===3){g.rect(88,136,148,5,'gold','none',2);g.text(162,152,'less than 1','muted',12)}
},164);
steps('orders','Two orders of the letters',['Letters with a bar are negative. Only the size decides about the variable x.','For the first test each negative letter stands directly after its positive twin.','For the second test all positive letters come first and the negative ones follow in reverse order.','So in the second order everything of size 2 or more lies between 2 and 2̄. That is the trick of Section 8.'],(i,g)=>{
 const A=['1','1̄','2','2̄','3','3̄'],B=['1','2','3','3̄','2̄','1̄'],T=i===0?A:i===1?A:B;T.forEach((s,k)=>{const neg=s.length>1,hot=i===3&&k>0&&k<5;g.node(34+k*50,72,s,neg?'red':'teal',18);if(k)g.text(9+k*50,72,'<',i?'ink':'none',16)});if(i===3){g.rect(66,104,236-16,6,'gold','none',2);g.text(176,124,'size 2 or more','gold',14,'middle',700)}if(i===1)[0,2,4].forEach(k=>g.path(`M${34+k*50} 46Q${59+k*50} 26 ${84+k*50} 46`,'purple',2));
},140);
steps('ladder','The descent slides down by one box',['A column. The box u holds a, the smallest letter that is too low for its row. All other letters here are at least as large.','Because a is so small, u is not a descent, but the box above it is.','Points: the box above u has 2 boxes from itself to the top, so it gives 2.','Change a into ā, now the largest letter. The box above is no longer a descent, but u is one.','From u to the top there are 3 boxes: 3 points instead of 2. maj goes up by 1, and the lost factor t of the positive letter is replaced.'],(i,g)=>{
 const V=i>2?['3','ā','4','5']:['3','a','4','5'],x=80;V.forEach((v,k)=>{const d=i>2?k===1:k===2&&i>0;g.cell(x,150-(k+1)*34,46,32,v,d?'gold':k===1?'purple':'mist',d||k===1?'white':'ink',17)});if(i>0)g.text(x+60,i>2?99:65,'descent','gold',14,'start',700);if(i===2||i===4){const a=i===2?2:1,n=4-a;g.line(x-12,150-4*34+2,x-12,150-a*34-3,'red',3);g.text(x-34,150-(a+n/2)*34,n,'red',22,'middle',700)}
},160);
widget('caps','How often can small sizes occur?',t=>{
 const c=t.canvas(170);let m=[4,3,1],j=2,mode=t.arg||'1',out;const go=()=>{const g=c.clear(),w=34;cells(m).forEach(u=>{const on=mode==='1'?u[1]<j:u[0]<j;g.cell(30+u[1]*w,150-(u[0]+1)*w,w-3,w-3,'',on?(mode==='1'?'teal':'purple'):'mist')});const n=cells(m).filter(u=>mode==='1'?u[1]<j:u[0]<j).length;g.text(236,46,'at most',mode==='1'?'teal':'purple',14);g.text(236,84,n,mode==='1'?'teal':'purple',38,'middle',700);g.text(236,122,'boxes','muted',13);
  out(mode==='1'?'First test: in each row the sizes 1 to '+j+' occur at most '+j+' times, and not more often than there are boxes. Together that is the first '+j+' column'+(j>1?'s':'')+': ρ₁ + … + ρ'+'₀₁₂₃₄'[j]+' ≤ '+n+'.':'Second test: the sizes 1 to '+j+' occur only in the lowest '+j+' row'+(j>1?'s':'')+': ρ₁ + … + ρ'+'₀₁₂₃₄'[j]+' ≤ '+n+'.')};
 const s=t.pick('Test',[['1','first (rows without repeats)'],['2','second (nothing too small)']],v=>{mode=v;go()});s.value=mode;t.pick('Shape',['4,3,1','3,2','3,3,1','2,2,2'],v=>{m=v.split(',').map(Number);go()});t.slider('j',1,4,j,v=>{j=v;go()});out=t.say();go();
});
steps('flipcol','Contributions and labels',['A 1̄ in a box gives these powers: q for each box to its left, t for each box from itself to the top. In the bottom row: q to the arm.','These are the labels of the rule: q for the column, t for the row, both counted from 0.','Turn the upper part of each column upside down, and the bottom row from left to right: the first picture becomes the second. So both give the same sums.'],(i,g)=>{
 const m=[3,2,2],A=u=>u[0]?mono(u[1],m.slice(u[0]).filter(r=>r>u[1]).length):mono(m[0]-1-u[1],0),B=u=>mono(u[1],u[0]);const D=(x,f,c)=>cells(m).forEach(u=>g.cell(x+u[1]*42,150-(u[0]+1)*42,39,39,f(u),f(u)==='1'?'mist':c,f(u)==='1'?'ink':'white',14));if(i===0)D(96,A,'purple');if(i===1)D(96,B,'teal');if(i===2){D(14,A,'purple');D(180,B,'teal');g.text(160,90,'↔','gold',24,'middle',700)}
},162);
steps('split','At q = 1 the columns separate',['The shape 3, 2, 1. At q = 1 only the descents matter, and a descent lives in one column.','So we may cut the shape into its columns and fill each of them on its own.','Every filling of the whole is a free choice for each column. A sum over free choices is a product.','The three columns have the heights 3, 2 and 1. Their polynomials are multiplied.'],(i,g)=>{
 const m=[3,2,1],d=i?26:0;cells(m).forEach(u=>g.cell(64+u[1]*(48+d),146-(u[0]+1)*42,40,39,'',['teal','purple','gold'][u[1]]));if(i>1)[0,1].forEach(k=>g.text(120+k*74,125,'×','ink',22,'middle',700));if(i===3)['height 3','height 2','height 1'].forEach((s,k)=>g.text(84+k*74,162,s,['teal','purple','gold'][k],13,'middle',700))
},172);
widget('tabmaj','Standard fillings and their score',t=>{
 const c=t.canvas(170);let l=t.arg||'2,1',out;const all=p=>{const n=p.reduce((a,b)=>a+b,0),o=[];(function f(k,s,pos){if(k>n){o.push(pos);return}p.forEach((r,i)=>{if(s[i]<r&&(!i||s[i-1]>s[i])){const z=[...s];z[i]++;f(k+1,z,[...pos,[i,s[i]]])}})})(1,p.map(()=>0),[]);return o};
 const go=()=>{const g=c.clear(),p=l.split(',').map(Number),T=all(p),per=T.length>3?Math.ceil(T.length/2):T.length,w=Math.min(36,300/per/(p[0]+.7),(T.length>3?58:124)/p.length),L=[];T.forEach((pos,k)=>{const x=160-per*(p[0]*w+16)/2+(k%per)*(p[0]*w+16)+8,y=10+Math.floor(k/per)*82;let maj=0;pos.forEach(([r,q],i)=>{const d=i+1<pos.length&&pos[i+1][0]>r;if(d)maj+=i+1;g.cell(x+q*w,y+r*w,w-2,w-2,i+1,d?'gold':'mist',d?'white':'ink',Math.min(15,w*.55))});L.push([0,maj]);g.text(x+p[0]*w/2,y+p.length*w+9,mono(0,maj),'purple',14)});out('A number is gold if the next one stands in a lower row. Adding the gold numbers gives maj. Together: '+poly(L)+'.')};
 const s=t.pick('Shape λ',['3','2,1','1,1,1','4','3,1','2,2','2,1,1','1,1,1,1','3,2'],v=>{l=v;go()});s.value=l;out=t.say();go();
});
lesson({scene:'turn',frames:[0,0,1,2],title:'Fill, count, add',question:'In the shape 21 the upper number is 3 and the two lower numbers are 1 and 2. What is the term?',options:['t','q','1'],correct:0,link:'3 stands above 1, so there is one descent and maj = 1. In the bottom row 1, 2 no left number is larger. The upper row has only one box, so there is no triple and inv = 0.',next:['fill','line','cancel']});
})();
