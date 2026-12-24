// Pictures for the OPAC-030B explanation. Row 0 is the bottom row; words are in reading order.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const cellsOf=mu=>{const C=[];for(let i=mu.length-1;i>=0;i--)for(let j=0;j<mu[i];j++)C.push([i,j]);return C};
const att=(u,v)=>u[0]===v[0]&&u[1]<v[1]||v[0]===u[0]-1&&v[1]<u[1];
function stats(mu,w){const C=cellsOf(mu),at=(i,j)=>C.findIndex(c=>c[0]===i&&c[1]===j),big=(a,b)=>w[a]>w[b]||w[a]===w[b]&&a>b;let maj=0,inv=0;const des=[],pairs=[];
 C.forEach(([i,j],k)=>{if(i&&big(k,at(i-1,j))){des.push(k);maj+=mu.filter(p=>p>j).length-i;inv-=mu[i]-1-j}});
 C.forEach((u,a)=>C.forEach((v,b)=>{if(a<b&&att(u,v)&&big(a,b)){inv++;pairs.push([a,b])}}));return {maj,inv,des,pairs}}
function draw(g,mu,w,x,y,s,col=()=>'mist',ink=()=>'ink'){const C=cellsOf(mu);C.forEach(([i,j],k)=>{const Y=y+(mu.length-1-i)*s,X=x+j*s,v=w[k];g.cell(X,Y,s-4,s-4,Math.abs(v),col(k),ink(k),s*.42);if(v<0)g.line(X+s*.3,Y+s*.18,X+s*.6,Y+s*.18,ink(k),1.8)});return k=>[x+C[k][1]*s+(s-4)/2,y+(mu.length-1-C[k][0])*s+(s-4)/2]}
steps('scores','Two scores for one filling',['The shape has rows of 3, 3 and 2 boxes. We read it from the top: 5 2, then 7 1 8, then 4 6 3.','maj: 2 is larger than 1 below it, 7 is larger than 4, and 8 is larger than 3. Boxes above add extra points: 1 + 2 + 1 = 4.','inv, first part: a larger number attacks a smaller one 6 times.','inv, second part: subtract the boxes to the right of each descent: 0 + 2 + 0 = 2. So inv = 6 − 2 = 4.'],(i,g)=>{
 const mu=[3,3,2],w=[5,2,7,1,8,4,6,3],r=stats(mu,w),P=draw(g,mu,w,62,8,56,k=>i&&r.des.includes(k)?'gold':'mint',k=>i&&r.des.includes(k)?'white':'ink');
 if(i===2)r.pairs.forEach(([a,b])=>g.arrow(...P(a),...P(b),'purple',2,17));
 if(i===1||i===3)g.text(272,90,i===1?'maj = '+r.maj:'inv = '+r.inv,'gold',16,'middle',700);if(i===2)g.text(272,90,r.pairs.length+' attacks','purple',14);
},180);
const P5=['5','41','32','311','221','2111','11111'];
widget('zeros','The table of results',t=>{
 const c=t.canvas(222);let m=3,out;
 const go=()=>{const g=c.clear(),s=27,x=74,y=26;P5.forEach((p,j)=>{g.text(x+j*s+12,14,p,'muted',9.5);g.text(x-6,y+j*s+12,p,j===m?'gold':'muted',11,'end')});
  for(let i=0;i<7;i++)for(let j=0;j<7;j++){const zero=i<m?j>i:i>m?j<i:false,d=i===j;g.cell(x+j*s,y+i*s,s-3,s-3,i===m?'1':zero?'0':'∗',i===m?'sand':d?'teal':zero?'white':'mist',i===m?'gold':d?'white':zero?'line':'muted',12)}
  g.text(292,y+m*s+12,'row μ','gold',11);out('μ = ('+P5[m].split('').join(',')+'). Rows above it are tested with t, rows below with q. The determinant is the product of the '+6+' green boxes.')};
 t.slider('Position of μ',1,7,4,v=>{m=v-1;go()});out=t.say();go();
});
scene('chase','Follow the partners',7,(i,g)=>{
 const pos=[[36,44],[92,44],[92,116],[148,116],[148,44],[204,44],[204,116],[262,116]],sg=['+','−','+','−','+','−','+'];
 for(let j=0;j<6;j++){const on=j<i;g.line(...pos[j],...pos[j+1],on?(j%2?'purple':'gold'):'line',on?4:2)}
 for(let j=0;j<7;j++){const end=j===0||j===6;g.node(...pos[j],sg[j],j===Math.min(i,6)?'red':end?'teal':'blue',15)}
 g.text(36,18,'T','teal',15,'middle',700);g.text(204,146,'U','teal',15,'middle',700);
 g.line(236,30,262,30,'gold',4);g.text(268,30,'rule g','gold',12,'start');g.line(236,54,262,54,'purple',4);g.text(268,54,'rule f','purple',12,'start');
 return i===0?'Start at an object that the first rule f left over. It is in T and has the sign +.':i<6?'Jump '+i+' uses rule '+(i%2?'g':'f')+'. The sign is now '+sg[i]+'.':i===6?'After 6 jumps rule g has no partner to offer. We are in U, and the sign is + again.':'An even number of jumps joins T with U. The two ends have the same sign and are matched.';
},160);
steps('divide','Dividing by 1 − q',['H is one object of weight q. A list from H is a row of tokens. In front of the bar is the list, behind it one element of S: either 1 or −q.','A list of 1 token with 1 behind the bar has weight q and sign +. The empty list with −q behind the bar has weight q and sign −. They are partners.','The same works for 2 tokens and for 3 tokens. Moving the last token across the bar changes the sign and keeps the weight.','Only the empty list with 1 behind the bar has no partner. So the lists divide by 1 − q.'],(i,g)=>{
 const row=(k,last,x,y,c)=>{for(let j=0;j<k;j++)g.node(x+j*22,y,'q','teal',9);g.line(x+k*22-6,y-13,x+k*22-6,y+13,'ink',2);last?g.node(x+k*22+12,y,'q','red',9):g.text(x+k*22+10,y,'1','ink',15);if(last)g.text(x+k*22+12,y-17,'−','red',12)};
 const show=i===0?1:i===1?2:4;
 row(0,false,30,26);if(i===3)g.rect(12,8,44,36,'none','gold',6);
 for(let k=1;k<show;k++){const y=26+k*36;row(k,false,30,y);row(k-1,true,190,y);g.arrow(122,y,172,y,'gold',2);g.arrow(172,y,122,y,'gold',2)}
 if(i===0){row(2,false,30,74);row(1,true,30,118);g.text(150,74,'list q, q and 1: weight q²','muted',12,'start');g.text(150,118,'list q and −q: weight −q²','muted',12,'start')}
},160);
// the swap of Section 6
function E(D,I,W0,cut=''){const m=D.length,ones=W0.reduce((s,v)=>s+v,0);if(!m||2*ones===m)return W0.slice();
 const no=new Set(cut.split(';')),ok=(a,b)=>I(D[a],D[b])&&!no.has(D[a]+'-'+D[b]);const z=m-1;let j=0;while(j<z&&!ok(j,z))j++;
 if(j===z)return [...E(D.slice(0,z),I,W0.slice(0,z),cut),1-W0[z]];
 const cut1=cut+';'+D[j]+'-'+D[z],rest=A=>A.filter((_,k)=>k!==j&&k!==z),locked=w=>w[j]===1&&w[z]===0;
 const inner=w=>{const r=E(rest(D),I,rest(w),cut),o=[];let p=0;for(let k=0;k<m;k++)o.push(k===j||k===z?w[k]:r[p++]);return o};
 if(locked(W0))return inner(W0);let w=E(D,I,W0,cut1);while(locked(w))w=E(D,I,inner(w),cut1);return w}
function swap(mu,w,a){const C=cellsOf(mu),I=(p,q)=>p<q&&att(C[p],C[q]),below=k=>C.findIndex(c=>c[0]===C[k][0]-1&&c[1]===C[k][1]);let D=C.map((_,k)=>k).filter(k=>w[k]===a||w[k]===a+1);
 const out=new Set();D.forEach(k=>{const b=below(k);if(w[k]===a+1&&b>=0&&w[b]===a){out.add(k);out.add(b)}});D=D.filter(k=>!out.has(k));
 const T=new Map(D.map(k=>[k,w[k]-a])),ones=[...T.values()].reduce((s,v)=>s+v,0);
 if(2*ones!==D.length){const R=new Set(),go=()=>{const K=D.filter(k=>![...R].some(r=>r===k||below(r)===k)),r=E(K,I,K.map(k=>T.get(k)));K.forEach((k,p)=>T.set(k,r[p]))},des=()=>D.find(k=>T.has(below(k))&&T.get(k)===1&&T.get(below(k))===0);
  go();for(let d=des();d!==undefined;d=des()){R.has(d)?R.delete(d):R.add(d);go()}}
 return w.map((v,k)=>T.has(k)?a+T.get(k):v)}
widget('swap','Swap the supplies of 1 and 2',t=>{
 const c=t.canvas(150);const X={'3, 2':[[3,2],[1,2,1,1,2]],'2, 2, 1':[[2,2,1],[2,1,1,1,3]],'4, 2':[[4,2],[2,1,1,1,3,1]],'3, 3':[[3,3],[1,1,2,2,1,1]],'2, 2, 2':[[2,2,2],[1,2,1,1,2,1]]};let mu,w,out;
 const go=()=>{const g=c.clear(),r=stats(mu,w);draw(g,mu,w,30,8,44,k=>w[k]===1?'mint':w[k]===2?'purple':'mist',k=>w[k]===2?'white':'ink');const n=v=>w.filter(z=>z===v).length;g.text(262,40,'maj = '+r.maj,'gold',15);g.text(262,64,'inv = '+r.inv,'gold',15);out('There are '+n(1)+' ones and '+n(2)+' twos. maj = '+r.maj+' and inv = '+r.inv+'.')};
 const set=k=>{mu=X[k][0];w=X[k][1].slice()};set('3, 2');t.pick('Rows',Object.keys(X),v=>{set(v);go()});const r=t.row();t.button('Swap 1s and 2s',()=>{w=swap(mu,w,1);go()},r);
 t.button('New numbers',()=>{let s=w.join('');do{w=w.map((v,k)=>1+((v*7+k*3+s.length+Math.floor(Math.random()*3))%3))}while(w.join('')===s);go()},r);out=t.say();go();
});
steps('signs','Pairing signed fillings',['A signed filling with rows of 3 and 2 boxes, for the order used with t. Red numbers are negative.','The numbers 1 should stay in row 1. But there is a 1 in row 2. The first such number is marked.','Change its sign. The filling now has the opposite sign, but the weight is the same. The two cancel.','A survivor: 1 only in row 1, and 2 only in rows 1 and 2. If the supply is 3 and 2, every row is full of its own number.'],(i,g)=>{
 const mu=[3,2],w=i===3?[2,-2,1,1,-1]:i===2?[2,-1,1,-1,2]:[2,1,1,-1,2];const s=56;if(i===1||i===2)g.rect(60+s-4,20-4,s+4,s+4,'gold','none',6);draw(g,mu,w,60,20,s,k=>w[k]<0?'red':'blue',()=>'white');
 g.text(276,50,'sign '+(w.filter(v=>v<0).length%2?'−':'+'),i===3?'teal':'gold',14);
},140);
scene('machine','The chain of steps',5,(i,g)=>{
 const L=[['A · Z','cancels'],['det A · Z','cancels'],['det A · det C · Z','cancels'],['det L · Z','cancels'],['Z','cancels']],U=['adjoint table, chasing','multiply by the table C','A · C reduces to L, chasing','divide by 6 corner objects'];
 L.forEach(([a],j)=>{const on=j<=Math.min(i,4);g.cell(12,6+j*38,124,24,a,on?(j===4?'teal':'sky'):'mist',on?(j===4?'white':'ink'):'muted',14);if(j<4){g.arrow(74,31+j*38,74,43+j*38,j<i?'gold':'line',2.2);g.text(146,37+j*38,U[j],j<i?'gold':'muted',11,'start')}});
 return ['The tests give 0 for the difference Z, and we know which objects cancel.','Undo the tests with the adjoint table. The factor det A remains.','Multiply by det C, the table of all shapes.','Now the factor can be replaced by det L, which has many zeros.','For 5 boxes, 6 diagonal entries are divided out one after another.','Nothing is left of Z. So each filling of μ has found its partner in the flipped shape.'][i];
},190);
lesson({scene:'chase',frames:[0,1,3,6],title:'Follow the partners',question:'Why can the path never get stuck in the middle?',options:['Each middle object has a partner for both rules','The path is always short','The signs never change'],correct:0,link:'So a path that starts in one remainder must end in a remainder.',next:['divide','swap','machine']});
})();
