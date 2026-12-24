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
{ // ---- second pass ----
const mn=v=>String(v).replace('-','−'),sum=a=>a.reduce((x,y)=>x+y,0),sup=n=>String(n).replace('-','⁻').replace(/\d/g,q=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[q]),conj=mu=>Array.from({length:mu[0]},(_,j)=>mu.filter(p=>p>j).length);
const wtx=(q,t)=>(q||t)?(q?'q'+(q>1?sup(q):''):'')+(t?'t'+(t>1?sup(t):''):''):'1';
const tap=(els,fn)=>els.forEach(e=>{e.style.cursor='pointer';e.addEventListener('click',fn)});
const shp={'3, 2':[3,2],'2, 2':[2,2],'4, 1':[4,1],'2, 2, 1':[2,2,1],'3, 1, 1':[3,1,1],'3, 2, 1':[3,2,1]};
widget('build','Fill the boxes yourself',t=>{
 const c=t.canvas(170);let m='3, 2',w=[2,3,1,3,2],out;const go=()=>{const g=c.clear(),mu=shp[m],r=stats(mu,w),C=cellsOf(mu),s=50;C.forEach(([i,j],k)=>{const X=20+j*s,Y=8+(mu.length-1-i)*s,d=r.des.includes(k);tap([g.rect(X,Y,s-5,s-5,d?'gold':'mint','none',5),g.text(X+22,Y+23,w[k],d?'white':'ink',20)],()=>{w[k]=w[k]%4+1;go()})});g.text(270,40,'maj = '+r.maj,'gold',17,'middle',700);g.text(270,72,'inv = '+r.inv,'purple',17,'middle',700);const corr=sum(r.des.map(k=>mu[C[k][0]]-1-C[k][1]));out('Tap a box to change its number. Gold boxes are descents. '+r.pairs.length+(r.pairs.length===1?' attack counts':' attacks count')+', minus '+corr+' for boxes to the right of descents: inv = '+r.inv+'.')};
 t.pick('Rows from below',Object.keys(shp),v=>{m=v;w=cellsOf(shp[m]).map((_,k)=>1+(k*5+2)%4);go()}).value=m;out=t.say();go();
});
widget('attack','Whom does a box attack?',t=>{
 const c=t.canvas(170),mu=[5,5,4];let k=6,out;const go=()=>{const g=c.clear(),C=cellsOf(mu),s=48;C.forEach((u,a)=>{const hit=att(C[k],u)&&a>k,by=att(u,C[k])&&a<k,f=a===k?'gold':hit?'teal':by?'purple':'mist';tap([g.rect(36+u[1]*s,10+(2-u[0])*s,s-4,s-4,f,'none',5),g.text(58+u[1]*s,32+(2-u[0])*s,a+1,f==='mist'?'muted':'white',14)],()=>{k=a;go()})});const n=C.filter((u,a)=>a>k&&att(C[k],u)).length,z=C.filter((u,a)=>a<k&&att(u,C[k])).length;out('Tap any box. The numbers show the reading order. Box '+(k+1)+' attacks the '+n+' green boxes, which come directly after it in reading order. The '+z+' purple boxes, directly before it, attack it.')};
 out=t.say();go();
});
const perms=c=>{const r=[],a=[...c].sort((x,y)=>x-y),go=(p,l)=>{if(!l.length){r.push(p);return}l.forEach((v,i)=>{if(i&&l[i-1]===v)return;go([...p,v],[...l.slice(0,i),...l.slice(i+1)])})};go([],a);return r};
const sup5={'1, 2, 3, 4, 5':[1,2,3,4,5],'1, 1, 2, 3, 4':[1,1,2,3,4],'1, 1, 2, 2, 3':[1,1,2,2,3],'1, 1, 1, 2, 2':[1,1,1,2,2]},s5={'3, 2':[3,2],'4, 1':[4,1],'3, 1, 1':[3,1,1]};
const tally=(mu,W)=>{const T={};W.forEach(w=>{const r=stats(mu,w);(T[r.inv+','+r.maj]||=[]).push(w)});return T};
widget('mirror','Two tables, mirrored',t=>{
 const c=t.canvas(190);let m='3, 2',q='1, 1, 2, 3, 4',out;const go=()=>{const g=c.clear(),mu=s5[m],W=perms(sup5[q]),A=tally(mu,W),B=tally(conj(mu),W);let ok=true;[[A,8,'μ'],[B,168,'μ′']].forEach(([T,x,n],z)=>{const K=Object.keys(T).map(k=>k.split(',').map(Number)),I=Math.max(...K.map(k=>k[0])),J=Math.max(...K.map(k=>k[1])),s=Math.min(20,126/(Math.max(I,J)+1));g.text(x+72,10,n,z?'purple':'teal',14);for(let i=0;i<=I;i++)for(let j=0;j<=J;j++){const v=(T[i+','+j]||[]).length;g.cell(x+16+i*s,24+(J-j)*s,s-1.5,s-1.5,v||'',v?(z?'lilac':'mint'):'white','ink',Math.min(11,s*.6))}g.text(x+16+(I+1)*s/2,34+(J+1)*s,'inv →','muted',10.5);g.text(x+5,24+(J+1)*s/2,'↑','muted',12);g.text(x+16,16,'maj','muted',10.5)});for(const k in A){const [i,j]=k.split(',');if((B[j+','+i]||[]).length!==A[k].length)ok=false}out(W.length+' fillings of each shape. A box shows how many have this inv and this maj. '+(ok?'Exchange the two directions and one table becomes the other.':'!'))};
 t.pick('Shape μ',Object.keys(s5),v=>{m=v;go()}).value=m;t.pick('Numbers used',Object.keys(sup5),v=>{q=v;go()}).value=q;out=t.say();go();
});
widget('lists','The cheap matching',t=>{
 const c=t.canvas(190);let i=0,out;const mu=[3,2],W=perms([1,1,2,3,4]),A=tally(mu,W),B=tally([2,2,1],W),K=Object.keys(A).filter(k=>A[k].length>1&&A[k].length<6);const go=()=>{const g=c.clear(),[a,b]=K[i].split(','),L=A[K[i]],R=B[b+','+a];const n=L.length,h=184/n;L.forEach((w,j)=>{const y=2+j*h,s=Math.min(18,(h-4)/3);draw(g,mu,w,52,y+s/2,s,()=>'mint');draw(g,[2,2,1],R[j],216,y,s,()=>'lilac');g.line(52+3*s+6,y+1.5*s,208,y+1.5*s,'gold',2)});out('Left: all '+n+' fillings with inv '+a+' and maj '+b+', in dictionary order. Right: all fillings of the flipped shape with inv '+b+' and maj '+a+'. The first goes to the first, and so on. It works, but only because both lists happen to be equally long.')};
 t.button('Other scores',()=>{i=(i+1)%K.length;go()},t.row());out=t.say();go();
});
const cols={'q − t':[[1,1,0],[-1,0,1]],'1 + q':[[1,0,0],[1,1,0]],'1 − q':[[1,0,0],[-1,1,0]],'q + t − 1':[[1,1,0],[1,0,1],[-1,0,0]]};
const poly=L=>{const m={};L.forEach(([s,a,b])=>m[a+','+b]=(m[a+','+b]||0)+s);const K=Object.keys(m).filter(k=>m[k]).sort((x,y)=>{const [a,b]=x.split(',').map(Number),[c,d]=y.split(',').map(Number);return a+b-c-d||a-c});return K.length?K.map((k,z)=>{const v=m[k],w=wtx(...k.split(',').map(Number));return(z?(v<0?' − ':' + '):v<0?'−':'')+(Math.abs(v)===1?w:Math.abs(v)+(w==='1'?'':w))}).join(''):'0'};
widget('collections','Multiply two collections',t=>{
 const c=t.canvas(170);let a='1 + q',b='1 − q',out;const go=()=>{const g=c.clear(),A=cols[a],B=cols[b],s=48,P=[];B.forEach((o,j)=>g.node(110+j*s,22,wtx(o[1],o[2]),o[0]>0?'blue':'red',15));A.forEach((o,i)=>{g.node(56,64+i*38,wtx(o[1],o[2]),o[0]>0?'blue':'red',15);B.forEach((p,j)=>{const z=[o[0]*p[0],o[1]+p[1],o[2]+p[2]];P.push(z);g.cell(90+j*s,48+i*38,s-6,32,wtx(z[1],z[2]),z[0]>0?'sky':'rose','ink',13)})});g.text(280,40,'blue: +','blue',12);g.text(280,60,'red: −','red',12);out('('+a+') · ('+b+') = '+poly(P)+'. The table has '+P.length+' pairs. Pairs of equal weight and different colour cancel.')};
 t.pick('First',Object.keys(cols),v=>{a=v;go()}).value=a;t.pick('Second',Object.keys(cols),v=>{b=v;go()}).value=b;out=t.say();go();
});
widget('bricks','Lay the bricks',t=>{
 const Q={'(2) by one brick of 2':[[2],[2]],'(2) by bricks 1, 1':[[2],[1,1]],'(1,1) by bricks 1, 1':[[1,1],[1,1]],'(3) by bricks 2, 1':[[3],[2,1]],'(3) by bricks 1, 1, 1':[[3],[1,1,1]],'(2,1) by bricks 2, 1':[[2,1],[2,1]],'(2,1) by bricks 1, 1, 1':[[2,1],[1,1,1]]};let k='(3) by bricks 2, 1',i=0,out;const c=t.canvas(130);const all=(lam,nu)=>{const R=[],go=(r,left,row,acc)=>{if(r===lam.length){if(!left.length)R.push(acc);return}const have=sum(row.map(b=>b[0]));if(have===lam[r]){go(r+1,left,[],[...acc,row]);return}[...new Set(left)].forEach(v=>{if(have+v>lam[r])return;const l=left.slice();l.splice(l.indexOf(v),1);(row.length?[-1]:[1,-1]).forEach(s=>go(r,l,[...row,[v,s]],acc))})};go(0,nu,[],[]);return R};const go=()=>{const g=c.clear(),[l,n]=Q[k],R=all(l,n);i%=R.length;const P=R[i];let z=0,s=1;P.forEach((row,r)=>{let x=40;row.forEach(([v,e])=>{g.cell(x,12+r*50,v*62-6,40,e>0?'z'+(v>1?sup(v):''):'−1',e>0?'blue':'red','white',16);x+=v*62;if(e>0)z+=v;else s=-s})});const T={};R.forEach(q=>{let y=0,e=1;q.flat().forEach(([v,f])=>f>0?y+=v:e=-e);T[y]=(T[y]||0)+e});const str=Object.keys(T).map(Number).filter(q=>T[q]).sort((x,y)=>y-x).map((q,j)=>(j?(T[q]<0?' − ':' + '):T[q]<0?'−':'')+(q?(Math.abs(T[q])>1?Math.abs(T[q]):'')+'z'+(q>1?sup(q):''):Math.abs(T[q]))).join('');out('Pattern '+(i+1)+' of '+R.length+', worth '+(s<0?'−':'+')+(z?'z'+(z>1?sup(z):''):'1')+'. All together: '+str+'. This is one coefficient of the operation f[z].')};
 t.pick('Cover',Object.keys(Q),v=>{k=v;i=0;go()}).value=k;t.button('Next pattern',()=>{i++;go()},t.row());out=t.say();go();
});
widget('geometric','An endless sum that divides',t=>{
 const c=t.canvas(150);let q=.6,n=4,out;const go=()=>{const g=c.clear(),L=1/(1-q),W=290/L;let x=14;for(let i=0;i<=n;i++){const w=W*q**i;g.rect(x,34,Math.max(w-1,.5),40,i%2?'mint':'teal','none',1);if(w>22)g.text(x+w/2,54,i?'q'+(i>1?sup(i):''):'1',i%2?'ink':'white',13);x+=w}g.rect(14,34,290,40,'none','ink',1);g.text(14,20,'0','muted',11.5);g.text(304,20,'1/(1 − q) = '+L.toFixed(3),'muted',11.5,'end');const s=(1-q**(n+1))/(1-q);g.text(160,104,'sum so far: '+s.toFixed(3),'teal',15,'middle',700);g.text(160,130,'times (1 − q): '+(1-q**(n+1)).toFixed(3),'purple',15,'middle',700);out('With '+(n+1)+' terms, the sum times (1 − q) is 1 − q'+sup(n+1)+' = '+(1-q**(n+1)).toFixed(4)+'. All middle terms cancel. With endlessly many terms the result is exactly 1.')};
 t.slider('q',.1,.9,q,v=>{q=v;go()},.05);t.slider('Last power',0,20,n,v=>{n=v;go()});out=t.say();go();
});
widget('corner','Look for a lone corner',t=>{
 const Q={'(2)':[2],'(1,1)':[1,1],'(2,1)':[2,1],'(2,2)':[2,2],'(3,1)':[3,1],'(2,1,1)':[2,1,1]};let k='(2,1)',out;const c=t.canvas(210);const go=()=>{const g=c.clear(),nu=Q[k],cj=conj(nu);let L=[[1,0,0]];const F=[];nu.forEach((r,i)=>{for(let j=0;j<r;j++){const leg=cj[j]-1-i,arm=r-1-j;F.push('('+wtx(0,leg+1)+' − '+wtx(arm,0)+')');L=L.flatMap(([s,a,b])=>[[s,a,b+leg+1],[-s,a+arm,b]])}});const M={};L.forEach(([s,a,b])=>(M[a+','+b]||=[]).push(s));const I=Math.max(...L.map(l=>l[1])),J=Math.max(...L.map(l=>l[2])),sx=Math.min(48,260/(I+1)),sy=Math.min(30,166/(J+1));for(let a=0;a<=I;a++)for(let b=0;b<=J;b++){const v=M[a+','+b]||[],top=b===J&&v.length;g.rect(44+a*sx,10+(J-b)*sy,sx-3,sy-3,top?'sand':'mist',top?'gold':'none',3);v.forEach((s,z)=>g.circle(44+a*sx+(sx-3)/2+(z-(v.length-1)/2)*Math.min(11,sx/v.length),10+(J-b)*sy+(sy-3)/2,Math.min(5,sy/3),s>0?'blue':'red'))}g.text(30,20,'t'+sup(J),'gold',12);g.text(30,10+(J+.5)*sy,'t⁰','muted',12);g.text(44+(I+1)*sx/2,204,'power of q →','muted',11.5);out('Shape '+k+': '+F.join('')+'. Multiplied out it has '+L.length+' objects. In the gold corner stands '+(M['0,'+J]||[]).length+' object of weight '+wtx(0,J)+', all alone. All others have less t.')};
 t.pick('Shape ν',Object.keys(Q),v=>{k=v;go()}).value=k;out=t.say();go();
});
widget('between','Boxes between a locked pair',t=>{
 const c=t.canvas(140);let B=[0,1,1,0],out;const go=()=>{const g=c.clear(),x=i=>30+i*52;g.node(x(0),70,'1','gold',17);g.node(x(5),70,'0','gold',17);B.forEach((v,i)=>{tap([g.circle(x(i+1),70,17,v?'purple':'teal'),g.text(x(i+1),70.5,v,'white',15)],()=>{B[i]=1-B[i];go()});const l=v?[x(i+1),x(5)]:[x(0),x(i+1)],y=v?28-i*5:112+i*6;g.path('M'+l[0]+' '+(v?50:90)+'Q'+(l[0]+l[1])/2+' '+(v?y-14:y+14)+' '+l[1]+' '+(v?50:90),v?'purple':'teal',2,'none')});g.text(x(0),42,'y','gold',14);g.text(x(5),98,'z','gold',14);out('Tap the middle boxes. Each 0 is attacked by the 1 in y (green arc). Each 1 attacks the 0 in z (purple arc). So each middle box gives exactly one inversion: '+B.length+' in all, whatever you do.')};
 out=t.say();go();
});
widget('parity','Which ends belong together?',t=>{
 const c=t.canvas(130);let n=4,s=1,out;const go=()=>{const g=c.clear(),w=Math.min(46,280/Math.max(n,1)),x=i=>160+(i-n/2)*w;for(let i=0;i<n;i++)g.line(x(i),60,x(i+1),60,i%2?'purple':'gold',4);for(let i=0;i<=n;i++){const p=s*(i%2?-1:1);g.node(x(i),60,p>0?'+':'−',p>0?'blue':'red',Math.min(15,w*.42))}g.text(x(0),98,'T','teal',16,'middle',700);const last=n===0?'T and U':n%2?'T':'U';if(n)g.text(x(n),98,last,'teal',16,'middle',700);g.text(160,18,'gold: rule g, purple: rule f','muted',12);out(n===0?'No lines: this object was left over by both rules. It belongs to T and to U and is matched with itself.':n%2?n+(n===1?' line':' lines')+', an odd number. The last line is a g line, so f has no partner here: the end is in T. The colours differ, so both ends cancel.':n+' lines, an even number. The last line is an f line, so g has no partner here: the end is in U. The colours agree, so we match the ends.')};
 t.slider('Lines',0,9,n,v=>{n=v;go()});t.button('Other colour at the start',()=>{s=-s;go()},t.row());out=t.say();go();
});
widget('room','Is there room for the numbers?',t=>{
 const nu=[3,2,1];let L=[2,2,2],out;const c=t.canvas(150);const go=()=>{const g=c.clear(),fill=[[],[],[]];let bad=[];[0,1,2].forEach(a=>{for(let z=0;z<L[a];z++){let r=0;for(let i=a;i>=0;i--)if(fill[i].length<nu[i]){r=1;fill[i].push(a+1);break}if(!r)bad.push(a+1)}});nu.forEach((n,i)=>{for(let j=0;j<n;j++){const v=fill[i][j];g.cell(30+j*44,100-i*44,40,40,v||'',v?['','teal','purple','gold'][v]:'white',v?'white':'ink',17);if(!v)g.rect(30+j*44,100-i*44,40,40,'none','line',4)}g.text(16,120-i*44,i+1,'muted',12)});bad.forEach((v,j)=>g.node(200+(j%3)*34,40+Math.floor(j/3)*34,v,'red',14));if(bad.length)g.text(234,18,'no place','red',13);const S=q=>q.map((_,i)=>sum(q.slice(0,i+1)));out('Shape 3, 2, 1. The number i may stand only in rows 1 to i. Supply '+L.join(', ')+': sums '+S(L).join(', ')+' against room '+S(nu).join(', ')+'. '+(sum(L)!==6?'Use six numbers in all.':bad.length?'Not enough room low down, so no survivor exists.':'There is room, so survivors can exist.'))};
 [0,1,2].forEach(i=>t.slider('How many '+(i+1)+'s',0,6,L[i],v=>{L[i]=v;go()}));out=t.say();go();
});
widget('detobj','Choose one object from each row',t=>{
 const M=[[2,1,3],[1,4,1],[2,1,1]],P=[[0,1,2],[1,2,0],[2,0,1],[0,2,1],[2,1,0],[1,0,2]];let i=0,out;const c=t.canvas(150);const go=()=>{const g=c.clear(),p=P[i],s=i<3?1:-1;M.forEach((r,a)=>r.forEach((v,b)=>g.cell(24+b*48,8+a*46,44,42,v,p[a]===b?(s>0?'blue':'red'):'mist',p[a]===b?'white':'muted',18)));g.text(240,50,s>0?'sign +':'sign −',s>0?'blue':'red',17,'middle',700);const v=M.reduce((q,r,a)=>q*r[p[a]],1);g.text(240,84,p.map((b,a)=>M[a][b]).join(' · ')+' = '+v,'ink',15);const T=P.map((q,j)=>(j<3?1:-1)*M.reduce((z,r,a)=>z*r[q[a]],1));out('Choice '+(i+1)+' of 6: one box in each row and column. If each box is a bag with that many objects, this choice gives '+v+(s>0?' blue':' red')+(v===1?' object':' objects')+'. All six: '+T.map((q,j)=>(j&&q>=0?'+ ':q<0?'− ':'')+Math.abs(q)).join(' ')+' = '+mn(sum(T))+'.')};
 t.button('Next choice',()=>{i=(i+1)%6;go()},t.row());out=t.say();go();
});
steps('repeat','A repeated middle index',['An object of det(AB): row 1 goes to column 3, row 2 to column 1, row 3 to column 2. Each path has a middle stop.','Rows 1 and 2 use the same middle stop. This is the case that must cancel.','Exchange the second halves of these two paths.','The columns of rows 1 and 2 have changed places. So the sign has changed, and the partner has the opposite colour.'],(i,g)=>{
 const X=[50,160,270],Y=[30,76,122],k=[1,1,2],s=i>1?[0,2,1]:[2,0,1];[['row','ink'],['middle','muted'],['column','ink']].forEach(([w,co],j)=>g.text(X[j],8,w,co,12));Y.forEach((y,r)=>{const h=i>0&&r<2;g.arrow(X[0],y,X[1],Y[k[r]],h?'gold':'line',h?3:2,14);g.arrow(X[1],Y[k[r]],X[2],Y[s[r]],h?(r?'purple':'teal'):'line',h?3:2,14)});Y.forEach((y,r)=>X.forEach((x,j)=>g.node(x,y,r+1,j===1?(i>0&&r===1?'gold':'muted'):'blue',12)));g.text(160,150,i>1?'sign −':'sign +',i>1?'red':'blue',15,'middle',700);
},162);
widget('orders','Two orders for signed numbers',t=>{
 const c=t.canvas(110);let o='for q',a=-1,b=2,out;const go=()=>{const g=c.clear(),L=o==='for q'?[1,-1,2,-2,3,-3]:[1,2,3,-3,-2,-1],f=v=>v<0?Math.abs(v)+' with a bar':String(v);L.forEach((v,i)=>{const X=14+i*50,on=v===a||v===b;if(on)g.rect(X-3,31,48,42,'none','gold',6);g.cell(X,34,42,36,Math.abs(v),v<0?'red':'blue','white',17);if(v<0)g.line(X+15,40,X+27,40,'white',2)});g.text(160,14,'small → large','muted',12);const i=L.indexOf(a),j=L.indexOf(b);out('Order '+o+'. '+(a===b?(a>0?'Equal positive numbers: the later one counts as larger, so there is no inversion.':'Equal negative numbers: the earlier one counts as larger, so there is an inversion.'):f(a)+' is '+(i<j?'smaller':'larger')+' than '+f(b)+' here. If the first attacks the second, this is '+(i<j?'no':'an')+' inversion.'))};const V={'1':1,'1 with a bar':-1,'2':2,'2 with a bar':-2,'3':3,'3 with a bar':-3};
 t.pick('Order',['for q','for t'],v=>{o=v;go()}).value=o;t.pick('First number',Object.keys(V),v=>{a=V[v];go()}).value='1 with a bar';t.pick('Second number',Object.keys(V),v=>{b=V[v];go()}).value='2';out=t.say();go();
});
}
lesson({scene:'chase',frames:[0,1,3,6],title:'Follow the partners',question:'Why can the path never get stuck in the middle?',options:['Each middle object has a partner for both rules','The path is always short','The signs never change'],correct:0,link:'So a path that starts in one remainder must end in a remainder.',next:['divide','swap','machine']});
})();
