// Pictures for the OPAC-009 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const lists={'Pascal row 1, 6, 15, 20, 15, 6, 1':[1,6,15,20,15,6,1,0],'Halves 1, 8, 32, 64, 64, 32, 8':[1,8,32,64,64,32,8,1],'With a dent 1, 5, 12, 6, 12, 5, 1':[1,5,12,6,12,5,1,0]};
widget('tests','Test a list for dents',t=>{
 const c=t.canvas(170);let L=Object.values(lists)[0],a=3,b=3,out;
 const go=()=>{b=Math.min(b,a);sb.set(b);const g=c.clear(),m=Math.max(...L),w=38;
  L.forEach((v,k)=>{const x=10+k*w,f=k===a||k===b?'teal':k===a+1||k===b-1?'gold':'mist';g.rect(x,138-104*v/m,w-6,Math.max(1,104*v/m),f,'none',3);g.text(x+16,128-104*v/m,v,'ink',11);g.text(x+16,152,'h'+k,f==='mist'?'muted':f,12)});
  const s=L[a]*L[b]-L[a+1]*L[b-1];out('Test ('+a+','+b+'): '+L[a]+' × '+L[b]+' − '+L[a+1]+' × '+L[b-1]+' = '+String(s).replace('-','−')+'. '+(s<0?'Negative, so this list has a dent.':s?'Not negative.':'Exactly zero.'))};
 t.pick('List',Object.keys(lists),v=>{L=lists[v];go()});t.slider('a',1,6,3,v=>{a=v;go()});const sb=t.slider('b',1,6,3,v=>{b=v;go()});out=t.say();go();
});
const T=[[60,140],[260,140],[160,30]];
const at=w=>[0,1].map(i=>w.reduce((s,v,j)=>s+v*T[j][i],0)/w.reduce((s,v)=>s+v,0));
steps('cone','The products of size 3',['Three corners: a dot at 3, a bar from 1 to 2, and a zero bar with a dot at 1. None of them is a mixture.',
 'Two dots, at 2 and 1, clash. Their product lies halfway along the bottom edge: h₂h₁ = h₃ + s₍₂,₁₎.','Three dots at 1 clash too. Their product sits right in the middle, an equal mixture of all three corners.'],(i,g)=>{
 g.poly(T,'mint','teal',2,.5);
 [['h₃',-1,18],['s₍₂,₁₎',1,18],['s₍₁,₁₎h₁',0,-14]].forEach(([s,,dy],j)=>{g.circle(...T[j],7,'teal');g.text(T[j][0],T[j][1]+dy,s,'teal',14)});
 if(i>0){const p=at([1,1,0]);g.circle(...p,7,'red');g.text(p[0],p[1]+18,'h₂h₁','red',14)}
 if(i>1){const p=at([1,1,1]);g.circle(...p,7,'red');g.text(p[0]+26,p[1],'h₁³','red',14)}
},172);
const X=(k,w=32)=>24+k*w;
function line(g,y,n=8,w=32){g.line(X(0,w),y,X(n,w),y,'line',1.5);for(let k=0;k<=n;k++){g.line(X(k,w),y-3,X(k,w),y+3,'line',1.5);g.text(X(k,w),y+13,k,'muted',10.5)}}
function bar(g,[a,b],y,c='teal',w=32){if(b===undefined||b===0){g.circle(X(a,w),y,5.5,c);return}g.line(X(b,w),y,X(a,w),y,c,a===b?0:5);g.circle(X(b,w),y,a===b?5.5:4.5,a===b?'white':c,c,2.5);if(a!==b)g.circle(X(a,w),y,4.5,c)}
const nm=p=>p[1]?(p[0]===undefined?'':'('+p[0]+','+p[1]+')'):'dot '+p[0];
widget('bars','Two bars: tidy or tangled?',t=>{
 const c=t.canvas(186);let a=6,b=3,d=4,e=2,out;
 const go=()=>{b=Math.min(b,a);e=Math.min(e,d);sb.set(b);se.set(e);let P=[a,b],Q=[d,e];if(d>a)[P,Q]=[Q,P];const hit=P[0]>Q[0]&&Q[0]>=P[1]&&P[1]>Q[1];
  const g=c.clear();bar(g,[a,b],22,hit?'red':'teal');bar(g,[d,e],42,hit?'red':'purple');line(g,60);
  if(hit){const [A,B]=P,[D,E]=Q,s1=[[A,D+1],[B-1,E]],s2=[[A,E],[D,B]];g.text(12,88,'=','ink',15);s1.forEach((p,j)=>bar(g,p,82+j*16,'teal'));g.text(12,142,'+','ink',15);s2.forEach((p,j)=>bar(g,p,134+j*16,'gold'));line(g,168);
   out('They interlace. The product of '+nm(P)+' and '+nm(Q)+' equals '+s1.map(nm).join(' times ')+' plus '+s2.map(nm).join(' times ')+'.')}
  else{g.text(160,120,'no clash','teal',16,'middle',700);out('No clash. '+(Q[1]>P[1]&&Q[0]<=P[0]||Q[0]===P[0]||Q[1]===P[1]?'One bar lies inside the other.':'The bars do not meet, or they meet without sticking out.')+' This pair is nested, so it cannot be split.')}};
 const mk=(n,v,f)=>t.slider(n,1,7,v,x=>{f(x);go()});
 mk('First bar, top',6,x=>a=x);const sb=mk('First bar, bottom',3,x=>b=x);mk('Second bar, top',4,x=>d=x);const se=mk('Second bar, bottom',2,x=>e=x);out=t.say();go();
});
const sample=[[7,1],[4,2],[3,3],[6,5]];
widget('flat','A flat stretch of growth',t=>{
 const c=t.canvas(190);let x=2,y=4,out;
 const go=()=>{y=Math.max(x,y);sy.set(y);const g=c.clear(),d=[];let v=0;for(let k=1;k<=8;k++){d[k]=v;if(!(k>=x&&k<=y))v--}
  const lo=d[8]||-1;g.rect(X(x)-10,8,X(y+1)-X(x)+20,70,'sand','none',6);
  for(let k=1;k<=8;k++){const Y=k=>14+58*d[k]/lo;if(k<8)g.line(X(k),Y(k),X(k+1),Y(k+1),d[k]===d[k+1]?'gold':'teal',2.5);g.circle(X(k),Y(k),4,k>=x&&k<=y+1?'gold':'teal')}
  g.text(300,16,'growth','muted',10.5);g.rect(X(x)-10,92,X(y)-X(x)+20,66,'sand','none',6);
  sample.forEach((p,j)=>bar(g,p,100+j*16,p[1]>=x&&p[0]<=y?'gold':'teal'));line(g,170);
  const z=sample.filter(p=>p[1]>=x&&p[0]<=y).map(nm);out('Growth is flat on steps '+x+' to '+(y+1)+'. '+(z.length?'These tests become zero: '+z.join(', ')+'.':'No bar fits inside, so no test becomes zero.')+' The other '+(4-z.length)+' stay positive.')};
 t.slider('Interval from',1,7,2,v=>{x=v;go()});const sy=t.slider('Interval to',1,7,4,v=>{y=v;go()});out=t.say();go();
});
const tops=[3,4,6,7],bots=[5,3,2,1],join=[[6,5],[3,3],[4,2],[7,1]];
scene('match','Join tops and bottoms',4,(i,g)=>{
 line(g,150);tops.forEach(a=>{const used=join.slice(0,i).some(p=>p[0]===a);g.circle(X(a),40,7,used?'line':'gold');g.text(X(a),40,'','white',9)});
 bots.forEach((b,j)=>g.circle(X(b),66,7,j<i?'line':j===i?'purple':'teal'));
 g.text(8,40,'','muted',10);g.text(300,40,'tops','gold',11);g.text(300,66,'bottoms','teal',11);
 join.slice(0,i).forEach((p,j)=>bar(g,p,88+j*14,j===i-1?'purple':'teal'));
 return i<4?(i?'Joined '+nm(join[i-1])+'. ':'')+'The largest free bottom is '+bots[i]+'. The nearest free top from there on is '+join[i][0]+'.':'All ends are joined, and there was never a choice. No two bars interlace.';
},172);
const all=[1,3,5,11,18,35,57,102,165,279],nest=[1,2,3,5,7,13,17,28,40,61];
widget('count','Extreme products by size',t=>{
 const c=t.canvas(170);let n=10,out;
 const go=()=>{const g=c.clear();all.forEach((v,j)=>{const x=12+j*30,on=j===n-1;g.rect(x,144-122*v/279,25,122*v/279,on?'sand':'mist','none',3);g.rect(x,144-122*nest[j]/279,25,122*nest[j]/279,on?'gold':'teal','none',3);g.text(x+12,156,j+1,on?'gold':'muted',11)});
  out('Size '+n+': '+all[n-1]+(all[n-1]===1?' product':' products')+', of which '+nest[n-1]+(nest[n-1]===1?' is':' are')+' nested and therefore extreme.')};
 t.slider('Size N',1,10,10,v=>{n=v;go()});out=t.say();go();
});
{ // ---- second pass ----
const mn=v=>String(v).replace('-','−'),sub=n=>String(n).replace(/\d/g,q=>'₀₁₂₃₄₅₆₇₈₉'[q]),sum=a=>a.reduce((x,y)=>x+y,0);
widget('growth','Sizes above, growth below',t=>{
 const c=t.canvas(190);let n=6,k=2,out;const go=()=>{k=Math.min(k,n);const g=c.clear(),L=[1];for(let i=1;i<=n;i++)L[i]=L[i-1]*(n-i+1)/i;const w=300/(n+1),M=Math.max(...L);L.forEach((v,i)=>{g.rect(12+i*w,92-70*v/M,w-4,Math.max(1,70*v/M),i===k||i===k-1?'teal':'mist','none',2);g.text(10+i*w+w/2,84-70*v/M,v,'ink',11)});const r=i=>L[i]/L[i-1];for(let i=1;i<=n;i++){const y=q=>176-58*r(q)/n;if(i<n)g.line(10+i*w,y(i),10+(i+1)*w,y(i+1),'purple',2);g.circle(10+i*w,y(i),i===k?6:4,i===k?'gold':'purple')}g.text(312,112,'growth rates','purple',11.5,'end');out('Row '+n+' of Pascal’s triangle. Growth at step '+k+': '+L[k]+' ÷ '+L[k-1]+' = '+(Math.round(r(k)*100)/100)+'. The rates fall from '+n+' to '+Math.round(100/n)/100+'. When the rate is above 1 the list climbs, below 1 it falls.')};
 t.slider('Row',2,9,n,v=>{n=v;go()});t.slider('Step',1,9,k,v=>{k=v;go()});out=t.say();go();
});
widget('dotbar','A dot meets a bar',t=>{
 const c=t.canvas(170);let a=5,b=2,d=4,out;const go=()=>{b=Math.min(b,a);sb.set(b);const g=c.clear(),hit=a>b&&d>=b&&d<=a;bar(g,[a,b],22,hit?'red':'teal');bar(g,[d],42,hit?'red':'purple');line(g,60);if(hit){const [p,q]=d<a?[[[a],[d,b]],[[b-1],[a,d+1]]]:[[[a,a],[b]],[[a+1],[a-1,b]]];const show=(z,y,co)=>z.forEach((x,j)=>{if(x.length===1&&x[0]===0)g.text(X(0)+12,y+j*16,'1','muted',12);else bar(g,x,y+j*16,co)});g.text(8,92,'=','ink',15);show(p,84,'teal');g.text(8,140,'+','ink',15);show(q,132,'gold');out('Clash. The dot '+d+' lies on the bar from '+b+' to '+a+'. The product splits into the green one plus the gold one.')}else{g.text(160,116,'no clash','teal',16,'middle',700);out(a===b?'A bar of length 0 never clashes with a dot.':'The dot is '+(d>a?'above':'below')+' the bar. This pair is tidy.')}};
 t.slider('Bar, top',1,7,a,v=>{a=v;go()});const sb=t.slider('Bar, bottom',1,7,b,v=>{b=v;go()});t.slider('Dot',1,7,d,v=>{d=v;go()});out=t.say();go();
});
widget('domin','Move one box upwards',t=>{
 const c=t.canvas(186);const S=[5,4,3,2,1];let L=S.slice(),h=[],out;const go=()=>{const g=c.clear();L.forEach((n,i)=>{for(let j=0;j<n;j++)g.rect(12+j*17,12+i*20,15,17,j<S[i]?'teal':'gold','none',2)});const P=q=>q.map((_,i)=>sum(q.slice(0,i+1))),A=P(S),B=P(L),y=v=>164-v*9.6,x=i=>190+i*30;for(const [Q,co] of [[A,'muted'],[B,'gold']])Q.forEach((v,i)=>{if(i)g.line(x(i-1),y(Q[i-1]),x(i),y(v),co,2);g.circle(x(i),y(v),3.5,co)});L.forEach((_,i)=>g.text(x(i),178,i+1,'muted',11));g.text(8,150,'sum of the largest','muted',11.5,'start');g.text(8,165,'1, 2, 3, … numbers →','muted',11.5,'start');out('List: '+L.filter(v=>v).join(', ')+'. Sums from the top: '+B.join(', ')+'. Old sums: '+A.join(', ')+'. The gold line is never below the grey one: the new list dominates the old one.')};
 const r=t.row();t.button('Move a box up',()=>{const M=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const q=L.slice();q[i]++;q[j]--;if(q[j]>=0&&q.every((v,z)=>!z||q[z-1]>=v))M.push(q)}if(M.length)L=M[(L[0]*7+L[1]*3+L[2])%M.length];go()},r);t.button('Start again',()=>{L=S.slice();go()},r);out=t.say();go();
});
widget('factor','Read the pair from the formula',t=>{
 const c=t.canvas(120);let a=5,b=2,out;const go=()=>{b=Math.min(b,a);sb.set(b);const g=c.clear();[['h'+sub(a),52,'ink'],['h'+sub(b),92,'ink'],['−',128,'ink'],['h'+sub(a+1),172,'gold'],[b===1?'1':'h'+sub(b-1),216,'purple']].forEach(([s,x,co])=>g.text(x,40,s,co,24,'middle',700));g.arrow(172,56,130,90,'gold',2);g.arrow(216,56,222,90,'purple',2);g.text(120,104,'a = '+(a+1)+' − 1 = '+a,'gold',14);g.text(238,104,'b = '+(b-1)+' + 1 = '+b,'purple',14);out('The largest index is '+(a+1)+'. It gives a = '+a+'. Its partner has index '+(b-1)+' and gives b = '+b+'. No other pair has this formula.')};
 t.slider('a',1,9,a,v=>{a=v;go()});const sb=t.slider('b',1,9,b,v=>{b=v;go()});out=t.say();go();
});
widget('tangent','How small is a switched-off test?',t=>{
 const c=t.canvas(180);let u=1,out;const go=()=>{const g=c.clear(),x=v=>30+v*130,y=v=>156-v*68;g.line(30,156,310,156,'line',1.5);g.line(30,156,30,14,'line',1.5);let p='M'+x(0)+' '+y(0);for(let i=1;i<=50;i++)p+='L'+x(i/25)+' '+y(1-Math.exp(-i/25));g.path(p,'teal',3,'none');g.line(x(0),y(0),x(2),y(2),'gold',2,true);const v=1-Math.exp(-u);g.line(x(u),y(v),x(u),y(u),'red',2);g.circle(x(u),y(v),5,'teal');g.circle(x(u),y(u),5,'gold');g.text(300,y(.72),'1 − e⁻ᵘ','teal',13,'end');g.text(x(1.45),22,'u','gold',14);out('u = '+u+': the test factor is '+v.toFixed(4)+', the straight line gives '+u+'. Quotient: '+(v/u).toFixed(3)+'. For smaller u it comes closer to 1.')};
 t.slider('u',.05,2,u,v=>{u=v;go()},.05);out=t.say();go();
});
widget('limit','Zoom in until one side vanishes',t=>{
 const c=t.canvas(180);let m=3,r=2,T=.5,out;const go=()=>{const g=c.clear(),x=v=>36+v*260,y=v=>152-v*120;g.line(36,152,300,152,'line',1.5);g.line(36,152,36,20,'line',1.5);for(const [n,co] of [[m,'teal'],[r,'gold']]){let p='';for(let i=1;i<=60;i++){const s=i/60,v=s**(n-r);if(v<=1.05)p+=(p?'L':'M')+x(s)+' '+y(v)}g.path(p,co,3,'none');const v=T**(n-r);if(v<=1.05)g.circle(x(T),y(v),6,co)}g.text(x(1),168,'t = 1','muted',11,'end');g.text(36,168,'t = 0','muted',11);const A=T**(m-r);out('A has '+m+' bars in the window, the rival '+r+'. After dividing by t^'+r+' and at t = '+T+': A gives '+(A>999?'a huge number':+A.toPrecision(3))+', the rival gives 1. '+(m>r?'As t goes to 0, A goes to 0 and the rival does not. The two sides cannot be equal.':m===r?'Both sides keep a fixed size. This is allowed.':'A grows and the rival does not, so we should divide by t^'+m+' instead. Then the rival vanishes, which is allowed.'))};
 t.slider('Bars of A',1,4,m,v=>{m=v;go()});t.slider('Bars of the rival',1,4,r,v=>{r=v;go()});t.slider('t',.02,1,T,v=>{T=v;go()},.02);out=t.say();go();
});
widget('finger','Multiply out a fingerprint',t=>{
 const c=t.canvas(176);let P=[[5,4],[2,1]],out;const go=()=>{P.forEach((p,i)=>{p[1]=Math.min(p[1],p[0]);S[i].set(p[1])});const g=c.clear();P.forEach((p,i)=>bar(g,p,12+i*14,'teal'));line(g,42);const Tm=[0,1,2,3].map(m=>{const ch=P.map((p,i)=>m>>i&1?p[0]+1:p[1]);return{ch:ch.slice().sort((a,b)=>a-b),w:sum(ch),s:(m===1||m===2)?'−':'+'}}).sort((a,b)=>a.w-b.w),M=16;Tm.forEach((q,i)=>{const y=74+i*25,co=i===0?'purple':i===3?'gold':'mist';g.text(8,y,q.s+' δ'+sub(q.ch[0])+'δ'+sub(q.ch[1]),i%3?'muted':co,15,'start',700);g.rect(84,y-9,q.w*200/M,18,co,'none',3);g.text(90+q.w*200/M,y,q.w,'ink',12,'start')});out('Four terms. The bars show the weight: the sum of the small numbers. The lightest term (purple) lists the bottoms '+Tm[0].ch.join(', ')+'. The heaviest (gold) lists the tops plus 1: '+Tm[3].ch.join(', ')+'.')};const S=[];
 P.forEach((p,i)=>{t.slider('Bar '+(i+1)+', top',1,7,p[0],v=>{p[0]=v;go()});S[i]=t.slider('Bar '+(i+1)+', bottom',1,7,p[1],v=>{p[1]=v;go()})});out=t.say();go();
});
const inside=(bars,x,y)=>bars.filter(([a,b])=>b>=x&&a<=y).length;
widget('windows','Count bars in every window',t=>{
 const A={b:[[5,4],[2,1]],d:3},Q={'(4,4), (2,1), dot 4':{b:[[4,4],[2,1]],d:4},'(5,5), (1,1), dot 3':{b:[[5,5],[1,1]],d:3},'(5,2), (4,3), dot 1':{b:[[5,2],[4,3]],d:1}};let k=Object.keys(Q)[0],out;const c=t.canvas(210);const phi=z=>[...z.b.flat(),z.d].sort((a,b)=>b-a);const go=()=>{const g=c.clear(),B=Q[k];g.text(300,14,'A','teal',13);g.text(300,46,'B','purple',13);A.b.forEach((p,i)=>bar(g,p,8+i*12,'teal'));bar(g,[A.d],20,'teal');B.b.forEach((p,i)=>bar(g,p,40+i*12,'purple'));bar(g,[B.d],52,'purple');line(g,70,7);let ok=true;for(let x=1;x<=5;x++){g.text(76+x*40,96,'to '+x,'muted',11);g.text(56,96+x*20,'from '+x,'muted',11);for(let y=x;y<=5;y++){const p=inside(A.b,x,y),q=inside(B.b,x,y);if(q<p)ok=false;g.cell(76+y*40-18,96+x*20-9,36,18,p+' | '+q,q<p?'rose':q>p?'lilac':'mist','ink',11)}}const a=phi(A),b=phi(B);let D=true,s=0;a.forEach((v,i)=>{s+=b[i]-v;if(s<0)D=false});out('Each box: bars of A | bars of B in that window. '+(ok?'B has at least as many everywhere.':'In a red box B has fewer, so B is ruled out.')+' Sorted numbers: A '+a.join(', ')+'; B '+b.join(', ')+'. '+(D?'B dominates A.':'B does not dominate A.')+(ok&&D?' This B is stopped only by the fingerprints: its lower top is 1, not 2.':''))};
 t.pick('Rival B',Object.keys(Q),v=>{k=v;go()}).value=k;out=t.say();go();
});
widget('dotmove','Where can the rival’s dot be?',t=>{
 const c=t.canvas(150);let p=0,q=1,out;const go=()=>{const g=c.clear(),w=32,cc=4-p+q,w2=v=>v;[[[3,1],14],[[8,6],14]].forEach(([b,y])=>bar(g,b,y,'teal'));bar(g,[4],14,'teal');bar(g,[3,1+p],50,'purple');bar(g,[8-q,6],50,'purple');bar(g,[cc],50,cc===4?'purple':'red');line(g,84);g.text(8,14,'A','teal',13);g.text(8,50,'B','purple',13);const L=[3,1+p,8-q,6,cc].sort((a,b)=>b-a),hi=L[0]+L[1],lo=L[3]+L[4];g.text(160,116,'two largest: '+hi+' (needed: at least 14)',hi<14?'red':'teal',13);g.text(160,138,'two smallest: '+lo+' (needed: at most 4)',lo>4?'red':'teal',13);out('The lower bottom moved up by p = '+p+', the upper top down by q = '+q+'. To keep the total 22, the dot must be at 4 − '+p+' + '+q+' = '+cc+'. '+(hi<14||lo>4?'Dominance fails.':'Nothing has moved. Only this case passes.'))};
 t.slider('p',0,2,p,v=>{p=v;go()});t.slider('q',0,2,q,v=>{q=v;go()});out=t.say();go();
});
widget('fillings','Fill a shape with numbers',t=>{
 const Sh={'4':[4],'3, 1':[3,1],'2, 2':[2,2],'2, 1, 1':[2,1,1],'1, 1, 1, 1':[1,1,1,1]},co=['','mint','lilac','sand','rose'];let m='3, 1',r='2, 1, 1',i=0,out;const c=t.canvas(170);const all=(mu,rho)=>{const cells=mu.flatMap((n,a)=>Array.from({length:n},(_,b)=>[a,b])),res=[],T={},left=[0,...rho];const go=j=>{if(j===cells.length){res.push({...T});return}const [a,b]=cells[j];for(let v=1;v<=rho.length;v++)if(left[v]&&(b===0||T[a+','+(b-1)]<=v)&&(a===0||T[(a-1)+','+b]<v)){T[a+','+b]=v;left[v]--;go(j+1);left[v]++;delete T[a+','+b]}};go(0);return res};const go=()=>{const mu=Sh[m],rho=Sh[r],F=all(mu,rho),g=c.clear();i=F.length?(i+F.length)%F.length:0;mu.forEach((n,a)=>{for(let b=0;b<n;b++){const v=F.length?F[i][a+','+b]:'';g.cell(60+b*36,8+a*36,34,34,v,v?co[v]:'white','ink',16)}});g.text(250,30,F.length,F.length?'teal':'red',30,'middle',700);g.text(250,56,F.length===1?'filling':'fillings','muted',12);let d=true,s=0;[0,1,2,3].forEach(k=>{s+=(mu[k]||0)-(rho[k]||0);if(s<0)d=false});out('Shape '+m+' with '+rho.map((n,j)=>n+' × '+(j+1)).join(', ')+'. '+(F.length?'Filling '+(i+1)+' of '+F.length+'. Rows never go down, columns go up.':'No filling exists.')+' The shape '+(d?'dominates or equals':'does not dominate')+' the list of numbers.')};
 t.pick('Shape',Object.keys(Sh),v=>{m=v;i=0;go()}).value=m;t.pick('Numbers',Object.keys(Sh),v=>{r=v;i=0;go()}).value=r;t.button('Next filling',()=>{i++;go()},t.row());out=t.say();go();
});
widget('strips','A product breaks into shapes',t=>{
 const Q={'h₂ h₁':[[2],[[3],[2,1]],'row'],'h₃ h₂':[[3],[[5],[4,1],[3,2]],'row'],'h₂ h₂':[[2],[[4],[3,1],[2,2]],'row'],'s₁₁ s₁₁':[[1,1],[[2,2],[2,1,1],[1,1,1,1]],'column']};let k='h₃ h₂',i=0,out;const c=t.canvas(140);const go=()=>{const [a,S,w]=Q[k],g=c.clear();i%=S.length;S[i].forEach((n,r)=>{for(let j=0;j<n;j++)g.rect(74+j*32,8+r*32,30,30,j<(a[r]||0)?'teal':'gold','none',4)});out(k+' = '+S.map(z=>'s('+z.join(',')+')').join(' + ')+'. Shape '+(i+1)+' of '+S.length+'. Green is the first factor. The gold boxes come from the second, and no two of them share a '+(w==='row'?'column':'row')+'.')};
 t.pick('Product',Object.keys(Q),v=>{k=v;i=0;go()}).value=k;t.button('Next shape',()=>{i++;go()},t.row());out=t.say();go();
});
const colls=N=>{const M=[];for(let a=N;a>=1;a--){M.push([a]);for(let b=a;b>=1;b--)M.push([a,b])}const R=[],go=(i,l,A)=>{if(!l){R.push(A.slice());return}for(let j=i;j<M.length;j++){const s=sum(M[j]);if(s<=l){A.push(M[j]);go(j,l-s,A);A.pop()}}};go(0,N,[]);return R};
const clash=(p,q)=>{if(p.length===1&&q.length===1)return true;if(p.length===1)[p,q]=[q,p];if(q.length===1)return p[0]>p[1]&&q[0]>=p[1]&&q[0]<=p[0];const f=(u,v)=>u[0]>v[0]&&v[0]>=u[1]&&u[1]>v[1];return f(p,q)||f(q,p)},tidy=A=>A.every((p,i)=>A.slice(i+1).every(q=>!clash(p,q)));
widget('gallery','All tidy pictures of one size',t=>{
 const c=t.canvas(200);let N=5,pg=0,out;const go=()=>{const all=colls(N),T=all.filter(tidy),pp=9;pg=(pg+Math.ceil(T.length/pp))%Math.ceil(T.length/pp);const g=c.clear();T.slice(pg*pp,pg*pp+pp).forEach((A,i)=>{const ox=8+(i%3)*104,oy=6+Math.floor(i/3)*65,s=88/N;g.rect(ox-3,oy,98,60,'white','line',5);g.line(ox+2,oy+52,ox+2+88,oy+52,'line',1);for(let k=0;k<=N;k++)g.line(ox+2+k*s,oy+50,ox+2+k*s,oy+54,'line',1);A.forEach((p,j)=>{const y=oy+44-j*Math.min(9,38/A.length);if(p.length===1)g.circle(ox+2+p[0]*s,y,3.5,'purple');else{g.line(ox+2+p[1]*s,y,ox+2+p[0]*s,y,'teal',3);g.circle(ox+2+p[1]*s,y,3,p[0]===p[1]?'white':'teal','teal',1.5);if(p[0]!==p[1])g.circle(ox+2+p[0]*s,y,3,'teal')}})});out('Size '+N+': '+all.length+' collections, and '+T.length+' of them are tidy. Page '+(pg+1)+' of '+Math.ceil(T.length/pp)+'. Each tidy picture is one edge of the cone.')};
 t.slider('Size N',2,8,N,v=>{N=v;pg=0;go()});t.button('Next page',()=>{pg++;go()},t.row());out=t.say();go();
});
widget('certificate','Prove an inequality with five numbers',t=>{
 const V={'h₁⁴':[1,1,1,2,1],'h₂ h₁²':[1,1,1,1,0],'h₂²':[1,1,1,0,0],'h₃ h₁':[1,1,0,0,0],'s₂₁ h₁':[0,0,1,1,0],'s₁₁ h₁²':[0,0,0,1,1],'h₄':[1,0,0,0,0]},nm5=['h₄','s₃₁','s₂₂','h₂s₁₁','s₁₁²'];let p='h₁⁴',q='h₂ h₁²',m=1,out;const c=t.canvas(160);const go=()=>{const g=c.clear(),D=V[p].map((v,i)=>v-m*V[q][i]);g.line(14,84,306,84,'line',2);D.forEach((v,i)=>{const h=Math.min(64,Math.abs(v)*18),x=20+i*58;g.rect(x,v>=0?84-h:84,46,Math.max(h,1),v<0?'red':'teal','none',3);g.text(x+23,v>=0?76-h:96+h,mn(v),'ink',13);g.text(x+23,152,nm5[i],'muted',13)});const ok=D.every(v=>v>=0);out(p+' − '+(m===1?'':m+' · ')+q+' has the five numbers '+D.map(mn).join(', ')+'. '+(ok?'None is negative, so the expression is never negative on a log-concave list.':'One is negative, so it is not a mixture. This method proves nothing here.'))};
 t.pick('From',Object.keys(V),v=>{p=v;go()}).value=p;t.pick('Subtract',Object.keys(V),v=>{q=v;go()}).value=q;t.slider('times',1,3,m,v=>{m=v;go()});out=t.say();go();
});
}
lesson({scene:'match',frames:[0,1,2,4],title:'Join the ends without a clash',question:'Which top belongs to the largest bottom?',options:['The nearest top above it','The highest top','Any top'],correct:0,link:'Any other choice would make two bars interlace.',next:['bars','cone','flat']});
})();
