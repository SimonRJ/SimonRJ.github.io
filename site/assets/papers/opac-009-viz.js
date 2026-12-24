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
lesson({scene:'match',frames:[0,1,2,4],title:'Join the ends without a clash',question:'Which top belongs to the largest bottom?',options:['The nearest top above it','The highest top','Any top'],correct:0,link:'Any other choice would make two bars interlace.',next:['bars','cone','flat']});
})();
