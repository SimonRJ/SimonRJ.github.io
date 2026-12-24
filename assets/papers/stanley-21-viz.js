// Pictures for the Stanley-21 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const br=(k,q)=>Math.abs(q-1)<1e-9?k:(q**k-1)/(q-1),fac=(k,q)=>{let t=1;for(let i=2;i<=k;i++)t*=br(i,q);return t},f2=x=>Math.abs(x-Math.round(x))<1e-9?''+Math.round(x):x.toFixed(2);
// red: the set of red columns. Returns the places where white starts with their probabilities.
const share=(red,m,q)=>{const d=i=>i<=0||red.has(i),Ws=[],R=[];for(let i=1;i<=m+1;i++){if(!d(i)&&d(i-1))Ws.push(i);if(d(i)&&!d(i-1))R.push(i)}
 return Ws.map(c=>[c,R.reduce((a,b)=>a*br(c-b,q),1)/Ws.reduce((a,b)=>b===c?a:a*br(c-b,q),1)])};
const redOf=(pile,r)=>new Set(pile.map((c,i)=>c.length&&c[c.length-1]>r?i+1:0).filter(Boolean));
const put=(pile,c,n)=>{const p=pile.map(x=>[...x]);while(p.length<c)p.push([]);p[c-1].push(n);return p};
const rows=p=>p[0].map((_,i)=>p.filter(c=>c.length>i).length);
const law=(e,q)=>{let D=[[[],1]];e.forEach((r,i)=>{D=D.flatMap(([p,w])=>share(redOf(p,r),p.length+1,q).map(([c,x])=>[put(p,c,i+1),w*x]))});const o={};D.forEach(([p,w])=>{const k=rows(p).join(',');o[k]=(o[k]||0)+w});return o};
const parts=(n,m=n)=>n?Array.from({length:Math.min(n,m)},(_,i)=>Math.min(n,m)-i).flatMap(k=>parts(n-k,k).map(r=>[k,...r])):[[]];
const graph=(g,e,x0,y0,w,hot={})=>{const n=e.length,X=i=>x0+(i-.5)*w/n;e.forEach((r,j)=>{for(let i=r+1;i<=j;i++){const a=X(i),b=X(j+1),h=8+(j+1-i)*9;g.path(`M${a} ${y0}Q${(a+b)/2} ${y0-h*1.7} ${b} ${y0}`,'purple',2)}});e.forEach((_,i)=>g.node(X(i+1),y0,i+1,hot[i+1]||'teal',11))};
widget('stairs','Talks, graph and list',t=>{
 const c=t.canvas(200),n=5;let e=[0,0,1,1,3],out,S=[];
 const place=()=>{for(const p of [.6,.4,.2,.1,.05,.02]){const s=[];let ok=true;e.forEach((r,j)=>{const lo=Math.max(j?s[j-1]+p*.5**j:0,r?s[r-1]+1:0);s.push(lo);if(r<j&&lo>=s[r]+1)ok=false});if(ok)return s}return[]};
 const go=()=>{const g=c.clear(),s=place(),T=s[n-1]+1,k=290/T,col=['mint','sand','lilac','sky','rose'];s.forEach((a,j)=>{g.rect(14+a*k,8+j*18,k-2,15,col[j],'line',3);g.text(14+a*k+k/2,16+j*18,'talk '+(j+1),'ink',11)});graph(g,e,20,176,280);
  out('List: '+e.join(', ')+'. '+(e.every(x=>!x)?'All talks overlap.':'For example talk 5 overlaps '+(e[4]===4?'no earlier talk.':'the earlier talk'+(e[4]<3?'s ':' ')+Array.from({length:4-e[4]},(_,i)=>i+1+e[4]).join(', ')+'.')))};
 for(let j=1;j<n;j++)S[j]=t.slider('Talks over when talk '+(j+1)+' starts',0,j,e[j],v=>{e[j]=v;for(let k=j+1;k<n;k++)if(e[k]<v){e[k]=v;S[k].set(v)}for(let k=j-1;k>0;k--)if(e[k]>v){e[k]=v;S[k].set(v)}go()});out=t.say();go();
});
const CO={'path with 3 points':[[1,2],[2,3],3,{'3':3,'2,1':1}],'path with 4 points':[[1,2],[2,3],[3,4],4,{'4':4,'3,1':2,'2,2':2}],'triangle with a tail':[[1,2],[1,3],[2,3],[3,4],4,{'4':8,'3,1':4}],'four points, one line missing':[[1,2],[1,3],[2,3],[2,4],[3,4],4,{'4':16,'3,1':2}],'claw':[[1,2],[1,3],[1,4],4,{'4':4,'3,1':5,'2,2':-2,'2,1,1':1}]};
widget('coef','The coefficients',t=>{
 const c=t.canvas(190);let k='claw',out;const POS={'claw':[[60,95],[20,40],[100,40],[60,150]],d:[[24,130],[60,60],[60,130],[100,95]]};
 const go=()=>{const g=c.clear(),r=CO[k],C=r[r.length-1],n=r[r.length-2],E=r.slice(0,-2),P=k==='claw'?POS.claw:k.startsWith('path')?Array.from({length:n},(_,i)=>[20+i*(90/(n-1)),i%2?70:120]):k==='triangle with a tail'?[[22,60],[22,130],[66,95],[112,95]]:[[62,40],[22,95],[102,95],[62,150]];E.forEach(([a,b])=>g.line(...P[a-1],...P[b-1],'purple',2.5));P.forEach((p,i)=>g.node(p[0],p[1],i+1,'teal',12));
  const L=parts(n),w=170/L.length,m=Math.max(...Object.values(C)),y=116;g.line(140,y,316,y,'line',1.5);L.forEach((l,i)=>{const v=C[l]||0,h=Math.abs(v)/m*92;g.rect(144+i*w+3,v<0?y:y-h,w-6,Math.max(h,.6),v<0?'red':'teal','none',2);g.text(144+i*w+w/2,v<0?y+h+9:y-h-9,v,v<0?'red':'ink',13);g.text(144+i*w+w/2,182,l.join('+'),'muted',n>3?9.5:12)});
  out('X = '+L.filter(l=>C[l]).map((l,i)=>{const v=C[l];return(v<0?'− ':i?'+ ':'')+(Math.abs(v)===1?'':Math.abs(v)+' ')+l.map(x=>'e'+'₀₁₂₃₄'[x]).join('')}).join(' ')+(k==='claw'?'. One coefficient is negative.':'. No coefficient is negative.'))};
 const s=t.pick('Graph',Object.keys(CO),v=>{k=v;go()});s.value=k;out=t.say();go();
});
const TT={'0,0,1':[0,0,1],'0,0,1,2':[0,0,1,2],'0,0,1,1':[0,0,1,1],'0,0,1,2,3':[0,0,1,2,3],'0,0,1,1,2':[0,0,1,1,2],'0,0,0,1,2,4':[0,0,0,1,2,4]};
widget('drop','The falling boxes',t=>{
 const c=t.canvas(214);let e=TT['0,0,1,2,3'],q=1,pile=[[1],[2]],n=2,out,last='';
 const go=()=>{const g=c.clear(),u=38,x=i=>30+(i-1)*u,y0=170,m=Math.max(pile.length+1,e.length);pile.forEach((col,i)=>col.forEach((v,h)=>{const top=h===col.length-1,red=n<e.length&&v>e[n];g.cell(x(i+1),y0-(h+1)*26,u-2,24,v,top&&n<e.length?(red?'rose':'white'):'mist','ink',15,top&&n<e.length?(red?'red':'teal'):'line')}));g.line(24,y0,312,y0,'ink',2);
  if(n<e.length){const P=share(redOf(pile,e[n]),pile.length+1,q);g.cell(272,8,36,24,n+1,'gold','white',15);g.text(262,20,'next','muted',12,'end');P.forEach(([k,p])=>{const h=(pile[k-1]||[]).length;g.arrow(x(k)+18,y0-h*26-44>30?y0-h*26-40:32,x(k)+18,y0-h*26-6,'gold',2);g.text(x(k)+18,y0+14,f2(p),'gold',14,'middle',700)});for(let i=1;i<=m;i++)g.text(x(i)+18,y0+32,i,'muted',11);
   out((n===2?'Boxes 1 and 2 always start like this. ':last)+'Next is box '+(n+1)+' with level r = '+e[n]+'. Top boxes with a number above '+e[n]+' are red. The probabilities are in gold.')}
  else{g.text(272,20,'shape '+rows(pile).join('+'),'teal',14,'end',700);out(last+'All boxes have fallen. The rows have the lengths '+rows(pile).join(', ')+'.')}};
 const reset=()=>{pile=[[1],[2]];n=2;last='';go()};
 const s=t.pick('Timetable e',Object.keys(TT),v=>{e=TT[v];reset()});s.value='0,0,1,2,3';t.slider('Dial q',.25,3,q,v=>{q=v;go()},.25);const r=t.row();
 t.button('Drop the next box',()=>{if(n>=e.length)return reset();const P=share(redOf(pile,e[n]),pile.length+1,q);let z=Math.random(),k=P[P.length-1][0];for(const [a,p] of P){if(z<p){k=a;break}z-=p}n++;pile=put(pile,k,n);last='Box '+n+' fell on column '+k+'. ';go()},r);t.button('Start again',reset,r);out=t.say();go();
});
const cols=(g,red,m,y,x0=14,u=42)=>{for(let i=1;i<=m;i++)g.cell(x0+(i-1)*u,y,u-3,22,i,red.has(i)?'red':'white',red.has(i)?'white':'ink',13,red.has(i)?'none':'line')};
widget('share','Red and white columns',t=>{
 const c=t.canvas(170);let red=new Set([2,4]),q=1,out;const go=()=>{const g=c.clear(),P=share(red,7,q);cols(g,red,7,136);g.line(10,130,310,130,'line',1.5);P.forEach(([k,p])=>{const x=14+(k-1)*42;g.rect(x+6,130-p*104,27,p*104,'teal','none',2);g.text(x+19,121-p*104,f2(p),'ink',13)});
  out('White starts at '+P.map(p=>p[0]).join(', ')+'. The bars add up to '+f2(P.reduce((a,p)=>a+p[1],0))+'. Column 7 and all columns to its right stay white.')};
 const r=t.row();for(let i=1;i<=6;i++)t.button('Column '+i,()=>{red.has(i)?red.delete(i):red.add(i);go()},r);t.slider('Dial q',.25,3,q,v=>{q=v;go()},.25);out=t.say();go();
});
widget('shapes','Final shapes and colour counts',t=>{
 const c=t.canvas(176);let e=TT['0,0,1,2'],q=1,out;const go=()=>{const g=c.clear(),L=law(e,q),K=Object.keys(L).sort((a,b)=>b.localeCompare(a)),w=300/K.length;g.line(8,132,312,132,'line',1.5);K.forEach((k,i)=>{const p=L[k],x=10+i*w,r=k.split(',').map(Number),v=r.reduce((a,b)=>a*fac(b,q),p),bw=Math.min(w-10,60),cx=x+w/2;g.rect(cx-bw/2,132-p*104,bw,p*104,'teal','none',2);g.text(cx,122-p*104,f2(p),'teal',13);g.text(cx,144,r.join('+'),'ink',12);g.text(cx,163,'c = '+f2(v),'purple',K.length>4?11:13)});
  out('Green: the probability of each shape. Purple: this probability times the factorials of the rows. That is the colour count. The probabilities add up to '+f2(Object.values(L).reduce((a,b)=>a+b,0))+'.')};
 const s=t.pick('Timetable e',Object.keys(TT),v=>{e=TT[v];go()});s.value='0,0,1,2';t.slider('Dial q',.25,3,q,v=>{q=v;go()},.25);out=t.say();go();
});
steps('twins','A third talk and two twins',['The two green talks are twins: every other talk treats them alike. Only the gold talk may tell them apart.','In the middle timetable e the gold talk overlaps one of the twins.','In e′ it overlaps both twins, in e″ neither of them. So we go one step to each side.','The balance law: (1 + q) times the middle equals once e′ plus q times e″.'],(i,g)=>{
 const D=(x,k,s)=>{const A=[x,120],B=[x+44,120],V=[x+22,58];g.line(...A,...B,'teal',3);if(k>0)g.line(...V,...A,'gold',3);if(k>1)g.line(...V,...B,'gold',3);g.node(...A,'','teal',12);g.node(...B,'','teal',12);g.node(...V,'','gold',12);if(s)g.text(x+22,150,s,'ink',16,'middle',700)};
 if(i===0)D(138,0,'');else if(i<3){D(138,1,'e');if(i>1){D(26,2,'e′');D(250,0,'e″')}}else{D(26,1,'e');D(138,2,'e′');D(250,0,'e″');g.text(48,24,'(1 + q) ×','purple',16,'middle',700);g.text(160,24,'1 ×','purple',16,'middle',700);g.text(272,24,'q ×','purple',16,'middle',700);g.text(104,90,'=','ink',24);g.text(216,90,'+','ink',24)}
},186);
widget('flip','Before and after',t=>{
 const c=t.canvas(188),base=new Set([2,3,5]);let d=3,q=1,out;const go=()=>{const g=c.clear(),nw=new Set(base);nw.delete(d);const A=new Map(share(base,7,q)),B=new Map(share(nw,7,q));g.line(10,118,310,118,'line',1.5);for(let k=1;k<=7;k++){const x=14+(k-1)*42,a=A.get(k)||0,b=B.get(k)||0;if(a)g.rect(x+3,118-a*90,15,a*90,'lilac','purple',2);if(b)g.rect(x+21,118-b*90,15,b*90,'teal','none',2);if(k!==d&&a){const h=br(k-d-1,q)/br(k-d,q);g.text(x+19,176,'× '+f2(h),'gold',12,'middle',700)}}cols(g,base,7,124);g.rect(14+(d-1)*42,149,39,14,'white','teal',3);g.text(14+(d-1)*42+19.5,156,'white','teal',10);
  out('Purple: old bars. Green: new bars after column '+d+' turned white. In gold: the factor h(c, '+d+'). Sum of the new bars: '+f2([...B.values()].reduce((a,b)=>a+b,0))+'.')};
 const s=t.pick('Turn white: column',['2','3','5'],v=>{d=+v;go()});s.value='3';t.slider('Dial q',.25,3,q,v=>{q=v;go()},.25);out=t.say();go();
});
steps('two','Two boxes at one level',['Look from above. The columns c = 2 and d = 5 are white starts here. Two boxes are waiting.','First way: box n falls on c, then box n + 1 falls on d.','Second way: box n falls on d, then box n + 1 falls on c. Only the two numbers are exchanged.','The two ways have the ratio h(c, d) : h(d, c). For q = 1 and distance 3 this is 4/3 : 2/3, so 2 : 1.'],(i,g)=>{
 const H=[3,1,1,1,0],P=(x,k)=>{const u=26;H.forEach((h,j)=>{for(let a=0;a<h;a++)g.rect(x+j*u,140-(a+1)*22,u-2,20,'mist','line',2)});g.line(x-3,141,x+5*u,141,'ink',2);if(k){[[1,k===1?'n':'n+1'],[4,k===1?'n+1':'n']].forEach(([j,s])=>g.cell(x+j*u,140-(H[j]+1)*22,u-2,20,s,s==='n'?'gold':'purple','white',11))}g.text(x+1.5*u,154,'c','ink',14);g.text(x+4.5*u,154,'d','ink',14)};
 if(i===0){P(95,0);g.cell(128,22,30,22,'n','gold','white',13);g.cell(168,22,36,22,'n+1','purple','white',12)}else{P(14,1);if(i>1)P(172,2);if(i===3){g.text(80,24,'2/3','teal',20,'middle',700);g.text(238,24,'1/3','teal',20,'middle',700);g.text(160,176,'of the cases with these two columns','muted',12)}}
},186);
const TR=[['n = 3: 001',[0,0,1],[0,0,0],[0,0,2]],['n = 4: 0012 (type I)',[0,0,1,2],[0,0,1,1],[0,0,2,2]],['n = 4: 0012 (type II)',[0,0,1,2],[0,0,0,2],[0,0,2,2]],['n = 4: 0002',[0,0,0,2],[0,0,0,1],[0,0,0,3]],['n = 5: 00112',[0,0,1,1,2],[0,0,1,1,1],[0,0,1,2,2]]];
widget('triple','Two sides and the middle',t=>{
 const c=t.canvas(196);let k=0,q=1,out;const col=['teal','purple','gold','blue','red','muted','ink'];const go=()=>{const g=c.clear(),[,e,a,b]=TR[k],n=e.length,P=parts(n).map(r=>r.join(',')),A=law(a,q),E=law(e,q),B=law(b,q),used=P.filter(p=>A[p]>1e-12||E[p]>1e-12||B[p]>1e-12);
  [[A,'e′ = '+a.join(''),20],[E,'e = '+e.join(''),130],[B,'e″ = '+b.join(''),240]].forEach(([L,s,x])=>{let y=164;used.forEach((p,i)=>{const h=(L[p]||0)*136;if(h>.4){g.rect(x,y-h,60,h,col[i],'white',0);if(h>13)g.text(x+30,y-h/2,p.replace(/,/g,'+'),'white',12);y-=h}});g.text(x+30,178,s,'ink',12)});g.text(50,14,'weight 1','muted',12);g.text(160,14,'average','muted',12);g.text(270,14,'weight q','muted',12);
  const p=used[0];out('Example: shape '+p.replace(/,/g,'+')+'. Middle: '+f2(E[p]||0)+'. Average of the sides: ('+f2(A[p]||0)+' + q · '+f2(B[p]||0)+') / (1 + q) = '+f2(((A[p]||0)+q*(B[p]||0))/(1+q))+'.')};
 t.pick('Triple',TR.map(x=>x[0]),v=>{k=TR.findIndex(x=>x[0]===v);go()});t.slider('Dial q',.25,3,q,v=>{q=v;go()},.25);out=t.say();go();
});
// ---- second pass: one picture for each step of the proof ----
const cu=(c,q)=>q**-c,ff=x=>Math.abs(x-Math.round(x))<1e-9?''+Math.round(x):x.toFixed(3),H2=(c,d,q)=>br(c-d-1,q)/br(c-d,q);
widget('dial','A number with a dial',t=>{
 const c=t.canvas(170);let k=+(t.arg||3),q=1,out;
 const go=()=>{const g=c.clear(),n=Math.abs(k),pw=k>0?Array.from({length:n},(_,i)=>i):Array.from({length:n},(_,i)=>-i-1),tot=pw.reduce((a,p)=>a+q**p,0),u=280/Math.max(tot,1);let x=20;
  pw.forEach((p,i)=>{const w=q**p*u;g.rect(x,56,w-2,44,k>0?['teal','purple','gold','blue','red'][i%5]:'rose',k>0?'none':'red',3);if(w>22)g.text(x+w/2,78,p===0?'1':p===1?'q':'q'+String(p).replace(/[-\d]/g,d=>d==='-'?'⁻':'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]),k>0?'white':'red',14);x+=w});
  g.text(20,30,'['+(k<0?'−'+n:k)+']  =  '+(k>0?'':'−(')+pw.map(p=>f2(q**p)).join(' + ')+(k>0?'':')')+'  =  '+f2(br(k,q)).replace('-','−'),'ink',13,'start',600);g.line(20,112,300,112,'line',1.5);g.text(20,132,'At q = 1 every piece has length 1, so the total is '+(k<0?'−'+n:k)+'.','muted',12,'start');
  out('['+(k<0?'−'+n:k)+'] is '+f2(br(k,q)).replace('-','−')+'. '+(k<0?'A negative number stays negative at every setting of the dial.':'A positive number stays positive at every setting of the dial.'))};
 const s=t.pick('Number k',[['-3','−3'],['-2','−2'],['-1','−1'],'1','2','3','4','5'],v=>{k=+v;go()});s.value=''+k;t.slider('Dial q',.25,3,q,v=>{q=v;go()},.25);out=t.say();go();
});
widget('allshares','The shares fill the bar exactly',t=>{
 const c=t.canvas(150);let k=t.arg||'path with 3 points',out;const fa=n=>n<2?1:n*fa(n-1);
 const go=()=>{const g=c.clear(),r=CO[k],C=r[r.length-1],K=Object.keys(C),sh=K.map(l=>C[l]/l.split(',').map(Number).reduce((a,b)=>a*fa(b),1)),col=['teal','purple','gold','blue'];let x=30;const u=190;g.line(30,24,30,96,'line',1.5);g.line(30+u,24,30+u,120,'ink',2);g.text(30+u,132,'1','ink',13);g.text(30,132,'0','ink',13);
  K.forEach((l,i)=>{const w=sh[i]*u;if(w>0){g.rect(x,30,w-1.5,34,col[i],'none',2);if(w>26)g.text(x+w/2,47,l.replace(/,/g,'+'),'white',12);x+=w}else{g.rect(x+w,74,-w-1.5,22,'rose','red',2);g.text(x+w/2,85,l.replace(/,/g,'+'),'red',11);x+=w;g.line(x,24,x,110,'red',1.5,1)}});
  out(K.map((l,i)=>l.replace(/,/g,'+')+': '+C[l]+' ÷ '+l.split(',').map(z=>z+'!').join('')+' = '+f2(sh[i])).join('; ')+'. Together exactly 1.'+(k==='claw'?' For the claw one share is negative, so it cannot be a probability.':''))};
 const s=t.pick('Graph',Object.keys(CO),v=>{k=v;go()});s.value=k;out=t.say();go();
});
steps('insert','Insert the colours from small to large',['A group of 3 talks that all overlap. Nobody has a colour yet. The factor so far is 1.','Colour 1 may go to any talk. By itself it makes no rise. Factor [1] = 1.','Colour 2 has two places. Left of colour 1 it makes no rise, right of it one rise. Factor 1 + q = [2].','Colour 3 has three places: 0, 1 or 2 smaller colours stand before it. Factor 1 + q + q² = [3].','All six orders together: [1]·[2]·[3] = [3]! = 1 + 2q + 2q² + q³. At q = 1 this is 6.'],(i,g)=>{
 const row=(y,a,s,col)=>{a.forEach((v,j)=>{g.cell(74+j*42,y,36,30,v,v==='·'?'mist':v===i&&i<4?'gold':'teal',v==='·'?'muted':'white',16)});if(s)g.text(214,y+15,s,col||'purple',15,'start',700)};
 if(i===0)row(70,['·','·','·']);if(i===1)row(70,['·',1,'·'],'0 rises: 1');if(i===2){row(40,[2,1],'0 rises: 1');row(100,[1,2],'1 rise: q')}if(i===3){row(24,[3,1,2],'0 new: 1');row(72,[1,3,2],'1 new: q');row(120,[1,2,3],'2 new: q²')}
 if(i===4)g.bars([1,2,2,1],{x:60,y:140,w:200,h:96,fill:(v,j)=>['teal','purple','gold','blue'][j],values:true,label:(v,j)=>['1','q','q²','q³'][j],size:14});
},172);
widget('pairs','Minus signs come in pairs',t=>{
 const c=t.canvas(168);let red=new Set([2,3,5]),pick=+(t.arg||0),q=1,out;const d=i=>i<=0||red.has(i);
 const go=()=>{const g=c.clear(),Ws=[],R=[];for(let i=1;i<=8;i++){if(!d(i)&&d(i-1))Ws.push(i);if(d(i)&&!d(i-1))R.push(i)}const p=Math.min(pick,Ws.length-1),k=Ws[p];cols(g,red,7,96,14,42);
  Ws.forEach((w,i)=>{if(w<8){g.text(14+(w-1)*42+19,128,'w'+'₁₂₃₄₅'[i],i===p?'gold':'teal',14,'middle',700)}});R.forEach((b,i)=>g.text(14+(b-1)*42+19,128,'b'+'₁₂₃₄₅'[i],'red',14,'middle',700));
  const up=R.map(b=>k-b),lo=Ws.filter(w=>w!==k).map(w=>k-w),S=a=>a.map(x=>'['+(x<0?'−'+-x:x)+']').join('')||'1';g.text(160,26,S(up),'red',19,'middle',700);g.line(90,40,230,40,'ink',2);g.text(160,56,S(lo),'teal',19,'middle',700);
  const m=up.filter(x=>x<0).length,n=lo.filter(x=>x<0).length,P=share(red,7,q).find(x=>x[0]===k)[1];g.text(160,152,m+' minus above, '+n+' minus below','purple',14,'middle',700);
  out('For c = w'+'₁₂₃₄₅'[p]+' = '+k+': the starts to its right give the minus signs. Above and below there are equally many, so the fraction is positive: '+f2(P)+'.')};
 const r=t.row();for(let i=1;i<=6;i++)t.button('Column '+i,()=>{red.has(i)?red.delete(i):red.add(i);go()},r);t.button('Next white start',()=>{const n=share(red,7,1).length;pick=(Math.min(pick,n-1)+1)%n;go()});out=t.say();go();
});
widget('psi','The function that hides the probabilities',t=>{
 const c=t.canvas(206);let red=new Set([2]),q=2,z=1.4,out;
 const go=()=>{const g=c.clear(),P=share(red,3,q),lo=0,hi=t.arg==='far'?12:1.6,X=v=>24+(v-lo)/(hi-lo)*280,Y=v=>96-v*9,psi=v=>P.reduce((a,[k,p])=>a+p/(v-cu(k,q)),0);g.line(24,96,304,96,'line',1.5);
  let D='',pen=false;for(let i=0;i<=560;i++){const v=lo+(hi-lo)*i/560,y=psi(v);if(Math.abs(y)>9){pen=false;continue}D+=(pen?'L':'M')+X(v).toFixed(1)+' '+Y(y).toFixed(1);pen=true}g.path(D,'purple',2.5);
  P.forEach(([k,p])=>{const x=X(cu(k,q));g.line(x,14,x,178,'teal',1.5,1);if(hi<5)g.text(x,190,'u'+'₀₁₂₃₄'[k],'teal',13,'middle',700)});red.forEach(b=>{const x=X(cu(b,q));g.circle(x,96,5,'red');if(hi<5)g.text(x,190,'u'+'₀₁₂₃₄'[b],'red',13,'middle',700)});
  const v=Math.min(z,hi),y=psi(v);if(Math.abs(y)<9)g.circle(X(v),Y(y),6,'gold');
  out('Column 2 is red, q = 2. At z = '+f2(v)+' the function is '+f2(y)+', and z times it is '+f2(v*y)+'. '+(hi>5?'Far to the right z·Ψ(z) comes close to 1. That is the sum of the probabilities.':'It is infinite at the white starts (green) and zero at the red start. The strength at each green line is the probability of that column: '+P.map(([k,p])=>f2(p)+' at column '+k).join(', ')+'.'))};
 t.slider('Place z',.05,t.arg==='far'?12:1.6,t.arg==='far'?8:z,v=>{z=v;go()},.05);if(t.arg==='far')z=8;out=t.say();go();
});
widget('twincol','The balance, colour by colour',t=>{
 const c=t.canvas(214);let pos=t.arg==='II'?3:0,type=t.arg==='II'?2:1,out;const V=[['c < a',0],['c = a',1],['a < c < b',2],['c = b',3],['c > b',4]],a=1,b=3;
 const poly=p=>{const k=Object.keys(p).filter(e=>p[e]).sort((x,y)=>x-y);return k.length?k.map(e=>(p[e]>1||e==='0'?p[e]:'')+(e==='0'?'':'q'+(e==='1'?'':'⁰¹²³⁴⁵'[e]))).join(' + '):'0'},mul=(p,m)=>{const o={};for(const e in p)for(const f in m)o[+e+ +f]=(o[+e+ +f]||0)+p[e]*m[f];return o},add=(p,m)=>{const o={...p};for(const e in m)o[e]=(o[e]||0)+m[e];return o};
 const val=J=>{const col=pos,o={};[[a,b],[b,a]].forEach(w=>{let r=w[1]>w[0]?1:0,ok=true;J.forEach(j=>{if(w[j]===col)ok=false;if(type===1?w[j]>col:col>w[j])r++});if(ok)o[r]=(o[r]||0)+1});return o};
 const go=()=>{const g=c.clear(),mid=val(type===1?[0]:[1]),e1=val([0,1]),e2=val([]);const draw=(x,J,s,p)=>{const A=[x,104],B=[x+46,104],Z=[x+23,48];g.line(...A,...B,'teal',3);if(J.includes(0))g.line(...Z,...A,'gold',3);if(J.includes(1))g.line(...Z,...B,'gold',3);g.node(...A,'','teal',12);g.node(...B,'','teal',12);g.node(...Z,'c','gold',12);g.text(x+23,20,s,'ink',15,'middle',700);g.text(x+23,134,poly(p),'purple',13)};
  draw(28,type===1?[0]:[1],'e',mid);draw(136,[0,1],'e′',e1);draw(244,[],'e″',e2);const L=mul(mid,{0:1,1:1}),Rr=add(e1,mul(e2,{1:1}));g.text(160,168,'(1 + q)·('+poly(mid)+')  =  '+poly(L),'ink',13);g.text(160,192,'('+poly(e1)+')  +  q·('+poly(e2)+')  =  '+poly(Rr),'ink',13);
  out(poly(L)===poly(Rr)?'Both lines agree: the balance holds for this colour of the third talk. The purple sums run over both ways to give a and b to the twins.':'The lines differ.')};
 const s=t.pick('Colour of the third talk',V.map(v=>[v[1],v[0]]),v=>{pos=+v;go()});s.value=''+pos;const s2=t.pick('Type',[['1','I: before the twins'],['2','II: after the twins']],v=>{type=+v;go()});s2.value=''+type;out=t.say();go();
});
steps('tele','Everything in the middle cancels',['Columns 2, 3 and 4 are red. Each of them brings one fraction.','The lower part of column 2 is the upper part of column 3. They cancel.','The lower part of column 3 cancels with the upper part of column 4.','Only the two ends are left: the red start 2 on top, the next white start 5 below. That is the old formula.'],(i,g)=>{
 cols(g,new Set([2,3,4]),6,124,34,42);[2,3,4].forEach((d,j)=>{const x=48+j*84,cut1=(j===1&&i>0)||(j===2&&i>1),cut2=(j===0&&i>0)||(j===1&&i>1);if(i<3||j===0)g.text(x+22,38,'z − u'+'₀₁₂₃₄₅'[d],cut1?'line':'red',15,'middle',700);if(i<3||j===2)g.text(x+22,76,'z − u'+'₀₁₂₃₄₅'[d+1],cut2?'line':'teal',15,'middle',700);if(i<3)g.line(x-6,57,x+50,57,'ink',2);if(cut1&&i<3)g.line(x-4,44,x+48,31,'muted',2);if(cut2&&i<3)g.line(x-4,82,x+48,69,'muted',2)});if(i===3)g.line(42,57,266,57,'ink',2);
},160);
widget('ident','Test the three identities',t=>{
 const c=t.canvas(166);let w=t.arg||'A',a=5,b=2,z=7,q=1,out;
 const go=()=>{const g=c.clear(),h=(x,y)=>H2(x,y,q),bad=a===b||w!=='A'&&(z===a||z===b);let L,Rr,ls,rs;const k=(1+q)/q;
  if(!bad){if(w==='A'){L=[h(a,b),h(b,a)];Rr=[k];ls='h(a,b) + h(b,a)';rs='(1+q)/q'}else if(w==='B'){L=[h(a,b)*h(z,a),h(b,a)*h(z,b)];Rr=[1/q,h(z,a)*h(z,b)];ls='h(a,b)h(z,a) + h(b,a)h(z,b)';rs='1/q + h(z,a)h(z,b)'}else{L=[h(a,b)*h(b,z),h(b,a)*h(a,z)];Rr=[1/q,h(a,z)*h(b,z)];ls='h(a,b)h(b,z) + h(b,a)h(a,z)';rs='1/q + h(a,z)h(b,z)'}
   const sL=L.reduce((x,y)=>x+y,0),sR=Rr.reduce((x,y)=>x+y,0),u=250/Math.max(...[L,Rr].map(r=>r.reduce((x,y)=>x+Math.abs(y),0)));[[L,34,ls,sL],[Rr,108,rs,sR]].forEach(([r,y,s,T],i)=>{g.text(20,y-14,s+' = '+f2(T),'ink',13,'start',600);let x=20;r.forEach((v,j)=>{const W=Math.abs(v)*u;g.rect(x,y,W-2,30,v<0?'rose':[['teal','purple'],['gold','blue']][i][j],v<0?'red':'none',3);if(W>30)g.text(x+W/2,y+15,f2(v),v<0?'red':'white',13);x+=W})})}
  out(bad?'The numbers must be different. Move a slider.':'Both sides are equal, whatever numbers you choose. Red pieces are subtracted.')};
 const s=t.pick('Identity',['A','B','C'],v=>{w=v;go()});s.value=w;t.slider('a',1,9,a,v=>{a=v;go()});t.slider('b',1,9,b,v=>{b=v;go()});t.slider('z',1,9,z,v=>{z=v;go()});t.slider('Dial q',.5,3,q,v=>{q=v;go()},.5);out=t.say();go();
});
steps('cancel','Partners with opposite weights',['Two piles that differ only by exchanging the numbers r and r + 1. One has the weight +w, the other −w.','A new box falls. Its level is not r, so both piles show the same colours. It takes the same share p in both.','The new weights are +p·w and −p·w. The two piles are still partners.','At the end we look only at the shape and forget the numbers. The two shapes are the same: +pw − pw = 0.'],(i,g)=>{
 const H=[2,1,1],draw=(x,s)=>{H.forEach((h,j)=>{for(let a=0;a<h;a++){const top=a===h-1,v=j===1?(s?'r':'r+1'):j===2?(s?'r+1':'r'):'';g.cell(x+j*32,128-(a+1)*26,30,24,i<3?v:'',j&&i<3?(v==='r'?'gold':'purple'):'mist',j?'white':'ink',11,'line')}});g.line(x-3,130,x+100,130,'ink',2);if(i>0)g.cell(x,128-3*26,30,24,i<3?'n':'','teal','white',12);g.text(x+48,154,(s?'+':'−')+(i>1?' p·w':' w'),s?'teal':'red',18,'middle',700)};draw(40,1);draw(190,0);if(i===3)g.text(160,28,'sum = 0','purple',18,'middle',700)
},176);
widget('groups','Each group fills one row',t=>{
 const c=t.canvas(188);let S=[2,4,1],n=+(t.arg||0),out;
 const go=()=>{const g=c.clear(),pile=[],col=['teal','purple','gold','blue'];let k=0,cur=-1;S.forEach((s,j)=>{for(let i=0;i<s&&k<n;i++){(pile[i]=pile[i]||[]).push([++k,j]);cur=j}});pile.forEach((p,i)=>p.forEach(([v,j],h)=>g.cell(60+i*42,146-(h+1)*32,39,29,v,col[j],'white',15)));g.line(54,148,300,148,'ink',2);const r=pile.length?pile[0].map((_,h)=>pile.filter(p=>p.length>h).length):[];S.forEach((s,j)=>{g.rect(60+j*74,160,12,12,col[j],'none',2);g.text(78+j*74,167,'size '+s,'ink',12,'start')});
  const tot=S.reduce((a,b)=>a+b,0);out(n===tot?'Finished. The rows have the lengths '+r.join(', ')+': the group sizes, the largest first. No step was left to chance.':n?'Box '+n+' has fallen. For the next box '+(S.slice(0,cur+1).reduce((a,b)=>a+b,0)===n?'a new group begins: all columns are white, so it must fall on column 1.':'the columns of its own group are red, so only the next column is possible.'):'Drop the boxes one by one.')};
 const tot=()=>S.reduce((a,b)=>a+b,0);t.pick('Group sizes',['2,4,1','1,2,4','3,3','4,1,1,1'].map(s=>[s,s.replace(/,/g,' + ')]),v=>{S=v.split(',').map(Number);n=0;go()});const r=t.row();t.button('Next box',()=>{n=n<tot()?n+1:0;go()},r);t.button('All boxes',()=>{n=tot();go()},r);out=t.say();go();
});
steps('tree','The path with four talks as a tree',['Boxes 1 and 2 have no choice: columns 1 and 2.','Box 3 has level 1. It falls on column 1 or on column 3, each with probability 1/2.','Left branch: box 4 has only one place, column 2. The rows are 2 and 2.','Right branch: box 4 falls on column 1 with probability 2/3, on column 4 with 1/3.','Multiply along the branches: 1/2, 1/3 and 1/6. They add up to 1.','Times the factorials of the rows: 1/2·4 = 2, 1/3·6 = 2, 1/6·24 = 4. So X = 2e₂₂ + 2e₃₁ + 4e₄.'],(i,g)=>{
 const P=(x,y,p)=>{const u=15,W=p.length*u;p.forEach((k,a)=>k.forEach((v,h)=>g.cell(x-W/2+a*u,y-(h+1)*u,u-1,u-1,v,v===4?'gold':v===3?'purple':'teal','white',10)));g.line(x-W/2-2,y+1,x+W/2+2,y+1,'ink',1.5)},A=(x,y,u,v,s)=>{g.arrow(x,y,u,v,'line',2);g.text((x+u)/2+(u<x?-14:16),(y+v)/2-2,s,'ink',12,'middle',700)};
 P(160,30,[[1],[2]]);if(i>0){A(148,36,92,62,'½');A(172,36,232,62,'½');P(80,96,[[1,3],[2]]);P(240,96,[[1],[2],[3]])}if(i>1){A(80,102,60,126,'1');P(56,164,[[1,3],[2,4]])}if(i>2){A(230,102,180,126,'⅔');A(250,102,276,126,'⅓');P(168,164,[[1,4],[2],[3]]);P(272,164,[[1],[2],[3],[4]])}if(i===4)[['1/2',56],['1/3',168],['1/6',272]].forEach(([s,x])=>g.text(x,182,s,'purple',16,'middle',700));if(i===5)[['2',56],['2',168],['4',272]].forEach(([s,x])=>g.text(x,182,'c = '+s,'red',15,'middle',700));
},196);
widget('sinks','Arrows on a path',t=>{
 const c=t.canvas(104);let A=[1,1,0],out;const go=()=>{const g=c.clear(),x=i=>44+i*78;A.forEach((r,i)=>{r?g.arrow(x(i)+17,50,x(i+1)-17,50,'purple',3):g.arrow(x(i+1)-17,50,x(i)+17,50,'purple',3)});let k=0;for(let i=0;i<4;i++){const s=(i===0||A[i-1])&&(i===3||!A[i]);if(s)k++;g.node(x(i),50,i+1,s?'red':'teal',15)}g.text(160,90,'red = sink: every arrow arrives','muted',12);
  const cnt=j=>[0,1,2,3,4,5,6,7].filter(m=>{const B=[m&1,m>>1&1,m>>2&1];let s=0;for(let i=0;i<4;i++)if((i===0||B[i-1])&&(i===3||!B[i]))s++;return s===j}).length;out('This picture has '+k+' sink'+(k===1?'':'s')+'. Of all 8 pictures '+cnt(1)+' have one sink and '+cnt(2)+' have two. The coefficients agree: 4 for one part, 2 + 2 for two parts.')};
 const r=t.row();[1,2,3].forEach(i=>t.button('Turn arrow '+i,()=>{A[i-1]=1-A[i-1];go()},r));out=t.say();go();
});
lesson({scene:'twins',frames:[0,1,2,3],title:'A balance for timetables',question:'Why does Hikita’s formula show that no coefficient is negative?',options:['Each coefficient is a probability times positive factorials','All colourings have the same weight','Each graph is a complete graph'],correct:0,link:'The boxes fall with positive probabilities. So the shares of the shapes cannot be negative.',next:['drop','shapes','triple']});
})();
