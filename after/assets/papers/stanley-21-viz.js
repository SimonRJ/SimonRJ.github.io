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
lesson({scene:'twins',frames:[0,1,2,3],title:'A balance for timetables',question:'Why does Hikita’s formula show that no coefficient is negative?',options:['Each coefficient is a probability times positive factorials','All colourings have the same weight','Each graph is a complete graph'],correct:0,link:'The boxes fall with positive probabilities. So the shares of the shapes cannot be negative.',next:['drop','shapes','triple']});
})();
