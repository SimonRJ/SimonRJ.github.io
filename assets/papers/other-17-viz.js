// Pictures and activities beside the published Other-17 paper. All are additions by this library.
(()=>{
'use strict';
const raise=n=>String(n).replace(/\d/g,d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
const {scene,steps,widget,lesson}=W;
const TAU=2*Math.PI;
widget('ring','Record circles',t=>{
 const c=t.canvas(300),Z={'5 people':[5,[1],'three friends','three strangers'],'8 people':[8,[1,4],'three friends','four strangers'],'17 people':[17,[1,2,4,8],'four friends','four strangers'],'41 people':[41,[2,3,4,6,7,9,10,11,15,16],'five friends','five strangers']};let k='17 people',d=0,out;
 const go=()=>{const g=c.clear(),[n,S,a,b]=Z[k],P=i=>[160+136*Math.sin(i*TAU/n),150-136*Math.cos(i*TAU/n)],D=d?[S[(d-1)%S.length]]:S;D.forEach((s,j)=>{for(let i=0;i<n;i++){if(2*s===n&&i>=s)continue;const [x,y]=P(i),[u,v]=P((i+s)%n);g.line(x,y,u,v,['teal','purple','gold','blue','red'][S.indexOf(s)%5],n>20&&!d?.7:1.8)}});for(let i=0;i<n;i++){const [x,y]=P(i);g.circle(x,y,n>20?4:7,'ink')}out('Friends have distance '+(S.length>1?S.slice(0,-1).join(', ')+' or '+S[S.length-1]:S[0])+'. No '+a+' and no '+b+'.'+(d?' You see only distance '+D[0]+'.':''))};
 t.pick('Circle',Object.keys(Z),v=>{k=v;d=0;go()}).value=k;const r=t.row();t.button('One distance',()=>{d=d%Z[k][1].length+1;go()},r);t.button('All distances',()=>{d=0;go()},r);out=t.say();go();
});
widget('window','How many friends are allowed?',t=>{
 const c=t.canvas(120);let n=46,out;const go=()=>{const g=c.clear(),X=v=>14+v*8.6;for(let v=0;v<34;v++){const lo=v>=n-25,hi=v<=24;g.rect(X(v),44,7.4,34,lo&&hi?'teal':'mist',undefined,1)}g.line(X(25)-.6,30,X(25)-.6,92,'red',2);g.text(X(25)-2,22,'at most 24','red',12);g.line(X(n-25)-.6,30,X(n-25)-.6,92,'purple',2);g.text(X(n-25),106,'at least '+(n-25),'purple',12);const L=[];for(let v=n-25;v<=24;v++)L.push(v);out(L.length?(L.length===1?'Everyone has exactly 24 friends.':'Everyone has '+L[0]+' to 24 friends: '+L.length+' values.'):'No number is allowed. A group of '+n+' without five friends and five strangers cannot exist.')};
 t.slider('People',36,52,46,v=>{n=v;go()});out=t.say();go();
});
steps('triples','Four kinds of groups of three',['No friendship. Nobody counts this group.','One friendship. The third person counts it: two friends among my strangers. This group is in T₁.','Two friendships. The person in the middle has two friends who do not know each other. This group is in T₂.','Three friendships. Each of the three counts it: two friends among my friends. This group is in T₃.'],(i,g)=>{
 const P=[[160,32],[90,150],[230,150]],E=[[],[[1,2]],[[0,1],[0,2]],[[0,1],[0,2],[1,2]]][i];[[0,1],[0,2],[1,2]].forEach(([a,b])=>{const on=E.some(e=>e[0]===a&&e[1]===b);g.line(...P[a],...P[b],on?'teal':'line',on?6:2,on?undefined:'5 5')});
 const see=[[],[0],[0],[0,1,2]][i];P.forEach((p,j)=>g.node(p[0],p[1],see.includes(j)?'!':'',see.includes(j)?(i===2?'purple':'gold'):'mist',16,'white'));
},186);
const NN=[1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24],CC=[1,2,4,10,28,114,627,5588,81321,1915582,67445833,3215449959,184701427544,1.113e13,5.96e14,2.32e16,5.176e17,4.98e18,1.47e19,8.57e18,5.6e17,1.8e15,9e10,352366];
widget('census','The mountain of graphs',t=>{
 const c=t.canvas(210);let n=22,out;const SP={21:31,22:31109,23:340699,24:4428},f=v=>v<1e10?v.toLocaleString('en'):'about '+(v/10**Math.floor(Math.log10(v))).toFixed(1)+' · 10'+raise(Math.floor(Math.log10(v)));
 const go=()=>{const g=c.clear(),X=k=>22+(k-1)*12.2,H=v=>Math.max(2,Math.log10(v)*8.6);NN.forEach((k,i)=>{g.rect(X(k),180-H(CC[i]),10,H(CC[i]),k===n?'purple':'mint','teal',1);if(SP[k])g.rect(X(k)+2,180-H(SP[k]),6,H(SP[k]),'gold',undefined,1);if(k%4===0||k===1)g.text(X(k)+5,196,k,'ink',11)});g.line(18,180,316,180,'ink',1.2);out(n+' people: '+f(CC[n-1])+' graph'+(n===1?'':'s')+'.'+(SP[n]?' Special ones (gold): '+SP[n].toLocaleString('en')+'.':'')+' The heights show the number of digits.')};
 t.slider('People',1,24,22,v=>{n=v;go()});out=t.say();go();
});
widget('excess','What does one person add?',t=>{
 const c=t.canvas(150);const R={24:[116,132,77,107,24],23:[101,122,88,114,0],22:[88,114,101,122,-22],21:[77,107,116,132,-42]};let d=23,a=118,b=112,out,sa,sb;
 const go=()=>{const g=c.clear(),[a0,a1,b0,b1,k]=R[d],m=45-d,tot=m*(m-1)/2,M=tot-b,v=M-a+k,LA={24:126,23:118,22:112,21:106},sp=a>LA[d],ms=b>LA[m];
  g.text(8,18,'links among the '+d+' friends','ink',12,'start');g.rect(8,26,a*1.0,20,sp?'gold':'teal',undefined,3);g.text(14+a,36,a+(sp?'  special':''),'ink',12,'start');
  g.text(8,66,'links among the '+m+' strangers','ink',12,'start');g.rect(8,74,M,20,ms?'gold':'purple',undefined,3);g.text(14+M,84,M+(ms?'  mirror':''),'ink',12,'start');
  g.text(8,124,'contribution','ink',13,'start');g.node(120,124,v,v>0?'teal':'red',16);
  out(M+' − '+a+(k?(k>0?' + ':' − ')+Math.abs(k):'')+' = '+v+'. '+(v>0?(sp||ms?'Still positive.':'An ordinary person always adds at least 1.'):'This person helps to pay the bill.'))};
 const set=()=>{a=Math.min(R[d][1],Math.max(R[d][0],a));b=Math.min(R[d][3],Math.max(R[d][2],b));go()};
 t.pick('Friends',['24','23','22','21'],v=>{d=+v;a={24:126,23:118,22:112,21:106}[d];b={24:106,23:112,22:118,21:126}[d];sa.set(a);sb.set(b);set()}).value='23';
 sa=t.slider('Links among friends',77,132,118,v=>{a=v;set()});sb=t.slider('Friendships missing among strangers',77,132,112,v=>{b=v;set()});out=t.say();go();
});
steps('glue','Gluing two circles',['a and b are special friends. Nothing else is drawn yet.','All friends of b: they are a, the common friends K, and A. All links inside this circle are known.','All friends of a: they are b, K and B. The two circles overlap in K.','Unknown: links from A to B, and links to the extra people L₁. The program tries to fill them in.'],(i,g)=>{
 const el=(x,y,rx,ry,s,f,c)=>{g.path('M'+(x-rx)+' '+y+' A'+rx+' '+ry+' 0 1 1 '+(x+rx)+' '+y+' A'+rx+' '+ry+' 0 1 1 '+(x-rx)+' '+y,c,2.4,f);g.text(x,y,s,'ink',16)};
 if(i>=1)g.path('M22 112 Q20 40 100 26 Q206 14 214 92 Q216 150 120 152 Q26 156 22 112','teal',2,'none','6 4');
 if(i>=2)g.path('M298 112 Q300 40 220 26 Q114 14 106 92 Q104 150 200 152 Q294 156 298 112','purple',2,'none','6 4');
 if(i===3){g.path('M78 118 Q160 176 242 118','red',5,'none','8 6');g.path('M62 132 Q70 190 128 196','red',4,'none','8 6');g.path('M258 132 Q250 190 192 196','red',4,'none','8 6');g.line(160,118,160,178,'red',4,'8 6');el(160,196,32,17,'L₁','sand','gold')}
 if(i>=1){el(62,112,26,20,'A','mint','teal');el(160,96,28,20,'K','lilac','purple')}
 if(i>=2)el(258,112,26,20,'B','sky','blue');
 g.line(128,46,192,46,'gold',5);g.node(120,46,'a','gold',14);g.node(200,46,'b','gold',14);
},222);
const T={count:"874",edges:[[0,1],[0,2],[0,3],[0,4],[0,9],[0,10],[0,11],[0,12],[1,2],[1,3],[1,4],[1,5],[1,6],[1,7],[1,8],[2,7],[2,8],[2,10],[2,11],[3,5],[3,8],[3,11],[3,12],[4,6],[4,9],[4,12],[5,7],[6,8],[9,10],[9,11],[10,12]],good:[29596,25564,22175,16156,27356,19123,31637,30492,61212,49755,24247,28403]};
widget('toy','A gluing test in small',t=>{
 const c=t.canvas(250),n=13;let m=0,out;const base=T.edges,good=T.good;let hit=null;
 const adj=()=>{const M=[...Array(n)].map(()=>Array(n).fill(0));base.forEach(([a,b])=>M[a][b]=M[b][a]=1);for(let i=0;i<4;i++)for(let j=0;j<4;j++)if(m>>(4*i+j)&1)M[5+i][9+j]=M[9+j][5+i]=1;return M};
 const find=M=>{for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)for(let x=b+1;x<n;x++)for(let y=x+1;y<n;y++){const s=M[a][b]+M[a][x]+M[a][y]+M[b][x]+M[b][y]+M[x][y];if(s===6||s===0)return [[a,b,x,y],s]}return null};
 const P=[[125,24],[195,24],[122,78],[160,92],[198,78],...[0,1,2,3].map(i=>[34+i*22,120+i*32]),...[0,1,2,3].map(i=>[286-i*22,120+i*32])],nm=['a','b','K','K','K','A','A','A','A','B','B','B','B'];
 const go=()=>{const g=c.clear(),M=adj();hit=find(M);for(let a=0;a<n;a++)for(let b=a+1;b<n;b++)if(M[a][b])g.line(...P[a],...P[b],a>=5&&a<9&&b>=9?'gold':'line',a>=5&&a<9&&b>=9?2.4:1.3);if(hit){const h=hit[0];for(let i=0;i<4;i++)for(let j=i+1;j<4;j++)g.line(...P[h[i]],...P[h[j]],'red',2.6,hit[1]?undefined:'3 5')}P.forEach((p,i)=>g.node(p[0],p[1],nm[i],hit&&hit[0].includes(i)?'red':i<2?'gold':i<5?'purple':i<9?'teal':'blue',11));const k=[...m.toString(2)].filter(x=>x==='1').length;out(k+' of 16 links filled in. '+(hit?(hit[1]?'Four friends found (red).':'Four strangers found (red, dotted).'):'No four friends and no four strangers. This filling survives!'))};
 const r=t.row();t.button('Random filling',()=>{m=Math.floor(Math.random()*65536);go()},r);t.button('A filling that works',()=>{m=good[Math.floor(Math.random()*good.length)];go()},r);
 const q=t.row();t.button('Repair one link',()=>{const h=hit;if(!h)return go();const E=[];h[0].forEach(a=>h[0].forEach(b=>{if(a>=5&&a<9&&b>=9)E.push(4*(a-5)+b-9)}));if(E.length)m^=1<<E[Math.floor(Math.random()*E.length)];go()},q);t.button('Clear',()=>{m=0;go()},q);out=t.say();go();t.say()('For these two circles '+T.count+' of 65,536 fillings survive.');
});
steps('cases','Too many friendships or strangers for the space',['Four people of class 2, fifteen of class 3. Needed: 44. Room: 42.','Three people of class 2, seventeen of class 3. Needed: 39. Room: 38.','Two people of class 2. Four mutual friends need 63 friends outside. Room: 62.','One person of class 2. Lemma 5.1 gives 8 friends. Allowed: 7.','No one of class 2. Four mutual friends need 60 friends outside. Room: 58.'],(i,g)=>{
 const [a,b]=[[44,42],[39,38],[63,62],[8,7],[60,58]][i],s=i===3?24:3.6;g.text(20,30,'needed','ink',13,'start');g.rect(20,40,a*s,34,'gold',undefined,4);g.text(20+a*s/2,57,a,'ink',15);g.text(20,104,'room','ink',13,'start');g.rect(20,114,b*s,34,'teal',undefined,4);g.text(20+b*s/2,131,b,'white',15);g.line(20+b*s,34,20+b*s,156,'red',2,'5 4');g.text(20+b*s,170,'too much','red',12);
},182);
steps('funnel','Fewer and fewer cases',['About 12 million ways to put two circles together.','Simple steps settle more than half. 5.6 million go to the logic solver.','15,248 cases have a filling with the first extra people.','With one more person only 17 cases are left.','With one more person again: none.'],(i,g)=>{
 const V=[12e6,5.6e6,15248,17,0],S=['12 million','5.6 million','15,248','17','0'];V.forEach((v,j)=>{if(j>i)return;const w=v?Math.log10(v)*36+8:4,y=16+j*38;g.rect(160-w/2,y,w,28,j===i?(v?'purple':'red'):'mint',j===i?undefined:'teal',6);g.text(160,y+(v?14:14),S[j],j===i&&w>50?'white':'ink',14)});
},212);
widget('balance','Can the exceptional vertices pay?',t=>{
 const c=t.canvas(150);let a=23,b=23,m=2,n=2,out;const go=()=>{const g=c.clear(),P=a<23?0:a===23&&m===2?13:a-21,Q=b<23?0:b===23&&n===2?13:b-21,x=Math.max(P-n,0),y=Math.max(Q-m,0),need=46+x+y,have=a+b,s=280/75,ok=have>=need;
  g.text(20,20,'available: α + β = '+have,'ink',13,'start');g.rect(20,30,a*s,26,'teal','none',3);g.rect(20+a*s,30,b*s,26,'purple','none',3);
  g.text(20,82,'needed: '+need,'ink',13,'start');g.rect(20,92,46*s,26,'mist','line',3);if(x)g.rect(20+46*s,92,x*s,26,'gold','none',3);if(y)g.rect(20+(46+x)*s,92,y*s,26,'red','none',3);g.line(20+46*s,24,20+46*s,126,'ink',1.2,true);g.text(20+46*s,138,'46','muted',12);
  out('From 23 on, the second claim applies: at least '+P+' exceptional vertices have degree 21, and at least '+Q+' in the dual sense. So α + β must be at least 46 + '+x+' + '+y+' = '+need+'. '+(ok?'This inequality alone gives no contradiction. Such values are excluded elsewhere: α ≥ β makes α at least 23, and the first claim allows at most two vertices of weight 5.':have+' is too small. Contradiction.'))};
 t.slider('α',21,32,23,v=>{a=v;go()});t.slider('β',15,32,23,v=>{b=v;go()});t.slider('m₁ (weight 5)',0,4,2,v=>{m=v;go()});t.slider('m̄₁ (weight 5, dual)',0,4,2,v=>{n=v;go()});out=t.say();go();
});
steps('pigeon','Why the hardest points can be skipped',['A vertex a of weight 2. Its neighbourhood G has 23 vertices, and each is a possible marked point.','Suppose five of its neighbours are exceptional (gold). Along each of these five edges the two neighbourhoods can be glued.','Sort the points by difficulty and drop the four hardest (crossed out).','Four drops cannot hit five gold points. At least one gluing test is still made, and it would find the graph F.'],(i,g)=>{
 const gold=[3,8,11,17,21],drop=[3,8,11,14],P=k=>{const u=-Math.PI*.93+k*Math.PI*1.86/22;return [160+118*Math.sin(u),104-88*Math.cos(u)]};
 for(let k=0;k<23;k++){const [x,y]=P(k),hot=i>0&&gold.includes(k),out=i>1&&drop.includes(k),win=i===3&&hot&&!out;g.line(160,104,x,y,win?'teal':hot?'gold':'line',win?3:hot?2:1);g.circle(x,y,win?9:7,win?'teal':hot?'gold':'mist','line',1);if(out){g.line(x-6,y-6,x+6,y+6,'red',2.4);g.line(x-6,y+6,x+6,y-6,'red',2.4)}}
 g.node(160,104,'a','purple',14);
},206);
lesson({scene:'glue',frames:[0,1,2,3],title:'Two circles, one group',question:'Which links does the computer have to find?',options:['The links from A to B and to the extra people','The links inside K','The links from a to A'],correct:0,link:'Everything inside the two circles is known from the lists. a is not a friend of anybody in A.',next:['toy','funnel','excess']});
})();
