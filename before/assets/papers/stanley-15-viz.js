// Pictures for the Stanley-15 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const sup=n=>[...''+n].map(d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join('');
widget('mirror','A kaleidoscope with two mirrors',t=>{
 const c=t.canvas(186);let m=5,w=[],out;const P=(r,a)=>[160+r*Math.cos(a),94-r*Math.sin(a)];
 const go=()=>{const g=c.clear(),n=2*m,h=Math.PI/m;let at=0,dir=1;const seen=[0];w.forEach(x=>{const step=(x==='s')===(at%2===0)?1:-1;at=(at+step+n)%n;seen.push(at)});
  for(let i=0;i<n;i++){const a=i*h,b=a+h,l=Math.min(i,n-i);g.poly([P(0,0),P(78,a),P(78,b)],i===at?'gold':seen.includes(i)?'mint':'none','line',1);const q=P(56,a+h/2);g.text(q[0],q[1],l,i===at?'white':'ink',Math.min(15,60/m+5),'middle',600)}
  [[h,'s','teal'],[0,'t','purple']].forEach(([a,s,k])=>{g.line(...P(88,a),...P(88,a+Math.PI),k,3);const q=P(97,a);g.text(q[0],q[1],s,k,15,'middle',700)});
  out('The angle is 180° / '+m+' = '+Math.round(180/m*10)/10+'°. There are '+n+' pieces. Word: '+(w.join(' ')||'empty')+'. You are in a piece of length '+Math.min(at,n-at)+'.')};
 t.slider('m',2,8,m,v=>{m=v;w=[];go()});const r=t.row();t.button('Step s',()=>{w.push('s');if(w.length>16)w=[];go()},r);t.button('Step t',()=>{w.push('t');if(w.length>16)w=[];go()},r);t.button('Start again',()=>{w=[];go()},r);out=t.say();go();
});
const S4=(()=>{const e='1234',L=w=>[...w].reduce((a,x,i)=>a+[...w].slice(i+1).filter(y=>y<x).length,0),r=(w,i)=>w.slice(0,i)+w[i+1]+w[i]+w.slice(i+2),B={[e]:{[e]:{0:1}}},all=new Set([e]);for(const w of all)for(let i=0;i<3;i++)all.add(r(w,i));
 const list=[...all].sort((a,b)=>L(a)-L(b));for(const x of list.slice(1)){const i=[0,1,2].find(i=>L(r(x,i))<L(x)),h={},add=(y,k,c)=>{(h[y]??={})[k]=(h[y][k]||0)+c};for(const y in B[r(x,i)])for(const k in B[r(x,i)][y]){const c=B[r(x,i)][y][k];add(r(y,i),+k,c);add(y,+k+(L(r(y,i))>L(y)?1:-1),c)}
  for(const z of Object.keys(h).sort((a,b)=>L(b)-L(a)))if(z!==x&&h[z][0]){const c=h[z][0];for(const u in B[z])for(const k in B[z][u])add(u,+k,-c*B[z][u][k])}B[x]=h}return{B,L,r}})();
widget('kl','The elements of Kazhdan and Lusztig',t=>{
 const c=t.canvas(176);let w=['2','1','3','2'],out;const col=['teal','purple','gold','blue','red'];
 const go=()=>{let x='1234';w.forEach(i=>x=S4.r(x,i-1));const g=c.clear(),h=S4.B[x],Y={};Object.keys(h).filter(y=>Object.values(h[y]).some(v=>v)).forEach(y=>(Y[S4.L(y)]??=[]).push(y));const n=S4.L(x);let two=0;
  for(const l in Y){const R=Y[l],y0=166-l*(150/Math.max(n,1)),bw=Math.min(52,312/R.length);R.forEach((y,i)=>{const p=Object.keys(h[y]).filter(k=>h[y][k]).map(k=>(h[y][k]>1?h[y][k]:'')+(k==='0'?'1':'v'+(k>1?sup(k):''))).join('+');if(p.includes('+'))two++;const X=160-R.length*bw/2+i*bw;g.cell(X+1,y0-9,bw-2,17,p,p.includes('+')?'gold':'teal','white',Math.min(12,bw*.27))})}
  out('Word '+(w.join(' ')||'empty')+' gives the arrangement '+x+' of length '+n+'. Each row shows the elements below it with one length and their polynomials. '+(two?two+' of them have two terms (gold).':'All have one term.'))};
 const r=t.row();['1','2','3'].forEach(i=>t.button('Exchange '+i+' and '+(+i+1),()=>{w.push(i);if(w.length>12)w=[i];go()},r));t.button('Start again',()=>{w=[];go()},r);out=t.say();go();
});
widget('line','Definite or saddle',t=>{
 const c=t.canvas(170);let a=30,k='Definite: x² + y²',out;const go=()=>{const g=c.clear(),r=a*Math.PI/180,sd=k[0]==='S',N=22;for(let i=0;i<N;i++)for(let j=0;j<12;j++){const x=(i+.5)/N*2-1,y=(j+.5)/12*2-1,X=x*1.83,q=sd?X*X-y*y:X*X+y*y;g.rect(12+i*13.5,4+j*13.5,13,13,Math.abs(q)<.12?'white':q>0?'mint':'rose','none',2)}
  g.line(160-150*Math.cos(r)*.9,85+88*Math.sin(r)*.9,160+150*Math.cos(r)*.9,85-88*Math.sin(r)*.9,'ink',3);const v=sd?Math.cos(2*r):1;out('On the line at '+a+'° the form is '+(Math.abs(v)<.02?'0. It has degenerated.':v>0?'positive.':'negative.')+(sd?'':' That is so for every line.'))};
 t.pick('Form',['Definite: x² + y²','Saddle: x² − y²'],v=>{k=v;go()});t.slider('Direction',0,180,a,v=>{a=v;go()},5);out=t.say();go();
});
steps('signs','Four blocks, sixteen elements',['A product of four blocks has 1, 4, 6, 4, 1 dimensions in the degrees −4, −2, 0, 2, 4.','The lowest element is primitive with the sign plus. The operator carries it to the top.','In degree −2 there are three new primitive elements. Their sign is minus.','In degree 0 there are two more. Their sign is plus again. So the middle has 3 plus and 3 minus.'],(i,g)=>{
 const F=[[0,1,'teal','+'],[1,3,'red','−'],[2,2,'purple','+']];let x=52;[-4,-2,0,2,4].forEach((d,k)=>{const y=160-k*36;g.text(20,y,d,'muted',13);g.line(36,y+17,312,y+17,'line',.8)});
 F.forEach(([lv,n,c,s],f)=>{for(let j=0;j<n;j++){for(let k=lv;k<=4-lv;k++){const y=160-k*36,on=i>f;g.circle(x,y,12,on?c:'mist');if(on&&k<=2)g.text(x,y,s,'white',17,'middle',700);if(on&&k<4-lv)g.line(x,y-13,x,y-23,c,2)}x+=46}});
},180);
steps('two','From cc to dd',['The basis of the product of two blocks: cc, then dc and cd, then dd.','Multiplying cc by ρ changes the first letter with the weight a, the second one with the weight b + ka.','Once more: dc goes to dd with the weight b, and cd with the weight a.','Add both paths: ab + (b + ka)a = a(2b + ka). This is positive, so nothing is lost.'],(i,g)=>{
 const N=(x,y,s,c)=>g.node(x,y,s,c,20,'white');if(i>0){g.arrow(160,150,84,96,i===3?'gold':'teal',2.6,21);g.arrow(160,150,236,96,i===3?'gold':'purple',2.6,21);g.text(98,136,'a','teal',16);g.text(230,136,'b + ka','purple',16)}if(i>1){g.arrow(84,88,160,30,i===3?'gold':'purple',2.6,21);g.arrow(236,88,160,30,i===3?'gold':'teal',2.6,21);g.text(98,48,'b','purple',16);g.text(224,48,'a','teal',16)}
 N(160,152,'cc','ink');N(84,90,'dc','teal');N(236,90,'cd','purple');N(160,28,'dd','gold');if(i===3)g.text(160,90,'a(2b + ka)','gold',15,'middle',700);
},180);
widget('zeta','The parameter ζ',t=>{
 const c=t.canvas(170);let z=1,m=5,out;const a=1,b=1.2;const go=()=>{const g=c.clear(),k=2*Math.cos(Math.PI/m),f=x=>a*(2*b*(1+x)+k*a),h=x=>2*x*a*a,X=x=>34+x*90,Y=y=>152-y*13;g.line(34,152,312,152,'line',1.5);g.line(34,8,34,152,'line',1.5);g.path(`M${X(0)} ${Y(f(0))} L${X(3)} ${Y(f(3))}`,'teal',3);g.path(`M${X(0)} ${Y(h(0))} L${X(3)} ${Y(h(3))}`,'purple',3);g.line(X(z),8,X(z),152,'gold',1.5);g.circle(X(z),Y(f(z)),5,'teal');g.circle(X(z),Y(h(z)),5,'purple');g.text(296,Y(f(2.9))+20,'s t','teal',14);g.text(296,Y(h(2.9))+20,'s s','purple',14);g.text(X(z),162,'ζ','gold',13);
  out('With a = 1 and b = 1.2: for the word s t the number is '+f(z).toFixed(2)+', for the word s s it is '+h(z).toFixed(2)+'. '+(z===0?'For s s hard Lefschetz fails at ζ = 0.':'Both are positive.'))};
 t.slider('ζ',0,3,z,v=>{z=v;go()},.25);t.slider('m (angle 180°/m)',2,8,m,v=>{m=v;go()});out=t.say();go();
});
steps('wheel','One turn',['Everything is known for all elements shorter than xs.','Rouquier’s chains give hard Lefschetz for every ζ ≥ 0.','For large ζ the signs are known. Since nothing degenerates, they are the same at ζ = 0.','The signs show that all smaller pieces split off. So the theorem holds for xs, and we can go on.'],(i,g)=>{
 const P=[[160,28,'known below xs'],[262,92,'hL for all ζ'],[160,156,'signs at ζ = 0'],[58,92,'theorem for xs']];P.forEach(([x,y,s],k)=>g.cell(x-54,y-16,108,32,s,k<=i?['teal','purple','blue','gold'][k]:'mist',k<=i?'white':'muted',13));
 [[214,34,252,72],[252,112,216,150],[104,150,66,112],[66,72,104,34]].forEach((q,k)=>{if(i>k||(i===3&&k===3))g.arrow(...q,'ink',2.4)});
},184);
lesson({scene:'two',frames:[0,1,2,3],title:'Two ways to the top',question:'Why does hard Lefschetz hold for two different mirrors?',options:['Both paths give positive numbers, so the sum is not 0','Both paths give the same number','There is only one path'],correct:0,link:'For the same mirror twice, one path becomes negative and the sum is 0.',next:['kl','zeta','signs']});
})();
