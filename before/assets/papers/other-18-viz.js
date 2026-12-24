// Pictures for the Other-18 explanation.
(()=>{
'use strict';
const raise=n=>String(n).replace(/\d/g,d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
const {scene,steps,widget,lesson}=W,PI=Math.PI,POLY={2:7,3:11,5:37,7:131};
const seq=p=>{let x=1;const o=[];for(let i=0;i<2**p-1;i++){o.push(x>>(p-1)&1);x<<=1;if(x>>p&1)x^=POLY[p]}return o},C={};[2,3,5,7].forEach(p=>C[p]=seq(p));
const colour=(P,n)=>P.reduce((s,p)=>s^C[p][n%C[p].length],0),size=P=>P.reduce((q,p)=>q*(2**p-1),1),hue=['gold','teal'];
scene('wrap','From a circle to a line',21,(i,g)=>{
 const c=[62,84],R=46;for(let j=0;j<7;j++){const a=-PI/2+j*2*PI/7,p=[c[0]+R*Math.cos(a),c[1]+R*Math.sin(a)];g.circle(...p,12,hue[C[3][j]],i&&(i-1)%7===j?'red':'white',3);g.text(...p,j,'white',12)}
 for(let j=0;j<i;j++){const x=136+(j%7)*26,y=44+Math.floor(j/7)*40;g.rect(x-11,y-13,22,26,hue[C[3][j%7]],'none',4);g.text(x,y,j+1,'white',11)}
 return i===0?'Seven places on a circle in two colours, with no one-coloured run of 4.':i<21?'Lap '+(Math.ceil(i/7))+': copy the colours onto the line.':'After three laps: 21 numbers without a one-coloured run of 4. So w(4) is more than 21.';
},170);
scene('register','Three switches and one rule',14,(i,g)=>{
 let x=1,o=[];for(let j=0;j<i;j++){const b=x>>2&1;o.push(b);x<<=1;if(b)x^=11}const d=[x>>2&1,x>>1&1,x&1];
 d.forEach((b,j)=>{g.rect(70+j*62,40,46,46,b?'teal':'mist',j===0?'gold':'line',8);g.text(93+j*62,63,b,b?'white':'ink',22)});[1,0].forEach(j=>g.arrow(130+j*62,63,118+j*62,63,'muted',2));g.arrow(68,63,38,63,'gold',2.6);if(d[0])g.path('M93 38 C93 4 217 4 217 36','red',2.4,'none');if(d[0])g.path('M93 38 C93 14 155 14 155 36','red',2.4,'none');
 o.forEach((b,j)=>{g.rect(16+j*21,122,18,24,hue[b],'none',3);g.text(25+j*21,134,b,'white',12)});g.text(16,106,'colours','muted',11,'start');
 return 'State '+d.join('')+' = α'+raise(i%7)+'. '+(i===7?'Back at the start: the pattern repeats after 7 steps.':i===14?'Twice around: the same seven colours again.':d[0]?'A 1 falls out next, so the rule adds 011.':'A 0 falls out next: only shift.');
},158);
steps('wall','Differences fill the space',['Four elements of a run, drawn as points in space. All have colour 1: they lie on the upper level, outside the wall.','Subtract neighbours. The three differences lie in the wall, drawn as a floor.','But the algebra says: the three differences point in independent directions.','Three independent directions cannot lie on a floor. So the run cannot have one colour.'],(i,g)=>{
 const P=[[92,46],[150,66],[206,38],[256,60]],o=[150,130];g.poly([[60,104],[250,104],[292,158],[20,158]],i===3?'rose':'mint',i===3?'red':'teal',1.8);g.text(40,168,'wall (first digit 0)','muted',11,'start');
 if(i<2){g.poly([[60,30],[250,30],[292,78],[20,78]],'none','gold',1.4);P.forEach((p,j)=>{g.circle(...p,6,'gold');g.text(p[0],p[1]-14,'u'+'₀₁₂₃'[j],'ink',13)});for(let j=0;j<3;j++)g.arrow(...P[j],...P[j+1],'purple',2.2,8)}
 if(i>=1){const V=i<2?[[58,14],[54,-16],[46,16]]:i===2?[[64,12],[-20,-70],[-58,14]]:[[62,10],[40,-17],[-52,14]];V.forEach((v,j)=>{g.arrow(...o,o[0]+v[0],o[1]+v[1],i===3?'red':'purple',2.8);if(i>1)g.text(o[0]+v[0]*1.2,o[1]+v[1]*1.25,'v'+'₀₁₂'[j],'purple',13)});g.circle(...o,4,'ink')}
},176);
widget('mix','Two clocks and their mix',t=>{
 const c=t.canvas(150);let P=[2,3],out,k='2 and 3';const go=()=>{const g=c.clear(),n=21,w=13;const row=(y,l,f)=>{g.text(6,y+10,l,'ink',12,'start');for(let j=0;j<n;j++){const b=f(j);g.rect(40+j*w,y,w-1.5,20,hue[b],'none',2)}};row(10,'p='+P[0],j=>C[P[0]][j%C[P[0]].length]);row(42,'p='+P[1],j=>C[P[1]][j%C[P[1]].length]);row(88,'mix',j=>colour(P,j));g.text(40,126,'0','muted',11);g.text(40+20*w+5,126,'20','muted',11);out('Periods '+(2**P[0]-1)+' and '+(2**P[1]-1)+'. The mix repeats after '+size(P)+' places and has no one-coloured run of '+(P[0]+P[1]+1)+'.')};
 t.pick('Primes',['2 and 3','2 and 5','3 and 5','5 and 7'],v=>{k=v;P=v.split(' and ').map(Number);go()}).value=k;out=t.say();go();
});
widget('explore','Follow a run',t=>{
 const c=t.canvas(150);let P=[2,3],a=0,d=1,out;const go=()=>{const g=c.clear(),s=P.reduce((x,y)=>x+y),Q=size(P),L=[];for(let j=0;j<=s;j++)L.push((a+j*d)%Q);const w=Math.min(44,300/(s+1));L.forEach((n,j)=>{const x=10+(300-w*(s+1))/2+j*w;g.rect(x+1,40,w-3,44,hue[colour(P,n)],'none',5);g.text(x+w/2,62,colour(P,n),'white',16);g.text(x+w/2,102,n,'muted',w<26?9:12)});g.text(160,20,(s+1)+' terms on a circle of '+Q,'ink',13);const u=new Set(L.map(n=>colour(P,n)));out(d%Q===0?'This step is a whole lap, so it is not allowed.':u.size===2?'Both colours appear.':'One colour! (This never happens.)')};
 t.pick('Primes',['2','3','5','2 and 3','2 and 5','3 and 5','2, 3 and 5'],v=>{P=v.match(/\d/g).map(Number);go()}).value='2 and 3';t.slider('Start',0,60,0,v=>{a=v;go()});t.slider('Step',1,60,1,v=>{d=v;go()});out=t.say();go();
});
const isP=n=>{if(n<2)return false;for(let i=2;i*i<=n;i++)if(n%i===0)return false;return true};
widget('split','Split k − 1 into primes',t=>{
 const c=t.canvas(120);let k=25,out;const go=()=>{const g=c.clear();let n=k-1;const L=[];while(n>1){let p=n;while(!isP(p))p--;L.push(p);n-=p}let x=12,f=1;const w=296/(k-1);L.forEach((p,j)=>{g.rect(x,34,p*w-2,42,['teal','purple','gold','blue','red'][j%5],'none',4);if(p*w>16)g.text(x+p*w/2-1,56,p,'white',14);x+=p*w;f*=1-2**-p});if(n)g.rect(x,34,w-2,42,'mist','none',3);g.text(12,96,'total '+(k-1),'muted',12,'start');out('k = '+k+': '+(k-1)+' = '+L.join(' + ')+(n?' + 1 (the 1 is not used)':'')+'. So w('+k+') is more than '+((k-1)/k*f/(n?4:2)).toFixed(3)+' · k · 2ᵏ.')};
 t.slider('k',3,120,25,v=>{k=v;go()});out=t.say();go();
});
lesson({scene:'register',frames:[0,3,5,7],title:'A pattern made by switches',question:'When does the rule add 011?',options:['When a 1 falls out on the left','At every step','When all switches are off'],correct:0,link:'Shifting multiplies by α. If a 1 falls out, α³ is replaced by α + 1, which is 011.',next:['wrap','mix','explore']});
})();
