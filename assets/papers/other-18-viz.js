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
{ // ---- second pass ----
const bin=(x,p)=>x.toString(2).padStart(p,'0'),pw=p=>{let x=1;const o=[];for(let i=0;i<2**p-1;i++){o.push(x);x<<=1;if(x>>p&1)x^=POLY[p]}return o},PW={2:pw(2),3:pw(3),5:pw(5),7:pw(7)},gcd=(a,b)=>b?gcd(b,a%b):a;
const best=f=>{const n=f.length;let L=0,D=1;for(let d=1;d<=n/2;d++){const m=n/gcd(n,d);for(let s=0;s<gcd(n,d);s++){let r=0,prev=-1;for(let i=0;i<2*m;i++){const v=f[(s+i*d)%n];if(v===prev)r++;else{r=1;prev=v}if(r>L&&r<=m){L=r;D=d}}}}return[L,D]};
widget('game','Can you escape?',t=>{
 const c=t.canvas(140);let n=9,col=[1,1,0,0,1,1,0,0,1],out,row;const go=()=>{const g=c.clear();let hit=null;for(let d=1;d<n&&!hit;d++)for(let a=0;a+2*d<n;a++)if(col[a]===col[a+d]&&col[a]===col[a+2*d]){hit=[a,a+d,a+2*d];break}const X=i=>160+(i-(n-1)/2)*33;for(let i=0;i<n;i++){const h=hit&&hit.includes(i);g.circle(X(i),76,14,hue[col[i]],h?'red':'white',h?4:1);g.text(X(i),76,i+1,'white',14)}if(hit)for(let j=0;j<2;j++)g.path(`M${X(hit[j])} 58Q${(X(hit[j])+X(hit[j+1]))/2} ${40-(hit[1]-hit[0])*5} ${X(hit[j+1])} 58`,'red',2.5);out(hit?'The numbers '+hit.map(i=>i+1).join(', ')+' have one colour and the equal step '+(hit[1]-hit[0])+'.':'No three equally spaced numbers have one colour. '+(n<9?'You have escaped!':''))};
 const mk=()=>{row.replaceChildren();for(let i=0;i<n;i++)t.button(i+1,()=>{col[i]^=1;go()},row)};t.slider('How many numbers',5,9,n,v=>{n=v;mk();go()});row=t.row();out=t.say();mk();go();
});
widget('round','Walk around the circle',t=>{
 const c=t.canvas(190);let n=7,d=3,k=7,out;const go=()=>{if(d>=n)d=n-1;const g=c.clear(),X=i=>[160+76*Math.sin(2*PI*i/n),95-76*Math.cos(2*PI*i/n)],f=n===7?C[3]:n===31?C[5]:n===3?C[2]:null,L=[0];for(let i=1;i<k;i++)L.push(L[i-1]+d);for(let i=1;i<k;i++)g.arrow(...X(L[i-1]%n),...X(L[i]%n),'purple',1.8,n>20?6:13);for(let i=0;i<n;i++){const v=L.findIndex(x=>x%n===i);g.circle(...X(i),n>20?7:13,f?hue[f[i]]:v>=0?'teal':'mist',v===0?'red':'white',v===0?3:1);if(n<=20)g.text(...X(i),i,f||v>=0?'white':'muted',12)}out('Places visited: '+L.slice(0,12).map(x=>x%n).join(', ')+(k>12?', …':'')+'. The walk goes around '+Math.floor(L[k-1]/n)+' times. '+(gcd(n,d)>1?'The step and the circle have a common divisor, so some places are never reached.':'After '+n+' steps all places have been visited.'))};
 t.pick('Places',[7,31,12],v=>{n=+v;go()});t.slider('Step',1,30,d,v=>{d=v;go()});t.slider('Terms',2,31,k,v=>{k=v;go()});out=t.say();go();
});
widget('known','What is known about w(k)',t=>{
 const c=t.canvas(190),K={3:9,4:35,5:178,6:1132};let k=5,out;const go=()=>{const g=c.clear(),lg=v=>Math.log2(Math.max(1,v)),A=[['chance',Math.sqrt((k-1)*2**k),'muted'],['1/10 · k · 2ᵏ',k*2**k/10,'blue'],['1/2 · k · 2ᵏ',k*2**k/2,'teal'],['true value',K[k],'gold']],m=k+Math.log2(k)+3;A.forEach(([s,v,q],i)=>{const y=14+i*42;g.text(10,y,s,'ink',12,'start');g.rect(10,y+9,Math.max(2,(v?lg(v):m)/m*230),18,v?q:'mist',v?'none':'gold',2);g.text(v?18+lg(v)/m*230:125,y+18,v?Math.round(v).toLocaleString('en-US'):'unknown','ink',13,v?'start':'middle')});out('k = '+k+'. Each extra bit of length means the same factor. '+(K[k]?'The exact value is known.':'Nobody knows the exact value.')+' The bound with ½ is only proved for large k.')};
 t.slider('k',3,16,k,v=>{k=v;go()});out=t.say();go();
});
widget('coins','Coin tosses against algebra',t=>{
 const c=t.canvas(180);let p=5,f=null,cnt={},out,seed=7;const rnd=()=>(seed=(seed*1103515245+12345)%2147483648)/2147483648;const toss=()=>{f=Array.from({length:2**p-1},()=>rnd()<.5?0:1)};const go=()=>{const g=c.clear(),n=2**p-1,A=C[p],R=(y,h,s,[L,d])=>{g.text(10,y,s+': longest run '+L,'ink',13,'start',700);const w=300/n;h.forEach((v,i)=>g.rect(10+i*w,y+10,Math.max(1,w-.6),22,hue[v],'none',0));let st=0;for(let a=0;a<n;a++){let ok=true;for(let j=1;j<L;j++)if(h[(a+j*d)%n]!==h[a]){ok=false;break}if(ok){st=a;break}}for(let j=0;j<L;j++)g.circle(10+((st+j*d)%n+.5)*w,y+42,3.4,'red')};const b1=best(A),b2=best(f);R(16,A,'algebra',b1);R(98,f,'coins',b2);g.text(10,166,n+' places. Red points: one longest run.','muted',12,'start');out('For the algebraic circle no run is longer than '+p+'. The coins gave a run of '+b2[0]+' with step '+b2[1]+'.')};
 t.pick('Circle',['31 places','7 places','127 places'],v=>{p={7:3,31:5,127:7}[parseInt(v)];toss();go()});t.button('Toss again',()=>{toss();go()});out=t.say();toss();go();
});
widget('times','Multiply by adding exponents',t=>{
 const c=t.canvas(190);let i=2,j=4,out;const go=()=>{const g=c.clear(),X=k=>[92+70*Math.sin(2*PI*k/7),95-70*Math.cos(2*PI*k/7)],r=(i+j)%7;for(let k=0;k<7;k++){const on=k===i?'teal':k===r?'gold':'mist';g.circle(...X(k),19,on);g.text(...X(k),bin(PW[3][k],3),on==='mist'?'ink':'white',13)}g.text(92,95,'+'+j+' steps','purple',14);const R=[['α'+raise(i),PW[3][i],'teal'],['α'+raise(j),PW[3][j],'purple'],['α'+raise(r),PW[3][r],'gold']];R.forEach(([s,v,q],k)=>{const y=40+k*50;g.text(196,y,s,q,17,'start',700);[...bin(v,3)].forEach((b,l)=>g.cell(226+l*28,y-13,25,26,b,b==='1'?q:'mist',b==='1'?'white':'ink',14));if(k<2)g.text(210,y+25,k?'=':'·','ink',18)});out('α'+raise(i)+' · α'+raise(j)+' = α'+raise(i+j)+(i+j>6?' = α'+raise(r):'')+'. After seven steps the powers start again.')};
 t.slider('First exponent',0,6,i,v=>{i=v;go()});t.slider('Second exponent',0,6,j,v=>{j=v;go()});out=t.say();go();
});
widget('subtract','Look inside a run',t=>{
 const c=t.canvas(220);let p=3,a=2,d=1,out;const go=()=>{const g=c.clear(),n=2**p-1,L=[];for(let j=0;j<=p;j++)L.push(PW[p][(a+j*d)%n]);const h=Math.min(38,196/(p+1)),w=Math.min(26,120/p);g.text(40+w*p/2,10,'terms','muted',12);g.text(190+w*p/2,10,'differences','muted',12);const cells=(x,y,v,f)=>[...bin(v,p)].forEach((b,l)=>g.cell(x+l*w,y,w-2,Math.min(26,h-6),b,l===0?(f?(b==='1'?'red':'mint'):hue[+b]):'mist',l===0&&(!f||b==='1')?'white':'ink',13));L.forEach((v,j)=>{g.text(6,20+j*h+13,(a+j*d)%n,'muted',12,'start');cells(36,20+j*h,v,false)});const D=[];for(let j=0;j<p;j++){D.push(L[j]^L[j+1]);cells(190,20+j*h+h/2,D[j],true)}const B=[];D.forEach(v=>{B.forEach(b=>v=Math.min(v,v^b));if(v)B.push(v)});const one=L.every(v=>v>>(p-1)===L[0]>>(p-1)),wl=D.filter(v=>v>>(p-1)).length;out('The '+p+' differences point in '+B.length+' independent directions. '+(one?'One colour!':wl+' of them '+(wl===1?'starts':'start')+' with 1 (red) and '+(wl===1?'lies':'lie')+' outside the wall: there the colour changes.'))};
 t.pick('Prime',[3,5],v=>{p=+v;go()});t.slider('Start',0,30,a,v=>{a=v;go()});t.slider('Step',1,30,d,v=>{d=v%(2**p-1)||1;go()});out=t.say();go();
});
widget('standing','Which circles move?',t=>{
 const c=t.canvas(160);let d=7,n=0,out,tm;const go=()=>{const g=c.clear(),S=[[2,52,30],[3,150,40],[5,262,48]];S.forEach(([p,x,R])=>{const m=2**p-1,mv=d%m!==0,X=i=>[x+R*Math.sin(2*PI*i/m),70-R*Math.cos(2*PI*i/m)];for(let i=0;i<m;i++)g.circle(...X(i),p===5?4:8,hue[C[p][i]]);g.arrow(x,70,...X(n*d%m),mv?'purple':'red',3,p===5?5:9);g.text(x,138,m+' places','ink',12);g.text(x,153,mv?'moves':'stands still',mv?'purple':'red',12)});const q=[3,7,31].filter(m=>d%m===0);out('Step d = '+d+'. '+(q.length?'It is a multiple of '+q.join(' and ')+'. ':'It is a multiple of none of 3, 7, 31: all circles move. ')+'All three stand still only for multiples of 3 · 7 · 31 = 651.')};
 t.slider('Step d',1,100,d,v=>{d=v;go()});t.button('Take one step',()=>{n++;go()});out=t.say();go();
});
steps('toolong','The product is too long',['Suppose one polynomial f is 0 in the systems of the primes 2, 3 and 5. It has degree at most 9.','The smallest polynomials have the degrees 2, 3 and 5. Each of them divides f.','They are different and have no common factors. So their product divides f.','The product has degree 2 + 3 + 5 = 10. That is longer than f: impossible.'],(i,g)=>{
 const u=28;g.rect(14,30,9*u,30,i===3?'rose':'mint',i===3?'red':'teal',4);g.text(14+4.5*u,45,'f: degree at most 9','ink',14);const L=[[2,'gold'],[3,'purple'],[5,'blue']];let x=14;L.forEach(([p,q],k)=>{if(i===1)g.rect(14,72+k*30,p*u,24,q,'none',4),g.text(14+p*u/2,84+k*30,p,'white',14);if(i>1){g.rect(x,90,p*u-2,34,q,'none',4);g.text(x+p*u/2,107,p,'white',15);x+=p*u}});if(i===3){g.line(14+9*u,20,14+9*u,140,'red',2);g.text(296,142,'10','red',15,'end',700)}
},168);
widget('loss','How much is lost?',t=>{
 const P=[2,3,5,7,11,13],on=new Set([2,3,5,7,11,13]);const c=t.canvas(170);let out;const go=()=>{const g=c.clear();let f=1;g.line(40,14,308,14,'line',1);g.text(6,14,'1','muted',12,'start');P.forEach((p,i)=>{if(on.has(p))f*=1-2**-p;const h=f*128;g.rect(40+i*45,142-h,38,h,on.has(p)?'teal':'mist','none',2);g.text(59+i*45,134-h,f.toFixed(3),'ink',12);g.text(59+i*45,156,p,on.has(p)?'ink':'muted',13)});out('The bars show what is left after each prime. Final product: '+f.toFixed(4)+'. '+(on.has(2)?'The prime 2 alone costs a quarter.':'Without the prime 2 much more is left.'))};
 const r=t.row();P.forEach(p=>t.button(p,()=>{on.has(p)?on.delete(p):on.add(p);go()},r));out=t.say();go();
});
widget('three','Three nearly equal primes',t=>{
 const c=t.canvas(130);let n=83,out;const go=()=>{const g=c.clear(),Q=[];for(let i=2;i<n;i++)if(isP(i))Q.push(i);let b=null;for(const x of Q)for(const y of Q){const z=n-x-y;if(x<y&&y<z&&isP(z)&&(!b||z-x<b[2]-b[0]))b=[x,y,z]}if(!b){out('No three different primes add up to '+n+'.');return}let x=12;b.forEach((p,i)=>{const w=p/n*296;g.rect(x,40,w-3,46,['teal','purple','gold'][i],'none',4);g.text(x+w/2-1,63,p,'white',17);x+=w});const f=b.reduce((s,p)=>s*(1-2**-p),1);g.text(160,108,'left over: '+(1-f<1e-7?'more than 99.99999':(f*100).toFixed(5))+' %','ink',14);out(n+' = '+b.join(' + ')+'. The more equal the primes, the smaller the loss.')};
 t.slider('Odd number k − 1',15,201,n,v=>{n=v|1;go()},2);out=t.say();go();
});
steps('square','Squaring a sum when 1 + 1 = 0',['A square with the side x + y.','It consists of x², y² and two equal rectangles xy.','When 1 + 1 = 0, two equal things add up to nothing.','What remains: (x + y)² = x² + y².'],(i,g)=>{
 const o=[96,10],a=84,b=50;if(i===0){g.rect(...o,a+b,a+b,'mint','teal',2)}else{g.rect(o[0],o[1],a,a,'teal','white',2);g.text(o[0]+a/2,o[1]+a/2,'x²','white',20);g.rect(o[0]+a,o[1]+a,b,b,'purple','white',2);g.text(o[0]+a+b/2,o[1]+a+b/2,'y²','white',17);const q=i===1?'gold':i===2?'rose':'none';if(i<3){g.rect(o[0]+a,o[1],b,a,q,'white',2);g.rect(o[0],o[1]+a,a,b,q,'white',2);[[o[0]+a+b/2,o[1]+a/2],[o[0]+a/2,o[1]+a+b/2]].forEach(p=>g.text(...p,'xy',i===1?'white':'red',17))}}g.text(o[0]+a/2,154,'x','ink',15);g.text(o[0]+a+b/2,154,'y','ink',15)
},168);
widget('inside','Smaller systems inside a larger one',t=>{
 const c=t.canvas(170);let p=6,out;const go=()=>{const g=c.clear(),D=[];for(let e=1;e<=p;e++)if(p%e===0)D.push(e);g.rect(12,8,296,146,'mist','muted',10);g.text(160,24,2**p+' elements','ink',14,'middle',700);const M=D.slice(0,-1),w=280/M.length;M.forEach((e,i)=>{const h=30+70*e/p;g.rect(22+i*w,142-h,w-6,h,['sand','mint','sky','rose','lilac'][i%5],'muted',8);g.text(19+i*w+w/2,142-h/2,2**e,'ink',15,'middle',700)});out('The system with 2'+raise(p)+' = '+2**p+' elements contains systems with 2ᵉ elements exactly for the divisors e of '+p+': '+D.join(', ')+'. '+(D.length===2?p+' is prime, so there is nothing in between.':''))};
 t.slider('Exponent',2,12,p,v=>{p=v;go()});out=t.say();go();
});
}
lesson({scene:'register',frames:[0,3,5,7],title:'A pattern made by switches',question:'When does the rule add 011?',options:['When a 1 falls out on the left','At every step','When all switches are off'],correct:0,link:'Shifting multiplies by α. If a 1 falls out, α³ is replaced by α + 1, which is 011.',next:['wrap','mix','explore']});
})();
