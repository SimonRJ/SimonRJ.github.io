// Pictures for the Other-04 explanation. All numbers are calculated here or come from the row rules of Section 2.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const at=(t,...d)=>{const a=String(t.arg??'').split(',');return d.map((v,i)=>a[i]!==undefined&&a[i]!==''&&!isNaN(+a[i])?+a[i]:v)}; // the starting state a note asks for: picture@a,b
// Partitions of n, and character values by the Murnaghan-Nakayama rule on beta numbers.
const parts=(n,m=n)=>n?Array.from({length:Math.min(n,m)},(_,i)=>Math.min(n,m)-i).flatMap(k=>parts(n-k,k).map(p=>[k,...p])):[[]];
const memo={};
function chi(row,col){if(!col.length)return 1;const key=row+'|'+col;if(key in memo)return memo[key];const k=col[0],m=row.length,b=row.map((x,i)=>x+m-1-i);let t=0;
 b.forEach((x,i)=>{const y=x-k;if(y<0||b.includes(y))return;const over=b.filter(z=>z>y&&z<x).length,c=b.slice();c[i]=y;c.sort((u,v)=>v-u);t+=(over%2?-1:1)*chi(c.map((z,j)=>z-(m-1-j)),col.slice(1))});return memo[key]=t}
const name=p=>{const o=[];p.forEach(x=>{const l=o[o.length-1];l&&l[0]===x?l[1]++:o.push([x,1])});return o.map(([x,c])=>x+(c>1?'⁰¹²³⁴⁵⁶⁷⁸⁹'[c]:'')).join(' ')};
const P=(()=>{const N=2000,p=new Float64Array(N+1);p[0]=1;for(let k=1;k<=N;k++)for(let i=k;i<=N;i++)p[i]+=p[i-k];return p})();
const pc=x=>(100*x).toFixed(1)+'%';
widget('table','A character table',t=>{
 const c=t.canvas(250);let [n,r]=at(t,5,-1),out;
 const go=()=>{const ps=parts(n),m=ps.length,T=ps.map(a=>ps.map(b=>chi(a,b)));if(r<0||r>=m)r=m-1;const g=c.clear(),w=Math.min(40,250/m),h=Math.min(26,215/m),X=62,Y=24;
  ps.forEach((b,j)=>{if(m<8)g.text(X+(j+.5)*w,14,name(b),'muted',9)});
  T.forEach((q,i)=>{if(m<16)g.text(X-6,Y+(i+.5)*h,name(ps[i]),i===r?'ink':'muted',Math.min(11,h*.7),'end',i===r?'700':undefined);
   q.forEach((v,j)=>{g.cell(X+j*w,Y+i*h,w-1.5,h-1.5,m<16?v:'',v<0?'rose':v?'mint':'mist','ink',Math.min(12,h*.6))})});
  g.rect(X-2,Y+r*h-1.5,m*w+2.5,h+1.5,'none','gold',4);
  const neg=T[r].filter(v=>v<0).length,z=T[r].filter(v=>!v).length;out('Row '+name(ps[r])+': '+neg+' of '+m+' entries are negative ('+pc(neg/m)+'), '+z+' are zero. Red is negative, green is positive.')};
 t.slider('n',3,8,n,v=>{n=v;r=-1;go()});const q=t.row();t.button('Row above',()=>{r=Math.max(0,r-1);go()},q);t.button('Row below',()=>{r=Math.min(parts(n).length-1,r+1);go()},q);out=t.say();go();
});
widget('dial','The ratio is a dial',t=>{
 const c=t.canvas(200);let a=at(t,82)[0]/100,out;const f=x=>1-Math.exp(-x);
 const go=()=>{const g=c.clear(),X=x=>40+250*x,Y=y=>172-210*y;g.line(40,172,296,172,'ink',1.5);g.line(40,172,40,20,'ink',1.5);
  [[.5,'50%: the sign row','muted'],[1-1/Math.E,'63.2%: the edge','purple']].forEach(([y,s,k])=>{g.line(40,Y(y),292,Y(y),k,1.5,1);g.text(46,Y(y)-9,s,k,11,'start')});
  g.path('M'+Array.from({length:51},(_,i)=>X(i/50)+' '+Y(f(i/50))).join(' L'),'teal',3);g.line(X(a),172,X(a),Y(f(a)),'gold',1.5,1);g.circle(X(a),Y(f(a)),6,'gold');g.text(X(a),186,'γ = '+a.toFixed(2),'ink',12);
  out('Share of negative entries in the limit: '+pc(f(a))+'.'+(a>.823&&a<.83?' Theorem A of the preprint was just below this ratio.':f(a)>.5?' This is more than the sign row has.':' This is less than the sign row has.'))};
 t.slider('γ in hundredths',1,99,Math.round(100*a),v=>{a=v/100;go()});out=t.say();go();
});
const ST=[[8,35.10],[3,28.84],[4,28.62],[5,28.41],[6,28.20],[8,28.01],[10,27.81],[13,27.62],[17,27.42],[22,27.23],[28,27.03],[36,26.84],[47,26.64],[60,26.45],[78,26.26],[100,26.06],[129,25.87],[166,25.68],[214,25.49],[276,25.29],[356,25.10],[459,24.91],[591,24.72],[762,24.52],[982,24.33],[1266,24.14],[1632,23.95],[2104,23.75],[2712,23.56],[3495,23.37],[4505,23.18],[5807,22.98],[7485,22.79],[9648,22.60],[12436,22.41],[16029,22.21],[20661,22.02],[26631,21.83],[34326,21.64],[44245,21.45],[57030,21.25],[73510,21.06],[94751,20.87],[122130,20.68],[157421,20.48],[202909,20.29],[261542,20.10],[337117,19.91],[434530,19.71],[560092,19.52],[721936,19.33],[930546,19.14],[1199436,18.94],[1546025,18.75],[1992764,18.56],[2568592,18.37],[3310812,18.17],[4267503,17.98],[5500640,17.79],[7090103,17.60],[9138857,17.40],[11779618,17.21],[15183453,17.02],[19570859,16.82],[25226048,16.63],[32515359,16.43],[41910988,16.24],[54021574,16.03],[69631631,15.83],[89752366,15.61],[115687182,15.36],[149116115,15.07],[192204662,14.64]];
widget('stairs','The real blocks for a 37-digit number',t=>{
 const c=t.canvas(214);let [k]=at(t,0),out;const tot=ST.reduce((s,b)=>s+b[0],0);
 const go=()=>{const g=c.clear();let R=0;const X=r=>40+264*Math.log10(1+r)/Math.log10(1+tot),Y=h=>18+(36-h)*166/22;g.line(40,184,306,184,'ink',1.5);g.line(40,184,40,14,'ink',1.5);
  ST.forEach(([n,h],i)=>{const a=X(R),b=X(R+n);R+=n;g.rect(a,Y(h),Math.max(.8,b-a-.4),184-Y(h),i===k?'gold':i%2?'mint':'teal','none',0)});
  g.text(172,200,'number of parts so far (log scale, up to 8.6 · 10⁸)','muted',11);[36,30,24,18].forEach(h=>{g.text(34,Y(h),'10'+[...String(h)].map(d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join(''),'muted',10,'end')});
  const [n,h]=ST[k],e=Math.floor(h);out('Block '+k+' of '+(ST.length-1)+': '+n.toLocaleString('en')+' equal parts of size about '+(10**(h-e)).toFixed(1)+' · 10'+[...String(e)].map(d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join('')+'.')};
 t.slider('Block',0,ST.length-1,k,v=>{k=v;go()});out=t.say();go();
});
// Laurent polynomials in two variables, as maps from exponent pairs to coefficients.
const mul=(a,b)=>{const o={};for(const u in a)for(const v in b){const [x,y]=u.split(',').map(Number),[s,w]=v.split(',').map(Number),k=(x+s)+','+(y+w);o[k]=(o[k]||0)+a[u]*b[v]}return o};
const S=k=>({[k+',0']:1,['0,'+k]:1});
widget('terms','The row (2, 2, 1)',t=>{
 const c=t.canvas(170);let [j]=at(t,0),out;const cols=parts(5).filter(p=>p.includes(1));
 const go=()=>{const p=cols[j],f=p.filter(x=>x===1).length;let F={'-2,-2':1};p.forEach(k=>{if(k>1)F=mul(F,S(k))});for(let i=1;i<f;i++)F=mul(F,S(1));F=mul(F,{'0,0':2,'1,-1':-1,'-1,1':-1});
  const A=F['0,0']||0,B=mul(F,{...mul(S(1),S(-1))})['0,0']||0,g=c.clear(),v=f*A-B;
  g.text(160,16,'column '+p.join(' + '),'ink',15,'middle','700');[['f₁',f,'sand'],['A',A,'mint'],['B',B,'sky']].forEach(([s,x,k],i)=>{g.cell(30+i*92,36,76,46,x,k,'ink',22);g.text(68+i*92,94,s,'muted',13)});
  g.text(160,120,f+' · '+(A<0?'('+A+')':A)+' − '+(B<0?'('+B+')':B)+' = '+v,'ink',16);g.text(160,148,'divide by 2!, the orders in the block:  χ = '+v/2,v<0?'red':'teal',15,'middle','700');
  const q=chi([2,2,1],p);out('The Murnaghan–Nakayama rule gives '+q+' as well'+(q===v/2?'.':'!'))};
 const q=t.row();t.button('Next column',()=>{j=(j+1)%cols.length;go()},q);out=t.say();go();
});
let seed=7;const rnd=()=>{seed=(seed*1664525+1013904223)%4294967296;return seed/4294967296};
widget('column','One random column',t=>{
 const c=t.canvas(200);let out;seed=at(t,7)[0];const al=Math.PI/Math.sqrt(6),n=40000,s=Math.sqrt(n)/al;
 const go=()=>{const g=c.clear(),f=[];for(let k=1;k<=700;k++)f.push(Math.floor(-Math.log(1-rnd())*s/k));const K=80,X=k=>30+270*k/K,Y=v=>172-52*v;g.line(30,172,304,172,'ink',1.5);
  g.line(30,Y(1),300,Y(1),'muted',1,1);g.text(300,Y(1)-9,'mean 1','muted',11,'end');let sum=0;const pts=[];for(let k=1;k<=K;k++){const v=k*f[k-1]/s;g.rect(X(k-1)+.4,Y(Math.min(v,3)),2.6,172-Y(Math.min(v,3)),'mint','none',0);sum+=v;pts.push(X(k)+' '+Y(sum/k))}
  g.path('M'+pts.join(' L'),'purple',2.5);g.text(165,188,'part size k = 1, …, 80','muted',11);out('Green bars: k·f_k / s for each k. Purple line: the average of all bars so far. It settles near 1, although single bars jump. (Independent counts for n near 40,000.)')};
 t.button('Another column',go);out=t.say();go();
});
widget('saving','The price of one step aside',t=>{
 const c=t.canvas(200);let [e]=at(t,30),out;const go=()=>{const T=e/100,g=c.clear(),X=u=>34+268*u/Math.PI,m=.5*Math.log(1+4/(4*Math.sinh(T/2)**2)),Y=v=>168-140*v/4.2;g.line(34,168,304,168,'ink',1.5);g.line(34,168,34,16,'ink',1.5);
  const pts=[];for(let i=0;i<=80;i++){const u=Math.PI*i/80,D=4*Math.sin(u/2)**2;pts.push(X(u)+' '+Y(.5*Math.log(1+D/(4*Math.sinh(T/2)**2))))}g.path('M'+pts.join(' L'),'teal',3);
  g.line(X(Math.min(T,3)),168,X(Math.min(T,3)),22,'gold',1.5,1);g.text(X(Math.min(T,3))+4,24,'u = t','gold',11,'start');g.text(170,184,'angle u between the two variables','muted',11);out('For t = '+T.toFixed(2)+' the exponent lost at the opposite side is '+m.toFixed(2)+' (times s/r²). Small angles cost little. From about u = t on, the price grows like a logarithm.')};
 t.slider('t in hundredths',4,100,e,v=>{e=v;go()});out=t.say();go();
});
widget('circles','Blocks on nested circles',t=>{
 const c=t.canvas(204);let [i]=at(t,0),out;const cx=160,cy=104,R=[86,74,60,44],n=[4,3,5,8],col=['teal','gold','purple','blue'];
 const go=()=>{const g=c.clear(),k=1-i/12;R.forEach((r,l)=>{g.circle(cx,cy,r,'none','line');for(let j=0;j<n[l];j++){const a=.05*(j-(n[l]-1)/2)*3*(1-k)+k*(2*Math.PI*j/n[l]+l);g.circle(cx+r*Math.cos(a),cy-r*Math.sin(a),4.5,col[l])}});g.circle(cx,cy,2,'ink');
  g.text(cx,cy-95,'radius 1','muted',11);['block 0','block 1','block 2','block 3'].forEach((s,l)=>g.text(14,24+l*18,s,col[l],12.5,'start',600));out(i<12?'Four blocks, each on its own circle, not to scale. Later blocks lie further inside. Move the slider: the points turn towards one direction.':'All points in one direction: every power sum is as large as it can be. This is the center of the integral.')};
 t.slider('Turn together',0,12,i,v=>{i=v;go()});out=t.say();go();
});
widget('cluster','Pulled together, pushed apart',t=>{
 const c=t.canvas(170);let [N]=at(t,8),out;
 const eq=n=>{let x=Array.from({length:n},(_,i)=>(i-(n-1)/2)*.5);for(let k=0;k<4000;k++){const d=x.map((a,i)=>-a+x.reduce((s,b,j)=>j===i?s:s+1/(a-b),0));x=x.map((a,i)=>a+.01*d[i])}return x};
 const go=()=>{const g=c.clear(),x=eq(N),w=Math.max(...x),k=130/Math.sqrt(2*20);g.line(16,96,304,96,'line',2);g.path('M'+Array.from({length:61},(_,i)=>{const u=-6.6+i*.22;return (160+k*u)+' '+(96-60*(1-u*u/44))}).join(' L'),'mist',2);x.forEach(a=>g.circle(160+k*a,96,6,'teal'));g.arrow(30,130,90,130,'gold',2.5);g.arrow(290,130,230,130,'gold',2.5);g.text(160,130,'power sums pull','gold',12);g.text(160,152,'factors between equal variables push','teal',12);
  out(N+' points at rest. They fill an interval of half width '+w.toFixed(2)+', a little less than √(2N) = '+Math.sqrt(2*N).toFixed(2)+'. These are the zeros of the Hermite polynomial H_'+N+'.')};
 t.slider('Points N',2,20,N,v=>{N=v;go()});out=t.say();go();
});
widget('relax','A path that corrects itself',t=>{
 const c=t.canvas(186);let [i]=at(t,0),out;const f=x=>.42*Math.cos(1.1*x)+.25*x*x/9,X=x=>160+44*x,Y=y=>120-70*y,it=k=>x=>{let u=0;for(let a=0;a<k;a++)u=f(x+.55*u);return u};
 const go=()=>{const g=c.clear();g.line(20,120,300,120,'line',1.5);for(let k=0;k<=i;k++){const h=it(k);g.path('M'+Array.from({length:61},(_,a)=>{const x=-3+a*.1;return X(x)+' '+Y(h(x))}).join(' L'),k===i?'teal':'line',k===i?3.5:1.5)}
  let e=0;for(let x=-3;x<=3;x+=.1)e=Math.max(e,Math.abs(it(i+1)(x)-it(i)(x)));out(i===0?'Round 0: the straight path. (A model equation with one variable.)':'Round '+i+': the next correction is at most '+(e<1e-3?'10^('+Math.log10(e).toFixed(1).replace('-','−')+')':e.toFixed(3))+'. The curves soon lie on top of each other.')};
 t.slider('Round',0,7,i,v=>{i=v;go()});out=t.say();go();
});
widget('pay','Gain against loss',t=>{
 const c=t.canvas(190);let [a]=at(t,82),out;const go=()=>{const y=a/100,g=c.clear(),k=1.4,gain=.5*k,loss=gain/y,Y=v=>160-88*v;g.line(40,160,290,160,'ink',1.5);g.rect(70,Y(gain),60,160-Y(gain),'rose');g.rect(190,Y(loss),60,160-Y(loss),'mint');g.rect(190,Y(loss),60,Y(gain)-Y(loss),'teal');g.line(130,Y(gain),190,Y(gain),'muted',1.5,1);
  g.text(100,174,'gain between blocks','muted',11);g.text(220,174,'loss of the power sums','muted',11);if(loss-gain>.06)g.text(258,(Y(loss)+Y(gain))/2,'surplus','teal',12,'start','700');out('At γ = '+y.toFixed(2)+' the loss is '+(1/y).toFixed(2)+' times the gain. The surplus is '+pc(1/y-1)+' of the gain.'+(y>.97?' Almost nothing is left to pay with.':''))};
 t.slider('γ in hundredths',50,99,a,v=>{a=v;go()});out=t.say();go();
});
widget('patterns','All patterns together',t=>{
 const c=t.canvas(186);let [m,r]=at(t,12,1000),out;const go=()=>{const g=c.clear(),q=[];let L=0;for(let k=1;k<=6;k++){L+=Math.log((r-k+1)/k);q.push(L-k*m)}const Y=v=>150-Math.max(0,Math.min(1,(v+40)/60))*126;g.line(30,150,300,150,'ink',1.5);g.line(30,Y(0),300,Y(0),'gold',1.5,1);g.text(300,Y(0)-9,'as large as the center','gold',11,'end');q.forEach((v,i)=>{g.rect(44+i*42,Y(v),28,150-Y(v),v>0?'rose':'mint');g.text(58+i*42,164,i+1,'muted',12)});g.text(170,179,'number of displaced variables (log scale)','muted',11);
  const s=Math.expm1(r*Math.log1p(Math.exp(-m)));out('Total outside the center: '+(s>1e6?'far more than the center':s<1e-3?'about 10^('+Math.log10(s).toFixed(1).replace('-','−')+') times the center':s.toFixed(3)+' times the center')+'. '+(s<.1?'The price beats the number of patterns.':'The price per variable is still too low.'))};
 t.slider('Price per variable m',2,40,m,v=>{m=v;go()});t.pick('Variables r',[[100,'100'],[1000,'1000'],[100000,'100,000']],v=>{r=+v;go()}).value=r;out=t.say();go();
});
widget('product','The factor S₁S₋₁',t=>{
 const c=t.canvas(196);let [d]=at(t,20),out;const n=12;const go=()=>{const g=c.clear(),R=76,cx=100,cy=98;g.circle(cx,cy,R,'none','line');let a=0,b=0;for(let i=0;i<n;i++){const u=.9+(d/100)*Math.PI*((i+.5)/n*2-1)*(1+.12*Math.sin(5*i));g.circle(cx+R*Math.cos(u),cy-R*Math.sin(u),5,'teal');a+=Math.cos(u);b+=Math.sin(u)}
  g.arrow(cx,cy,cx+R*a/n,cy-R*b/n,'gold',3);const v=(a*a+b*b)/(n*n);g.rect(218,24,36,150,'mist');g.rect(218,24+150*(1-v),36,150*v,'gold');g.line(212,24,260,24,'ink',2);g.text(236,186,'S₁S₋₁ / r²','muted',12);g.text(266,24,'1','ink',13,'start');out('The points cover '+d+'% of the circle. S₁S₋₁ is '+pc(v)+' of r².')};
 t.slider('Spread in %',1,100,d,v=>{d=v;go()});out=t.say();go();
});
widget('ones','How many ones does a column have?',t=>{
 const c=t.canvas(206);let [n,y]=at(t,400,80),out;y/=100;const al=Math.PI/Math.sqrt(6),go=()=>{const g=c.clear(),s=Math.sqrt(n)/al,X=x=>34+264*x/3,Y=v=>166-140*v,J=Math.floor(3*s);g.line(34,166,302,166,'ink',1.5);for(let j=1;j<=J;j++){const v=P[n-j]/P[n],w=X(1/s)-X(0);g.rect(X((j-1)/s)+.3,Y(v),Math.max(.6,w-.6),166-Y(v),j/s<y?'rose':'mint','none',0)}
  g.path('M'+Array.from({length:61},(_,i)=>X(i/20)+' '+Y(Math.exp(-i/20))).join(' L'),'purple',2.5);g.line(X(y),166,X(y),20,'gold',2,1);g.text(X(y)+5,24,'γs','gold',12,'start');g.text(168,182,'j / s','muted',11);g.text(168,197,'height: share of columns with at least j ones','muted',11);
  const j=Math.ceil(y*s);out('n = '+n+': the exact share of columns with fewer than '+j+' ones is '+pc(1-P[n-j]/P[n])+'. The limit is 1 − e^(−'+y.toFixed(2)+') = '+pc(1-Math.exp(-y))+'.')};
 t.pick('n',[100,400,1000,2000],v=>{n=+v;go()}).value=n;t.slider('γ in hundredths',10,99,Math.round(100*y),v=>{y=v/100;go()});out=t.say();go();
});
widget('margin','A margin that shrinks',t=>{
 const c=t.canvas(190);let [a]=at(t,82),out;const go=()=>{const g=c.clear(),X=x=>34+264*x,Y=v=>160-34*v;g.line(34,160,304,160,'ink',1.5);const pts=[];for(let i=1;i<=98;i++){const y=i/100;pts.push(X(y)+' '+Y(Math.log10(200/(1-y))-2))}g.path('M'+pts.join(' L'),'purple',3);const v=Math.log10(200/(1-a/100))-2;g.circle(X(a/100),Y(v),6,'gold');g.rect(X(0),166,X(.827)-X(0),7,'mint');g.rect(X(.827),166,X(1)-X(.827),7,'teal');g.text(X(.4),182,'old proof','muted',11);g.text(X(.91),182,'new','teal',11);
  out('At γ = '+(a/100).toFixed(2)+' the margin (1 − γ)/200 is '+((1-a/100)/200).toFixed(5)+'. Its inverse sets the size of the box around the center. It grows without bound near 1.')};
 t.slider('γ in hundredths',1,98,a,v=>{a=v;go()});out=t.say();go();
});
steps('sizes','Shares of negative entries for large n',['The sign row: 50%. It was the champion of all small tables.','Theorem A of the preprint, December 2026: about 56.0%, at one ratio.','Block rows with the ratio close to 1: every share below 63.2%. This is the theorem of this page.','Eight more short parts, on the page for Other-03: every share below 100%.'],(i,g)=>{
 [['Sign row',.5,'muted'],['One ratio',.5599,'gold'],['All ratios',1-1/Math.E,'teal'],['Eight more',1,'purple']].forEach(([s,v,k],j)=>{if(j>i)return;g.text(92,28+j*42,s,'ink',12,'end');g.rect(100,14+j*42,200,28,'mist');g.rect(100,14+j*42,200*v,28,k);g.text(100+200*v-6,28+j*42,j===3?'→ 100%':pc(v),'white',12,'end','700')});
},186);
lesson({title:'Why can a row be 63.2% negative?',scene:'sizes',frames:[0,1,2,3],question:'What decides the sign of an entry of a block row?',options:['Whether the column has fewer than about γs ones','The largest part of the column','Whether n is even'],correct:0,link:'The number of ones is compared with r², which is about γs.',next:['dial','terms','ones']});
window.O4={parts,chi,name,P,pc,at,ST};
})();
