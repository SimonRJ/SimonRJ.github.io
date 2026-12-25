// Pictures and activities beside the published Other-14 paper. All are additions by this library.
(()=>{
'use strict';
const raise=n=>String(n).replace(/\d/g,d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
const {scene,steps,widget,lesson}=W,PI=Math.PI,phi=(Math.sqrt(5)-1)/2;
const H=x=>x<=0||x>=1?0:-x*Math.log(x)-(1-x)*Math.log(1-x),G=x=>phi*H(x*x)-x*H(x);
const name=s=>s?[0,1,2].filter(i=>s>>i&1).map(i=>'abc'[i]).join(''):'∅';
widget('family','Build a union-closed collection',t=>{
 const c=t.canvas(196);let F=new Set([1,6]),out;const P=[[160,176],[70,126],[160,126],[70,72],[250,126],[160,72],[250,72],[160,24]];
 const close=()=>{let n=-1;while(n!==F.size){n=F.size;[...F].forEach(a=>[...F].forEach(b=>F.add(a|b)))}};
 const go=()=>{const g=c.clear();for(let s=0;s<8;s++)for(let i=0;i<3;i++)if(!(s>>i&1))g.line(...P[s],...P[s|1<<i],'line',1.4);P.forEach((p,s)=>g.node(...p,name(s),F.has(s)?'teal':'mist',15,F.has(s)?'white':'muted'));
  const n=F.size,w=[0,1,2].map(i=>[...F].filter(s=>s>>i&1).length);out(n===0||(n===1&&F.has(0))?'Tap a set to start.':n+' sets. '+w.map((v,i)=>'abc'[i]+' is in '+v).join(', ')+'. Best share: '+Math.round(100*Math.max(...w)/n)+' percent.')};
 const r=t.row();for(let s=0;s<8;s++)t.button(name(s),()=>{if(F.has(s)){F.delete(s)}else F.add(s);close();go()},r);out=t.say();close();go();
});
widget('coin','The surprise of a coin',t=>{
 const c=t.canvas(170);let x=.9,out;const X=u=>30+264*u,Y=v=>146-176*v;const go=()=>{const g=c.clear();g.line(30,146,300,146,'ink',1.4);let d='';for(let i=0;i<=80;i++)d+=(i?'L':'M')+X(i/80)+' '+Y(H(i/80));g.path(d,'teal',3);[[x,'gold','x'],[x*x,'purple','x²']].forEach(([u,col,l])=>{g.line(X(u),146,X(u),Y(H(u)),col,2,'4 4');g.circle(X(u),Y(H(u)),6,col);g.text(X(u),160,l,col,13)});g.line(X(phi),146,X(phi),150,'red',2);
  const a=H(x),b=H(x*x);out('Missing with chance '+x.toFixed(2)+': surprise '+a.toFixed(3)+'. After joining, chance '+(x*x).toFixed(3)+': surprise '+b.toFixed(3)+'. '+(Math.abs(a-b)<.004?'Almost equal: x is close to the golden number.':b>a?'It goes up.':'It goes down.'))};
 t.slider('Chance x of missing',.05,.98,.9,v=>{x=v;go()},.01);out=t.say();go();
});
const A=[1,0,0,1,0,0,0,1,0,0],B=[0,0,1,1,0,0,1,0,0,0];
scene('union','Joining two random sets',10,(i,g)=>{
 const cell=(j,y,on,col,dim)=>g.rect(48+j*26,y,22,26,on?col:'mist',dim?'line':'none',4);g.text(24,42,'A','teal',16);g.text(24,84,'B','purple',16);g.text(24,146,'A∪B','gold',13);
 for(let j=0;j<10;j++){cell(j,28,A[j],'teal');cell(j,70,B[j],'purple');if(j<i)cell(j,132,A[j]||B[j],'gold');if(j===i-1){g.rect(46+j*26,24,26,138,'none','red',4)}}
 const u=A.slice(0,i).filter((v,j)=>v||B[j]).length;return i===0?'Two random sets with ten elements. A coloured box means: the element is in the set.':i<10?'Element '+i+': '+(A[i-1]||B[i-1]?'in at least one of them, so it is in the union.':'missing in both, so it is missing in the union.'):'A has 3 elements, B has 3, and the union has '+u+'. Being in the union is less rare, so it is more surprising.';
},176);
scene('squeeze','Three chances, one balance',16,(i,g)=>{
 const a=[.15,.5,.95],w0=[.25,.5,.25],s=i/16,e=s*.5/(a[2]-a[0]),w=[w0[0]+e*(a[2]-a[1]),w0[1]-e*(a[2]-a[0]),w0[2]+e*(a[1]-a[0])],X=u=>30+260*u,m=a.reduce((q,x,j)=>q+x*w0[j],0);
 g.line(X(0),120,X(1),120,'ink',3);g.poly([[X(m),122],[X(m)-12,146],[X(m)+12,146]],'gold','none');g.text(X(m),160,'average','muted',12);
 a.forEach((x,j)=>{const r=Math.sqrt(Math.max(0,w[j]))*38;if(r>1)g.circle(X(x),118-r,r,['teal','purple','teal'][j]);g.text(X(x),108-2*r,w[j].toFixed(2),'ink',13)});
 return i===0?'Three numbers with chances 0.25, 0.50 and 0.25.':i<16?'The middle one shrinks, the outer ones grow. The average does not move.':'The middle number has gone. If F got larger this way, slide the other way instead.';
},172);
steps('touch','Up, down, up',['A curve f and a straight line L below it.','They touch at y and at x. There the curve bends upwards.','Between them the curve comes back to the line, so it must bend downwards somewhere.','But the parabola g has the same sign as the bend. It opens downwards: it cannot be +, then −, then +.'],(i,g)=>{
 const f=x=>70*((x-.25)**2)*((x-.75)**2)*14,X=u=>36+250*u,Y=(u,v)=>126-28*u-v*1.7;let d='';for(let j=0;j<=80;j++){const u=j/80;d+=(j?'L':'M')+X(u)+' '+Math.max(6,Y(u,f(u)))}
 if(i<3){g.line(X(0),Y(0,0),X(1),Y(1,0),'ink',2);g.path(d,'teal',3.2);if(i>=1)[[.25,'y'],[.75,'x']].forEach(([u,l])=>{g.circle(X(u),Y(u,0),6,'gold');g.text(X(u),Y(u,0)+20,l,'ink',15);g.text(X(u),Y(u,0)-22,'+','teal',20)});if(i===2){g.circle(X(.5),Y(.5,f(.5)),5,'red');g.text(X(.5),Y(.5,f(.5))-14,'−','red',22)}}
 else{g.line(30,96,296,96,'ink',1.6);let p='';for(let j=0;j<=60;j++){const u=j/60;p+=(j?'L':'M')+X(u)+' '+(96-(72-520*(u-.5)**2)*.9)}g.path(p,'purple',3.2);g.text(X(.5),50,'+','teal',22);g.text(X(.02),124,'−','red',22);g.text(X(.98),124,'−','red',22);[[.25,'y'],[.75,'x']].forEach(([u,l])=>{g.circle(X(u),96,5,'gold');g.text(X(u),114,l,'ink',15)})}
},158);
widget('golden','The gap G(x)',t=>{
 const c=t.canvas(176);let x=.8,out;const X=u=>26+270*u,Y=v=>140-11500*v;const go=()=>{const g=c.clear();g.line(26,140,300,140,'ink',1.4);let d='';for(let i=0;i<=200;i++)d+=(i?'L':'M')+X(i/200)+' '+Y(G(i/200));g.path(d,'teal',3);g.line(X(phi),140,X(phi),150,'red',2.4);g.text(X(phi),164,'golden number','red',11);g.text(X(0),154,'0','muted',11);g.text(X(1),154,'1','muted',11);g.circle(X(x),Y(G(x)),6,'gold');out('x = '+x.toFixed(3)+': φ·H(x²) = '+(phi*H(x*x)).toFixed(4)+' and x·H(x) = '+(x*H(x)).toFixed(4)+'. Gap '+G(x).toFixed(5)+'.')};
 t.slider('x',0,1,.8,v=>{x=v;go()},.005);out=t.say();go();
});
steps('zeros','Counting zeros down the ladder',['If G had an extra zero, it would have four. The gold one is the touching point.','G′ is 0 between neighbours, and also at 0 and at the golden number: five zeros.','G″ is 0 between neighbours: four zeros.','G‴ is 0 between neighbours: three zeros. But it has at most two!'],(i,g)=>{
 const X=u=>54+240*u,R=[['G',[0,phi,.8,1]],['G′',[0,.3,phi,.71,.91]],['G″',[.12,.46,.66,.81]],['G‴',[.28,.56,.74]]];R.forEach(([l,z],r)=>{if(r>i)return;const y=24+r*40;g.text(24,y,l,'ink',16);g.line(X(0),y,X(1),y,'line',2);z.forEach(u=>g.circle(X(u),y,6,r===3?'red':u===phi?'gold':'teal'));if(r){const q=R[r-1][1],n=z.filter(u=>!(r===1&&(u===0||u===phi)));for(let j=0;j<q.length-1;j++){g.line(X(q[j]),y-34,X(n[j]),y-7,'line',1.2);g.line(X(q[j+1]),y-34,X(n[j]),y-7,'line',1.2)}}});
},166);
const lb=(n,k)=>{let s=0;for(let i=1;i<=k;i++)s+=Math.log10((n-k+i)/i);return s};
widget('sizes','Sets of each size',t=>{
 const c=t.canvas(160);let n=40,out;const go=()=>{const g=c.clear(),k=Math.round(n*(1-phi)),M=lb(n,Math.floor(n/2));g.line(24,132,300,132,'ink',1.4);for(let j=0;j<=n;j++){const w=276/(n+1),h=112*lb(n,j)/M;g.rect(24+j*w,132-h,Math.max(1.5,w-1),h,j===k?'gold':j===n-k?'purple':'mint','none')}g.text(24+276*(k+.5)/(n+1),148,k,'gold',13);g.text(24+276*(n-k+.5)/(n+1),148,n-k,'purple',13);const v=lb(n,k),e=Math.floor(v);out('Out of '+n+' elements: about '+(10**(v-e)).toFixed(2)+' × 10'+raise(e)+' sets of size '+k+', and exactly as many of size '+(n-k)+'. (The bars show the number of digits.)')};
 t.slider('Elements',8,90,40,v=>{n=v;go()});out=t.say();go();
});
widget('threshold','Which averages pass the test?',t=>{
 const c=t.canvas(194);let m=.55,x=.62,out;const go=()=>{const g=c.clear(),gap=u=>m*H(u*u)-u*H(u),v=Array.from({length:161},(_,i)=>gap(m+(1-m)*i/160)),lo=Math.min(-.004,...v),hi=Math.max(.004,...v),X=u=>30+264*(u-m)/(1-m),Y=q=>14+128*(hi-q)/(hi-lo);
  g.line(30,Y(0),300,Y(0),'ink',1.4);g.text(18,Y(0),'0','muted',13);let d='';v.forEach((q,i)=>d+=(i?'L':'M')+X(m+(1-m)*i/160)+' '+Y(q));g.path(d,'teal',3);g.circle(X(x),Y(gap(x)),6,'gold');g.text(30,164,m.toFixed(3),'muted',12,'start');g.text(298,164,'1','muted',12);g.text(Math.max(40,Math.min(284,X(x))),182,'x = '+x.toFixed(3),'gold',12);
  const low=Math.min(...v);out((low<-1e-6?'Average '+m.toFixed(3)+' fails: the curve goes below zero.':'Average '+m.toFixed(3)+' passes: the curve never goes below zero.')+' At x = '+x.toFixed(3)+' the gap is '+gap(x).toFixed(5).replace('-','−')+'.')};
 let sx;t.slider('Average',.5,.75,.55,v=>{m=v;if(x<m){x=m;sx.set(x.toFixed(3))}go()},.005);sx=t.slider('x',.5,1,.62,v=>{x=Math.max(m,v);if(x!==v)sx.set(x.toFixed(3));go()},.005);out=t.say();go();
});
const Lx=x=>2*phi*(1-x*x)*Math.log(1/(x*x)-1)-4*phi-2*x*x*Math.log(x)+2*(x*x-1)*Math.log(1-x)+x+2*Math.log(x)+1;
widget('tableone','Table 1: calculate the bend yourself',t=>{
 const c=t.canvas(176);let x=.7,out;const X=u=>34+260*(u-.6)/.17,Y=v=>146-1050*v;const go=()=>{const g=c.clear();g.line(34,146,300,146,'ink',1.4);g.line(34,Y(.04),300,Y(.04),'red',1.6,'5 4');g.text(300,Y(.04)-9,'0.04 is enough','red',12,'end');for(let i=0;i<35;i++)g.circle(X(.6+.005*i),Y(Lx(.6+.005*i)),2.6,'teal');g.circle(X(x),Y(Lx(x)),6,'gold');g.text(34,161,'0.600','muted',12);g.text(290,161,'0.770','muted',12);g.text(20,146,'0','muted',12);
  const k=Math.round((x-.6)/.005),n=.6+.005*k;out('L('+x.toFixed(3)+') = '+Lx(x).toFixed(4)+'. '+(Math.abs(n-x)<1e-9?'This place is in Table 1.':'The nearest place in Table 1 is '+n.toFixed(3)+', with '+Lx(n).toFixed(4)+'.'))};
 t.slider('x',.6,.77,.7,v=>{x=v;go()},.001);out=t.say();go();
});
widget('stairs','Table 2: climb down the staircase',t=>{
 const g1=x=>phi*H(x*x),g2=x=>x*H(x),cells=[...document.querySelectorAll('#tab2 tbody tr')].map(r=>[...r.children].map(q=>q.textContent.trim())),xs=[];for(let b=0;b<12;b+=3)for(const r of cells)if(r[b])xs.push(+r[b]);
 if(!xs.length)for(let i=0;i<97;i++)xs.push(.7598+.2202*i/96);
 const c=t.canvas(190);let i=40,out;const go=()=>{const g=c.clear(),a=xs[i],b=xs[i+1],w=b-a,l=a-w,r=b+w,hi=g1(l),lo=g2(r),X=u=>28+270*(u-l)/(r-l),Y=v=>12+144*(hi-v)/(hi-lo),curve=f=>{let d='';for(let j=0;j<=40;j++){const u=l+(r-l)*j/40;d+=(j?'L':'M')+X(u)+' '+Y(f(u))}return d};
  g.rect(X(a),Y(g1(b)),X(b)-X(a),Math.max(1,Y(g2(a))-Y(g1(b))),'sand','none',0);g.path(curve(g1),'teal',3);g.path(curve(g2),'purple',3);g.circle(X(b),Y(g1(b)),5,'teal');g.circle(X(a),Y(g2(a)),5,'purple');g.line(X(a),Y(g2(a)),X(a),164,'line',1.4,'4 4');g.line(X(b),Y(g1(b)),X(b),164,'line',1.4,'4 4');g.text(X(a),175,a.toFixed(4),'muted',12);g.text(X(b),175,b.toFixed(4),'muted',12);g.text(X(r)-4,Y(g1(r))-22,'g₁','teal',15);g.text(X(l)+6,Y(g2(l))+14,'g₂','purple',15);
  out('Step '+(i+1)+' of 96. End of the step on the upper curve: '+g1(b).toFixed(4)+'. Start of the step on the lower curve: '+g2(a).toFixed(4)+'. The yellow band between them is '+(g1(b)-g2(a)).toFixed(4)+' high, so the curves cannot meet on this step.')};
 t.slider('Step',1,96,41,v=>{i=v-1;go()});out=t.say();go();
});
{ // ---- second pass ----
const mn=x=>(''+x).replace('-','−'),FF=(a,w)=>{let s=0;a.forEach((x,i)=>{s-=w[i]*H(x);a.forEach((y,j)=>s+=w[i]*w[j]*H(x*y))});return s},plot=(f,a,b,X,Y,n=160)=>{let d='';for(let i=0;i<=n;i++){const u=a+(b-a)*i/n;d+=(i?'L':'M')+X(u).toFixed(1)+' '+Y(f(u)).toFixed(1)}return d};
widget('rule','Make a rule and test it',t=>{
 const c=t.canvas(180);let a=0,b=.8,p=.75,out;const go=()=>{const g=c.clear(),X=u=>30+260*u,A=[a,b],w=[1-p,p],avg=a*w[0]+b*w[1],D={};A.forEach((x,i)=>A.forEach((y,j)=>{const k=(x*y).toFixed(4);D[k]=(D[k]||0)+w[i]*w[j]}));[[66,'one number'],[146,'product of two']].forEach(([y,s])=>{g.line(X(0),y,X(1),y,'ink',1.4);g.text(X(0),y+14,'0','muted',11);g.text(X(1),y+14,'1','muted',11);g.text(160,y+14,s,'muted',12)});A.forEach((x,i)=>w[i]>0&&g.rect(X(x)-7,66-w[i]*50,14,w[i]*50,'teal','none',2));Object.entries(D).forEach(([k,v])=>v>0&&g.rect(X(+k)-7,146-v*50,14,v*50,'purple','none',2));const f=FF(A,w),h=w[0]*H(a)+w[1]*H(b);out('Average '+avg.toFixed(3)+'. Average surprise: '+h.toFixed(4)+' before, '+(f+h).toFixed(4)+' after multiplying. So F = '+mn(f.toFixed(4))+(f<-1e-4?', negative.':avg>=phi?'. The average is at least 0.618, so F cannot be negative.':'.'))};
 t.slider('Smaller number',0,1,a,v=>{a=+v;go()},.05);t.slider('Larger number',0,1,b,v=>{b=+v;go()},.05);t.slider('Chance of the larger',0,1,p,v=>{p=+v;go()},.05);out=t.say();go();
});
widget('mixing','F is a hill: mix two rules',t=>{
 const R={'always 0.6  /  0 or 1':[[.6],[1],[0,1],[.4,.6]],'0.4 or 0.8  /  0 or 0.9':[[.4,.8],[.5,.5],[0,.9],[1/3,2/3]],'0.2 or 1  /  always 0.6':[[.2,1],[.5,.5],[.6],[1]]};const c=t.canvas(176);let k=Object.keys(R)[0],p=.5,out;const go=()=>{const g=c.clear(),[a,u,b,v]=R[k],f=q=>FF([...a,...b],[...u.map(z=>z*(1-q)),...v.map(z=>z*q)]),F0=f(0),F1=f(1);let lo=1,hi=-1;for(let i=0;i<=40;i++){const z=f(i/40);lo=Math.min(lo,z);hi=Math.max(hi,z)}const X=q=>30+264*q,Y=z=>146-(z-lo)/(hi-lo)*118;g.line(X(0),Y(F0),X(1),Y(F1),'gold',2.5,'6 4');g.path(plot(f,0,1,X,Y,60),'teal',3.5);const l=F0+(F1-F0)*p;g.line(X(p),Y(l),X(p),Y(f(p)),'red',3);g.circle(X(p),Y(f(p)),6,'teal');g.circle(X(p),Y(l),6,'gold');g.text(X(0),166,'first rule','muted',12,'start');g.text(X(1),166,'second rule','muted',12,'end');out('Mixed with '+Math.round(p*100)+' percent of the second rule: F = '+mn(f(p).toFixed(4))+'. On the straight line: '+mn(l.toFixed(4))+'. The curve is never below the line.')};
 t.pick('Two rules with average 0.6',Object.keys(R),v=>{k=v;go()}).value=k;t.slider('Share of the second rule',0,1,p,v=>{p=+v;go()},.05);out=t.say();go();
});
widget('total','The running total and its area',t=>{
 const c=t.canvas(176);let a=.3,b=.9,p=.4,out;const go=()=>{const g=c.clear(),x=Math.min(a,b),y=Math.max(a,b),q=a<=b?p:1-p,X=u=>40+240*u,Y=v=>146-120*v;g.rect(X(x),Y(q),X(y)-X(x),q*120,'mint','none',0);g.rect(X(y),Y(1),X(1)-X(y),120,'mint','none',0);g.rect(X(0),Y(1),240,120,'none','line',1.2);g.line(X(0),Y(0),X(x),Y(0),'teal',4);g.line(X(x),Y(0),X(x),Y(q),'line',1.5,'4 4');g.line(X(x),Y(q),X(y),Y(q),'teal',4);g.line(X(y),Y(q),X(y),Y(1),'line',1.5,'4 4');g.line(X(y),Y(1),X(1),Y(1),'teal',4);g.text(26,Y(0),'0','muted',12);g.text(26,Y(1),'1','muted',12);const m=a*p+b*(1-p);out('The number is '+a+' with chance '+p.toFixed(2)+' and '+b+' otherwise. Average '+m.toFixed(3)+'. Green area under the running total: '+(1-m).toFixed(3)+'. Together 1.')};
 t.slider('First number',0,1,a,v=>{a=+v;go()},.05);t.slider('Second number',0,1,b,v=>{b=+v;go()},.05);t.slider('Chance of the first',0,1,p,v=>{p=+v;go()},.05);out=t.say();go();
});
widget('series','Add up the powers',t=>{
 const c=t.canvas(166);let u=.7,n=5,kind='1/(1−u)',out;const go=()=>{const g=c.clear(),geo=kind==='1/(1−u)',T=[...Array(13)].map((_,k)=>geo?Math.pow(u,k):k?Math.pow(u,k)/k:0),full=geo?1/(1-u):-Math.log(1-u),s=T.slice(0,n+1).reduce((a,b)=>a+b,0),m=280/full;let x=20;T.slice(0,n+1).forEach((v,k)=>{g.rect(x,30,v*m,34,k%2?'teal':'purple','white',1);x+=v*m});g.rect(20,30,280,34,'none','ink',1.6);T.forEach((v,k)=>{const h=v*56;g.rect(22+k*22,146-h,16,Math.max(1,h),k<=n?(k%2?'teal':'purple'):'mist','none',0);g.text(30+k*22,157,k,'muted',10.5)});out('Frame: the full value '+full.toFixed(3)+'. Powers up to '+n+' give '+s.toFixed(3)+'. All pieces are positive. That is why one power at a time is enough.')};
 t.pick('Function',['1/(1−u)','log 1/(1−u)'],v=>{kind=v;go()});t.slider('u = xy',.05,.95,u,v=>{u=+v;go()},.05);t.slider('Powers up to',0,12,n,v=>{n=v;go()});out=t.say();go();
});
widget('reduce','From many numbers to two',t=>{
 const S=[[.1,.15],[.3,.2],[.5,.2],[.7,.2],[.9,.15],[1,.1]];const c=t.canvas(176);let L=S,hist=0,out;const go=()=>{const g=c.clear(),X=u=>24+272*u,m=L.reduce((s,[a,w])=>s+a*w,0);g.line(X(0),128,X(1),128,'ink',2.5);L.forEach(([a,w])=>{g.rect(X(a)-8,128-w*110,16,w*110,'teal','none',2);g.text(X(a),144,mn(+a.toFixed(2)),'muted',12);g.text(X(a),118-w*110,w.toFixed(2),'ink',11.5)});g.line(X(m),128,X(m),152,'gold',3);g.text(X(m),164,'average '+m.toFixed(3),'gold',12);out(L.length+' numbers, F = '+mn(FF(L.map(q=>q[0]),L.map(q=>q[1])).toFixed(4))+'. '+(L.length>2?'Press “Remove one”: weight slides among the first three until one of them is gone.':'Two numbers are left. The average is the same, and F never became larger.'))};
 const r=t.row();t.button('Remove one',()=>{if(L.length<3)return;const [[a,p],[b,q],[d,s]]=L,A=d-b,B=d-a,D=b-a,c2=q/B,c1=Math.min(p/A,s/D),mk=e=>[[a,p+e*A],[b,q-e*B],[d,s+e*D],...L.slice(3)].filter(z=>z[1]>1e-9),U=mk(c2),V=mk(-c1),f=z=>FF(z.map(q=>q[0]),z.map(q=>q[1]));L=f(U)<=f(V)?U:V;go()},r);t.button('Start again',()=>{L=S;go()},r);out=t.say();go();
});
widget('helper','The helper curve and its line',t=>{
 const c=t.canvas(186);let x=.8,y=.4,p=.5,out;const go=()=>{if(y>=x)y=Math.max(.05,x-.05);const g=c.clear(),f=w=>2*(p*H(x*w)+(1-p)*H(y*w))-H(w),m=(f(x)-f(y))/(x-y),l=w=>f(y)+m*(w-y),V=[];const df=w=>f(w)-l(w);for(let i=0;i<=100;i++)V.push(df(i/100),0);const lo=Math.min(...V),hi=Math.max(...V),X=u=>24+272*u,Y=v=>160-(v-lo)/(hi-lo||1)*146;let bad=0,at=0;for(let i=0;i<=200;i++){const w=i/200,z=f(w)-l(w);if(z<bad){bad=z;at=w}if(z<-1e-6)g.line(X(w),Y(z),X(w),Y(0),'rose',2.4)}g.line(X(0),Y(0),X(1),Y(0),'ink',2);g.path(plot(df,0,1,X,Y),'teal',3.2);[[x,'x'],[y,'y']].forEach(([u,s])=>{g.circle(X(u),Y(0),6,'gold');g.text(X(u),Y(0)-14,s,'gold',14)});g.text(X(0),176,'0','muted',11);g.text(X(1),176,'1','muted',11);out('The line through the two points is drawn level, and the distances are enlarged. Would the rule “'+x.toFixed(2)+' or '+y.toFixed(2)+'” be a worst one? Then the curve would lie above the line everywhere. But near '+at.toFixed(2)+' it is below (red). So moving weight there makes F smaller.')};
 t.slider('x',.1,.95,x,v=>{x=+v;go()},.05);t.slider('y',.05,.9,y,v=>{y=+v;go()},.05);t.slider('Chance p of x',.05,.95,p,v=>{p=+v;go()},.05);out=t.say();go();
});
widget('between','Every point from two points',t=>{
 const c=t.canvas(130);let q=.5,out;const go=()=>{const g=c.clear(),x=.8,y=.4,z=q*x+(1-q)*y,X=u=>24+272*u;g.line(X(0),70,X(1),70,'ink',2.5);g.text(X(0),92,'0','muted',12);g.text(X(1),92,'1','muted',12);[[y,'y = 0.4','teal'],[x,'x = 0.8','teal']].forEach(([u,s,k])=>{g.circle(X(u),70,7,k);g.text(X(u),92,s,k,12)});g.line(X(y),44,X(z),44,'gold',4);g.circle(X(z),70,8,'gold');g.text(X(z),28,'z = '+z.toFixed(2),'gold',14);out('z = '+mn(q)+'·x + '+mn(+(1-q).toFixed(2))+'·y. '+(q<0?'q is negative: z lies to the left of y.':q>1?'q is more than 1: z lies to the right of x.':'z lies between the two points.'))};
 t.slider('q',-1,1.5,q,v=>{q=+v;go()},.05);out=t.say();go();
});
widget('mirrorH','The two halves of the entropy curve',t=>{
 const c=t.canvas(172);let x=.62,out;const go=()=>{const g=c.clear(),X=u=>24+272*u,Y=v=>140-160*v;g.line(X(0),140,X(1),140,'ink',1.4);g.path(plot(H,0,1,X,Y),'teal',3);g.line(X(.5),20,X(.5),146,'line',1.4,'4 4');g.line(X(x),Y(H(x)),X(1-x),Y(H(x)),'gold',2,'5 4');[x,1-x].forEach((u,i)=>{g.line(X(u),140,X(u),Y(H(u)),i?'purple':'gold',2);g.circle(X(u),Y(H(u)),6,i?'purple':'gold');g.text(X(u),156,u.toFixed(2),i?'purple':'gold',12)});out('H('+x.toFixed(2)+') = H('+(1-x).toFixed(2)+') = '+H(x).toFixed(4)+'. The square of '+x.toFixed(2)+' is '+(x*x).toFixed(3)+'. '+(Math.abs(x*x-1+x)<.006?'Here the square is the mirror point: the golden number.':'Look for the place where the square is the mirror point.'))};
 t.slider('x',.5,.99,x,v=>{x=+v;go()},.01);out=t.say();go();
});
widget('gilmer','Unions are not equally likely',t=>{
 const Q={'∅, a, ab, abc':[0,1,3,7],'a, bc, abc':[1,6,7],'all subsets of abc':[0,1,2,3,4,5,6,7],'ab, bc, ac, abc':[3,6,5,7]};const c=t.canvas(180);let k=Object.keys(Q)[1],out;const go=()=>{const F=Q[k],n=F.length,D={};F.forEach(a=>F.forEach(b=>D[a|b]=(D[a|b]||0)+1/n/n));const g=c.clear(),w=Math.min(56,296/n),mx=Math.max(...Object.values(D));F.forEach((s,i)=>{const x=160+(i-n/2)*w;g.rect(x+3,140-120/n/mx,w/2-4,120/n/mx,'teal','none',2);g.rect(x+w/2,140-120*(D[s]||0)/mx,w/2-4,120*(D[s]||0)/mx,'purple','none',2);g.text(x+w/2,154,name(s),'ink',12)});g.text(24,172,'one random member','teal',12,'start');g.text(180,172,'union of two','purple',12,'start');const e=Object.values(D).reduce((s,p)=>s-p*Math.log(p),0),best=Math.max(...[0,1,2].map(i=>F.filter(s=>s>>i&1).length/n));out('Surprise of one member: '+Math.log(n).toFixed(3)+'. Surprise of the union: '+e.toFixed(3)+', which is smaller. The most frequent element is in '+Math.round(best*100)+' percent of the sets.')};
 t.pick('Family',Object.keys(Q),v=>{k=v;go()}).value=k;out=t.say();go();
});
widget('crossover','One element before and after joining',t=>{
 const c=t.canvas(182);let p=.2,out;const go=()=>{const g=c.clear(),X=u=>24+272*u,Y=v=>140-160*v,U=u=>H(2*u-u*u);g.line(X(0),140,X(1),140,'ink',1.4);g.path(plot(H,0,1,X,Y),'teal',3);g.path(plot(U,0,1,X,Y),'purple',3);g.line(X(1-phi),140,X(1-phi),14,'gold',2,'5 4');g.text(X(1-phi),154,'0.382','gold',12);g.circle(X(p),Y(H(p)),6,'teal');g.circle(X(p),Y(U(p)),6,'purple');g.text(200,171,'green: one set, purple: union','muted',12);out('The element is present with chance '+p.toFixed(2)+', in the union with '+(2*p-p*p).toFixed(3)+'. Surprise '+H(p).toFixed(3)+' becomes '+U(p).toFixed(3)+'. '+(p<1-phi?'It goes up: this is what contradicts Gilmer’s remark.':'It does not go up any more: here the method stops.'))};
 t.slider('Chance p of being present',.02,.98,p,v=>{p=+v;go()},.02);out=t.say();go();
});
widget('record','The records',t=>{
 const L=[['before 2022','no constant',0,'shrinks with the family'],['Gilmer, Nov 2022','0.01',.01,'the first constant'],['this paper and others','0.38197',.38197,'(3 − √5)/2'],['Sawin’s idea, worked out','0.38234',.38234,'a tiny step more'],['the conjecture','0.5',.5,'still open']];const c=t.canvas(190);let i=2,out;const go=()=>{const g=c.clear();L.forEach(([a,b,v],j)=>{const y=12+j*35;g.text(8,y,a,j===i?'ink':'muted',12,'start');g.rect(8,y+8,Math.max(2,v*520),12,j===4?'gold':j===i?'teal':'mint','none',2);g.text(14+v*520,y+14,b,j===i?'teal':'muted',11.5,'start')});out(L[i][0]+': '+L[i][1]+', '+L[i][3]+'.')};
 t.slider('Step',1,5,3,v=>{i=v-1;go()});out=t.say();go();
});
widget('cones','Why points close together are enough',t=>{
 const c=t.canvas(178);let n=6,out;const go=()=>{const g=c.clear(),a=.68,b=.70,X=u=>20+280*(u-a)/(b-a),Y=v=>150-v*620,h=(b-a)/n;let ok=true;for(let i=0;i<n;i++){const u=a+i*h,v=a+(i+1)*h,A=Lx(u),B=Lx(v),m=(u+v)/2+(A-B)/2/15.5,z=A-15.5*(m-u);g.poly([[X(u),Y(A)],[X(m),Y(z)],[X(v),Y(B)]],'mint','none',0);g.line(X(u),Y(A),X(m),Y(z),z>0?'teal':'red',2);g.line(X(m),Y(z),X(v),Y(B),z>0?'teal':'red',2);if(z<=0)ok=false}g.line(20,Y(0),300,Y(0),'ink',2);g.path(plot(Lx,a,b,X,Y),'gold',3);for(let i=0;i<=n;i++)g.circle(X(a+i*h),Y(Lx(a+i*h)),4,'ink');out('Steps of '+h.toFixed(4)+'. From each computed point the curve can fall at most with steepness 15.5. '+(ok?'Even in the worst case it stays above 0. The paper uses steps of 0.005.':'The points are too far apart: in the worst case the curve could dip below 0 between them.'))};
 t.slider('Number of steps',1,12,n,v=>{n=v;go()});out=t.say();go();
});
widget('falling','From where on does the lower curve fall?',t=>{
 const c=t.canvas(176);let x=5/7,out;const L=u=>(1-1/(2*u))*Math.log(1/(1-u)),Rr=u=>Math.log(1/u);const go=()=>{const g=c.clear(),X=u=>24+272*(u-.5)/.48,Y=v=>140-Math.min(1.05,v)*120;g.line(24,140,300,140,'ink',1.4);g.path(plot(u=>Math.min(1.05,L(u)),.5,.98,X,Y),'teal',3);g.path(plot(Rr,.5,.98,X,Y),'purple',3);g.line(X(5/7),140,X(5/7),12,'gold',2,'5 4');g.text(X(5/7),156,'5/7','gold',12);g.circle(X(x),Y(L(x)),6,'teal');g.circle(X(x),Y(Rr(x)),6,'purple');out('x = '+x.toFixed(3)+': left side (green) '+L(x).toFixed(3)+', right side (purple) '+Rr(x).toFixed(3)+'. '+(L(x)>=Rr(x)?'The left side is larger, so the curve x·H(x) falls here.':'The right side is larger, so x·H(x) still rises here.'))};
 t.slider('x',.52,.97,.71,v=>{x=+v;go()},.01);out=t.say();x=5/7;go();
});
widget('nearone','The last stretch before 1',t=>{
 const c=t.canvas(180);let e=2,out;const q=5**.5,A=x=>((q-2)+(1-phi)*x)*Math.log(1/x),B=x=>(1-x)*(1-phi*(1-x)*(2-x))+phi*(2-x)*Math.log(2-x);const go=()=>{const g=c.clear(),x=Math.pow(10,-e),X=k=>30+(k-1.7)/(7-1.7)*266,Y=v=>150-v*32;g.line(30,150,300,150,'ink',1.4);g.path(plot(k=>A(Math.pow(10,-k)),1.7,7,X,Y,60),'teal',3.2);g.path(plot(k=>B(Math.pow(10,-k)),1.7,7,X,Y,60),'purple',3.2);g.circle(X(e),Y(A(x)),6,'teal');g.circle(X(e),Y(B(x)),6,'purple');g.text(X(1.7),166,'ε = 0.02','muted',11,'start');g.text(X(7),166,'ε = 0.0000001','muted',11,'end');out('ε = '+(+x.toPrecision(2))+': left side '+A(x).toFixed(3)+', right side '+B(x).toFixed(3)+'. The closer we come to 1, the larger the left side becomes. The right side stays below 0.857.')};
 t.slider('Zoom towards 1',1.7,7,e,v=>{e=+v;go()},.1);out=t.say();go();
});
}
lesson({scene:'union',frames:[0,4,8,10],title:'What joining does to rare elements',question:'An element is missing from a random set with chance 0.9. How often is it missing from the union of two?',options:['0.81 of the time','0.9 of the time','0.45 of the time'],correct:0,link:'0.9 · 0.9 = 0.81. This is closer to a fair coin, so the union is more surprising.',next:['coin','golden','family']});
})();
