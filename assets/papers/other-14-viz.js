// Pictures for the Other-14 explanation.
(()=>{
'use strict';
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
steps('touch','Up, down, up',['A curve f and a straight line L below it.','They touch at b and at a. There the curve bends upwards.','Between them the curve comes back to the line, so it must bend downwards somewhere.','But the parabola g has the same sign as the bend. It opens downwards: it cannot be +, then −, then +.'],(i,g)=>{
 const f=x=>70*((x-.25)**2)*((x-.75)**2)*14,X=u=>36+250*u,Y=(u,v)=>126-28*u-v*1.7;let d='';for(let j=0;j<=80;j++){const u=j/80;d+=(j?'L':'M')+X(u)+' '+Math.max(6,Y(u,f(u)))}
 if(i<3){g.line(X(0),Y(0,0),X(1),Y(1,0),'ink',2);g.path(d,'teal',3.2);if(i>=1)[[.25,'b'],[.75,'a']].forEach(([u,l])=>{g.circle(X(u),Y(u,0),6,'gold');g.text(X(u),Y(u,0)+20,l,'ink',15);g.text(X(u),Y(u,0)-22,'+','teal',20)});if(i===2){g.circle(X(.5),Y(.5,f(.5)),5,'red');g.text(X(.5),Y(.5,f(.5))-14,'−','red',22)}}
 else{g.line(30,96,296,96,'ink',1.6);let p='';for(let j=0;j<=60;j++){const u=j/60;p+=(j?'L':'M')+X(u)+' '+(96-(72-520*(u-.5)**2)*.9)}g.path(p,'purple',3.2);g.text(X(.5),50,'+','teal',22);g.text(X(.02),124,'−','red',22);g.text(X(.98),124,'−','red',22);[[.25,'b'],[.75,'a']].forEach(([u,l])=>{g.circle(X(u),96,5,'gold');g.text(X(u),114,l,'ink',15)})}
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
 const c=t.canvas(160);let n=40,out;const go=()=>{const g=c.clear(),k=Math.round(n*(1-phi)),M=lb(n,Math.floor(n/2));g.line(24,132,300,132,'ink',1.4);for(let j=0;j<=n;j++){const w=276/(n+1),h=112*lb(n,j)/M;g.rect(24+j*w,132-h,Math.max(1.5,w-1),h,j===k?'gold':j===n-k?'purple':'mint','none')}g.text(24+276*(k+.5)/(n+1),148,k,'gold',13);g.text(24+276*(n-k+.5)/(n+1),148,n-k,'purple',13);const v=lb(n,k),e=Math.floor(v);out('Out of '+n+' elements: about '+(10**(v-e)).toFixed(2)+' × 10^'+e+' sets of size '+k+', and exactly as many of size '+(n-k)+'. (The bars show the number of digits.)')};
 t.slider('Elements',8,90,40,v=>{n=v;go()});out=t.say();go();
});
lesson({scene:'union',frames:[0,4,8,10],title:'What joining does to rare elements',question:'An element is missing from a random set with chance 0.9. How often is it missing from the union of two?',options:['0.81 of the time','0.9 of the time','0.45 of the time'],correct:0,link:'0.9 · 0.9 = 0.81. This is closer to a fair coin, so the union is more surprising.',next:['coin','golden','family']});
})();
