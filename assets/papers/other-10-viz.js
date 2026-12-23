// Pictures for the Other-10 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W,PI=Math.PI;
const ok=p=>{const n=p.length,q=[];p.forEach((v,i)=>q[v]=i);for(const s of [1,2]){const A=[];for(let a=s;a<n;a+=2)A.push([Math.min(q[a],q[a+1]),Math.max(q[a],q[a+1])]);for(const [a,b] of A)for(const [c,d] of A)if(a<c&&c<b&&b<d)return false}return true};
const all=n=>{let F=[[1]];for(let m=2;m<=n;m++)F=F.flatMap(f=>{const o=[];for(let i=0;i<m;i++){const g=[...f.slice(0,i),m,...f.slice(i)];if(ok(g))o.push(g)}return o});return F.sort((a,b)=>a.join()<b.join()?-1:1)};
const T={};const get=n=>T[n]||(T[n]=all(n));
const comp=p=>p.map(x=>p.length+1-x),rev=p=>[...p].reverse(),same=(a,b)=>a.join()===b.join();
// a pile: levels from top to bottom, half width w, gap h
function pile(g,p,x,y,w,h,o={}){const n=p.length,q=[];p.forEach((v,i)=>q[v]=i);
 for(let a=1;a<n;a++){const u=q[a],v=q[a+1],s=a%2?1:-1,A=y+u*h,B=y+v*h,r=Math.abs(A-B)/2,rx=Math.min(o.max||60,r*(o.k||1));g.path('M'+(x+s*w)+' '+Math.min(A,B)+' A'+rx+' '+r+' 0 0 '+(s>0?1:0)+' '+(x+s*w)+' '+Math.max(A,B),o.bad&&o.bad.includes(a)?'red':'gold',3,'none')}
 p.forEach((v,i)=>{g.line(x-w,y+i*h,x+w,y+i*h,v===1?'teal':v===n&&o.last?'purple':'ink',v===1||(v===n&&o.last)?5:4);if(o.num!==false)g.text(x-(o.num||0),y+i*h-8,v,'ink',o.size||12)})}
widget('fold','All foldings of a short strip',t=>{
 const c=t.canvas(176);let n=4,k=0,out;const go=()=>{const g=c.clear(),F=get(n);k=Math.min(k,F.length-1);const p=F[k],h=Math.min(30,130/n);pile(g,p,160,30,34,h);out('Number '+(k+1)+' of '+F.length+': '+p.join(', ')+' from top to bottom.'+(n>1&&same(rev(comp(p)),p)?' This pile is symmetric.':''))};
 t.slider('Stamps',2,6,4,v=>{n=v;k=0;go()});const r=t.row();t.button('Previous',()=>{k=(k+get(n).length-1)%get(n).length;go()},r);t.button('Next',()=>{k=(k+1)%get(n).length;go()},r);out=t.say();go();
});
steps('cross','An impossible order',['The four stamps should lie in the order 1, 3, 2, 4. The fold between 1 and 2 is on the right.','The fold between 2 and 3 is on the left. No problem.','The fold between 3 and 4 is on the right again. It starts inside the first arc and ends outside, so it must cut it.'],(i,g)=>{
 const p=[1,3,2,4],y=k=>30+k*36;p.forEach((v,k)=>{g.line(120,y(k),200,y(k),'ink',4);g.text(160,y(k)-9,v,'ink',14)});g.path('M200 30 A40 36 0 0 1 200 102',i===2?'red':'gold',3.4,'none');if(i>=1)g.path('M120 66 A22 18 0 0 0 120 102','gold',3.4,'none');if(i===2){g.path('M200 66 A40 36 0 0 1 200 138','red',3.4,'none');g.circle(235,84,9,'none','red',2.4)}
},160);
steps('rotate','Move the top stamp down',['A folding of four stamps, on a ring and as a pile.','The top stamp goes to the bottom. On the ring only the starting point moves.','Once more.','And once more. After the next move the first pile is back.'],(i,g)=>{
 let p=[1,2,4,3];for(let j=0;j<i;j++)p=[...p.slice(1),p[0]];pile(g,p,226,38,26,32);const base=[1,2,4,3],P=base.map((v,j)=>{const a=-PI/2+j*PI/2;return [82+46*Math.cos(a),86+46*Math.sin(a)]});const at=v=>P[base.indexOf(v)];g.circle(82,86,46,'none','line',2);[[1,2],[3,4]].forEach(([a,b])=>g.line(...at(a),...at(b),'gold',3));g.line(...at(2),...at(3),'purple',3,'5 4');P.forEach((q,j)=>g.node(...q,base[j],'teal',13));const a=-PI/2+i*PI/2;g.arrow(82+74*Math.cos(a-.35),86+74*Math.sin(a-.35),82+60*Math.cos(a),86+60*Math.sin(a),'red',2.4);
},172);
widget('grow','Grow a folding',t=>{
 const c=t.canvas(190);let p=[1],out,row;const opts=()=>{const n=p.length+1,o=[];for(let i=1;i<=p.length;i++){const q=[...p.slice(0,i),n,...p.slice(i)];if(ok(q))o.push(i)}return o};
 const go=()=>{const g=c.clear(),h=Math.min(28,150/p.length);pile(g,p,160,28,34,h,{last:1});const o=opts();row.textContent='';o.forEach(i=>t.button('Below stamp '+p[i-1],()=>{p=[...p.slice(0,i),p.length+1,...p.slice(i)];go()},row));out(p.length+(p.length===1?' stamp: ':' stamps: ')+p.join(', ')+'. The next stamp has '+o.length+' possible place'+(o.length===1?'':'s')+'.'+(p.length>=9?' That is a tall pile!':''));if(p.length>=9)row.textContent=''};
 row=t.row();t.button('Start again',()=>{p=[1];go()},t.row());out=t.say();go();
});
steps('turn','Four readings of one pile',['A folding of four stamps.','Turn the pile over: the order is read backwards.','Start at the other end of the strip: 1 becomes 4, 2 becomes 3.','Do both. Together this shape has four number orders.','This pile is symmetric: doing both changes nothing. Its shape has only two orders.'],(i,g)=>{
 const p=[1,2,4,3];if(i===4){const q=[1,2,3,4];[q,rev(q)].forEach((x,j)=>{pile(g,x,90+j*140,34,24,32);g.text(90+j*140,166,x.join(' '),'muted',12)});return}
 [p,rev(p),comp(p),rev(comp(p))].slice(0,i+1).forEach((x,j)=>{pile(g,x,42+j*79,40,14,30,{max:22,size:11});g.text(42+j*79,164,x.join(' '),j===i?'teal':'muted',12)});
},174);
function river(g,p,o={}){const n=p.length,q=[],X=i=>52+(216/(Math.max(1,n-1)))*i,Y=92;p.forEach((v,i)=>q[v]=i);if(n===1)q[1]=0;g.line(14,Y,306,Y,'muted',5);
 const m=o.m||n;const x0=X(q[1]);g.path('M14 150 C'+(x0-10)+' 150 '+x0+' 130 '+x0+' '+Y,'blue',4,'none');
 for(let a=1;a<Math.min(n,m);a++){const u=X(q[a]),v=X(q[a+1]),r=Math.abs(u-v)/2,up=a%2;g.path('M'+Math.min(u,v)+' '+Y+' A'+r+' '+Math.min(70,r)+' 0 0 '+(up?1:0)+' '+Math.max(u,v)+' '+Y,'blue',4,'none')}
 if(m>=n){const x=X(q[n]),s=n%2?-1:1;g.path('M'+x+' '+Y+' C'+x+' '+(Y+s*40)+' '+(x+12)+' '+(Y+s*62)+' 306 '+(Y+s*62),'blue',4,'none')}
 p.forEach((v,i)=>{if(v<=m)g.node(X(i),Y,v,'gold',10)})}
const out2=(p,v)=>{const n=p.length,q=[];p.forEach((x,i)=>q[x]=i);for(let a=v===1?2:(n%2?1:2);a<n;a+=2)if(a!==v&&a+1!==v&&Math.min(q[a],q[a+1])<q[v]&&q[v]<Math.max(q[a],q[a+1]))return false;return true};
const rivers=n=>get(n).filter(p=>out2(p,1)&&out2(p,n)&&(n%2||n<2||p.indexOf(1)<p.indexOf(n)));
widget('river','Rivers with a few bridges',t=>{
 const c=t.canvas(180);let n=5,k=0,out;const go=()=>{const g=c.clear(),R=rivers(n);k=(k+R.length)%R.length;river(g,R[k]);out('River '+(k+1)+' of '+R.length+' with '+n+' bridges. Along the road: '+R[k].join(', ')+'.')};
 t.slider('Bridges',2,7,5,v=>{n=v;k=0;go()});const r=t.row();t.button('Previous',()=>{k--;go()},r);t.button('Next',()=>{k++;go()},r);out=t.say();go();
});
scene('maze','The thread of the Cretan maze',9,(i,g)=>{
 const L=[0,3,2,1,4,7,6,5,8],c=[160,92],r=l=>86-l*10;for(let l=1;l<8;l++)g.circle(...c,r(l),'none','line',1);g.line(160,92,160,184,'line',1.4);
 const m=Math.min(i,8);let d='M160 186',side=1;const e=.13,P=(rad,s)=>[c[0]+s*rad*Math.sin(e*40/Math.max(18,rad)),c[1]+rad*Math.cos(e*40/Math.max(18,rad))];
 for(let j=1;j<=m;j++){const R=r(L[j]);if(L[j]===8){const q=P(12,side);d+=' L'+q+' L'+c;break}const a=P(R,side),b=P(R,-side);d+=' L'+a+' A'+R+' '+R+' 0 1 '+(side>0?0:1)+' '+b;side=-side}
 g.path(d,'red',4,'none');if(i>=8)g.circle(...c,5,'teal');g.text(262,20,'rings','muted',11,'start');g.text(262,40,L.slice(1,Math.min(m,4)+1).join(' '),'ink',12,'start');if(m>4)g.text(262,58,L.slice(5,m+1).join(' '),'ink',12,'start');
 return i===0?'Seven rings around the centre. The entrance is below.':i<8?'Ring '+L[i]+', '+(i%2?'one way':'the other way')+' around.':i===8?'The thread has reached the centre, place 8.':'Order 3, 2, 1, 4, 7, 6, 5, 8. There was never a choice.';
},192);
const R=[1,1,2,4,10,24,66,174,504,1406,4210,12198,37378,111278,346846,1053874,3328188,10274466,32786630,102511418,329903058,1042277722,3377919260,10765024432,35095839848,112670468128,369192702554,1192724674590,3925446804750,12750985286162,42126805350798,137494070309894,455792943581400,1493892615824866,4967158911871358,16341143303881194,54480174340453578,179830726231355326,600994488311709056,1989761816656666392,6664356253639465480,22124273546267785420,74248957195109578520,247100408917982623532,830776205506531894760];
widget('speed','From n to n + 1 stamps',t=>{
 const c=t.canvas(178);let n=20,out;const X=m=>34+6*m,Y=v=>158-(v-2)*88;const go=()=>{const g=c.clear();g.line(34,158,310,158,'ink',1.4);[2,2.5,3,3.5].forEach(v=>{g.line(30,Y(v),34,Y(v),'ink',1.2);g.text(27,Y(v),v,'muted',11,'end')});g.line(34,Y(3.501837),310,Y(3.501837),'red',2,'6 4');for(let m=3;m<45;m++)g.circle(X(m),Y(R[m]/R[m-1]),m===n?6:2.8,m===n?'gold':'teal');let d='';for(let m=6;m<=45;m++)d+=(d?'L':'M')+X(m)+' '+Y(R[m-1]**(1/m));g.path(d,'purple',2.4);out('r('+(n+1)+') / r('+n+') = '+(R[n]/R[n-1]).toFixed(4)+' (gold dot). The purple curve is the nth root, '+(R[n-1]**(1/n)).toFixed(4)+'. It can never pass the limit, drawn in red.')};
 t.slider('Stamps',6,44,20,v=>{n=v;go()});out=t.say();go();
});
lesson({scene:'maze',frames:[0,3,6,9],title:'A maze is a river',question:'In which order does the thread visit the rings?',options:['3, 2, 1, 4, 7, 6, 5, 8','1, 2, 3, 4, 5, 6, 7, 8','8, 7, 6, 5, 4, 3, 2, 1'],correct:0,link:'Neighbours are always one odd and one even number, and the thread never crosses itself.',next:['river','fold','speed']});
})();
