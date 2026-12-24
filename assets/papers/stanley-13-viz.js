// Pictures for the Stanley-13 explanation. The table was computed by research/tools/originals/checks/stanley_13.py.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const K={"2":{"11":[[0,1,1]],"2":[[0,0,1]]},"11":{"11":[[1,0,1]],"2":[[0,0,1]]},"3":{"111":[[0,3,1]],"21":[[0,1,1],[0,2,1]],"3":[[0,0,1]]},"21":{"111":[[1,1,1]],"21":[[0,1,1],[1,0,1]],"3":[[0,0,1]]},"111":{"111":[[3,0,1]],"21":[[1,0,1],[2,0,1]],"3":[[0,0,1]]},"4":{"1111":[[0,6,1]],"211":[[0,3,1],[0,4,1],[0,5,1]],"22":[[0,2,1],[0,4,1]],"31":[[0,1,1],[0,2,1],[0,3,1]],"4":[[0,0,1]]},"31":{"1111":[[1,3,1]],"211":[[0,3,1],[1,1,1],[1,2,1]],"31":[[0,1,1],[0,2,1],[1,0,1]],"22":[[0,2,1],[1,1,1]],"4":[[0,0,1]]},"22":{"1111":[[2,2,1]],"211":[[1,1,1],[1,2,1],[2,1,1]],"31":[[0,1,1],[1,0,1],[1,1,1]],"22":[[0,2,1],[2,0,1]],"4":[[0,0,1]]},"211":{"1111":[[3,1,1]],"211":[[1,1,1],[2,1,1],[3,0,1]],"22":[[1,1,1],[2,0,1]],"31":[[0,1,1],[1,0,1],[2,0,1]],"4":[[0,0,1]]},"1111":{"1111":[[6,0,1]],"211":[[3,0,1],[4,0,1],[5,0,1]],"22":[[2,0,1],[4,0,1]],"31":[[1,0,1],[2,0,1],[3,0,1]],"4":[[0,0,1]]}};
const F={2:1,11:1,3:1,21:2,111:1,4:1,31:3,22:2,211:3,1111:1},cells=m=>[...m].flatMap((r,i)=>[...Array(+r)].map((_,j)=>[i,j])),col=['teal','purple','gold','blue','red'];
const shape=(g,m,x,y,s,f)=>cells(m).forEach(([i,j],k)=>g.cell(x+j*s,y+i*s,s-2,s-2,'',f?f(i,j,k):'teal'));
steps('triangle','Derivatives of an area',['The determinant for the shape with three boxes is twice the area of a triangle.','Differentiate once. By x we get differences of y-coordinates, by y differences of x-coordinates. Two of each kind are independent.','Differentiate again. Only constants are left. Together there are 1 + 2 + 2 + 1 = 6 = 3! independent polynomials.'],(i,g)=>{
 g.poly([[26,120],[96,104],[58,34]],'mint','teal',2.5);[[26,120,'P₁'],[96,104,'P₂'],[58,34,'P₃']].forEach(([x,y,s],k)=>{g.circle(x,y,4,'ink');g.text(x+(k===0?-8:k===1?14:0),y+(k===2?-12:12),s,'ink',13)});
 g.cell(180,8,72,28,'Δ₂₁','ink','white',14);if(i>0){g.arrow(200,40,164,66,'muted',1.8);g.arrow(232,40,268,66,'muted',1.8);g.cell(120,70,42,28,'y₂−y₃','teal','white',11);g.cell(166,70,42,28,'y₃−y₁','teal','white',11);g.cell(224,70,42,28,'x₃−x₂','purple','white',11);g.cell(270,70,42,28,'x₁−x₃','purple','white',11);g.text(178,54,'∂x','muted',12,'end');g.text(256,54,'∂y','muted',12,'start')}
 if(i>1){g.arrow(164,102,200,128,'muted',1.8);g.arrow(268,102,232,128,'muted',1.8);g.cell(180,132,72,28,'1','gold','white',15)}
},168);
widget('grid','Derivatives by degree and symmetry',t=>{
 const c=t.canvas(176);let m='21',l='all',out,sel;const name=k=>k==='all'?'all together':'type '+k;
 const go=()=>{const g=c.clear(),T=K[m];const A={};let R=0,S=0;Object.keys(T).forEach(k=>T[k].forEach(([r,s,v])=>{R=Math.max(R,r);S=Math.max(S,s);if(l==='all'||l===k){const q=r+','+s;A[q]=(A[q]||0)+v*(l==='all'?F[k]:1)}}));const w=Math.min(34,200/(S+1),140/(R+1)),x0=110;
  for(let r=0;r<=R;r++)for(let s=0;s<=S;s++){const v=A[r+','+s];g.cell(x0+s*w,18+r*w,w-2,w-2,v||'',v?(l==='all'?'teal':'purple'):'mist',v?'white':'muted',Math.min(15,w*.55))}
  g.text(x0,9,'degree in y →','muted',12,'start');g.text(x0-8,18+w/2,'0','muted',12,'end');g.text(x0-8,18+R*w+w/2,'↓ '+R+' in x','muted',12,'end');shape(g,m,14,30,17);
  const sum=Object.values(A).reduce((a,b)=>a+b,0),pow=(b,e)=>e?b+(e>1?'⁰¹²³⁴⁵⁶'[e]:''):'';out(l==='all'?'Dimensions for the shape '+m+'. The sum is '+sum+' = '+[...m].reduce((a,b)=>a+ +b,0)+'!.':'Pieces of type '+l+': '+T[l].map(([r,s,v])=>(v>1?v:'')+((pow('q',s)+pow('t',r))||(v>1?'':'1'))).join(' + ')+'. This is the Macdonald number for λ = '+l+' and μ = '+m+'.')};
 const fill=()=>{sel.replaceChildren(...['all',...Object.keys(K[m]).sort((a,b)=>b.localeCompare(a))].map(k=>{const o=document.createElement('option');o.value=k;o.textContent=name(k);return o}));l='all';sel.value='all'};
 t.pick('Shape μ',Object.keys(K),v=>{m=v;fill();go()}).value='21';sel=t.pick('Show',['all'],v=>{l=v;go()});out=t.say();fill();go();
});
widget('collide','A shape made of points',t=>{
 const c=t.canvas(176);let m='321',e=70,out;const a=[0,.9,2.1,2.9],b=[0,1.15,1.95,3.1];
 const go=()=>{const g=c.clear();g.line(120,160,312,160,'line',1.5);g.line(130,8,130,170,'line',1.5);shape(g,m,14,40,22,(i,j)=>['teal','purple','gold','blue'][i]);
  cells(m).forEach(([i,j])=>g.circle(130+b[j]*e*.75,160-a[i]*e*.62,6,['teal','purple','gold','blue'][i]));const n=cells(m).length,f=[...Array(n)].reduce((p,_,k)=>p*(k+1),1);
  out(e>0?n+' different points. The pairing has the rank '+n+'! = '+f+'.':'All points have met at the origin. The rank is the dimension of D for the shape '+m+'. The theorem says that it is still '+f+'.')};
 t.pick('Shape',['21','22','31','321','211'],v=>{m=v;go()}).value=m;t.slider('Size ε',0,70,e,v=>{e=v;go()});out=t.say();go();
});
widget('two','Two points and their direction',t=>{
 const c=t.canvas(176);let d=60,a=30,out;const go=()=>{const g=c.clear(),r=a*Math.PI/180,x=Math.cos(r),y=-Math.sin(r);g.line(160-150*x,88-150*y,160+150*x,88+150*y,'gold',2.5);
  if(d>0){g.node(160-d*x,88-d*y,'','teal',8);g.node(160+d*x,88+d*y,'','purple',8);out('Two different points. The line through them has the angle '+a+'°.')}else{g.node(160,88,'','ink',10);g.arrow(160,88,160+44*x,88+44*y,'red',3);out('The points have met. The ideal still knows the direction '+a+'°. So one place gives a whole circle of different collisions.')}};
 t.slider('Distance',0,70,d,v=>{d=v;go()},5);t.slider('Angle',0,175,a,v=>{a=v;go()},5);out=t.say();go();
});
steps('bridge','Over the bridge',['We know the theorem for n − 1 points: X with n − 1 points is Gorenstein.','The bridge: pairs of a collision of n points and a smaller one of n − 1 points inside. It is smooth.','Lift the property to the ordered version of the bridge.','Push it down to n points. Here one needs small fibres and independent y-coordinates.'],(i,g)=>{
 const N=(x,y,s,on,c)=>g.cell(x,y,84,34,s,on?c:'mist',on?'white':'muted',14);N(12,110,'Xₙ₋₁',1,'teal');N(118,36,'Xₙ₋₁,ₙ',i>1,'teal');N(224,110,'Xₙ',i>2,'gold');N(118,130,'Hₙ₋₁,ₙ',i>0,'purple');
 if(i>0)g.arrow(160,74,160,126,i>1?'purple':'line',2.2);if(i>1)g.arrow(66,106,126,74,'teal',2.6);if(i>2)g.arrow(194,74,256,106,'gold',2.6);g.text(160,16,i>2?'n − 1  →  n':'','ink',14);
},172);
widget('corners','Corners and boxes',t=>{
 const c=t.canvas(160);let s=3,out;const go=()=>{const g=c.clear(),w=Math.min(30,140/s);for(let i=0;i<s;i++)for(let j=0;j<s-i;j++)g.cell(160-s*w/2+j*w,10+i*w,w-2,w-2,'',j===s-i-1?'gold':'teal');out(s+' corners need at least '+Array.from({length:s},(_,k)=>k+1).join(' + ')+' = '+s*(s+1)/2+' boxes. So the dimension of the choices is d = '+(s-1)+' only if at least '+s*(s+1)/2+' points have met.')};
 t.slider('Corners',1,7,s,v=>{s=v;go()});out=t.say();go();
});
widget('sit','A polygraph',t=>{
 const c=t.canvas(176);let n=3,f=[0,2],out,row;const P=[[70,120],[160,44],[250,116],[166,140]];
 const go=()=>{const g=c.clear();P.slice(0,n).forEach(([x,y],j)=>{g.node(x,y,'P'+'₁₂₃₄'[j],'mist',19,'ink')});const at={};f.forEach((j,i)=>{at[j]=(at[j]||0)+1;const [x,y]=P[j],k=at[j]-1;g.node(x+27*Math.cos(k*1.15-1),y+27*Math.sin(k*1.15-1),'Q'+'₁₂₃₄'[i],col[i],12,'white')});
  out('n = '+n+' points P and l = '+f.length+' points Q. This is the piece f = ('+f.map(j=>j+1).join(', ')+'), one of '+n+' to the power '+f.length+' = '+n**f.length+' pieces.')};
 const buttons=()=>{row.replaceChildren();f.forEach((_,i)=>t.button('Move Q'+'₁₂₃₄'[i],()=>{f[i]=(f[i]+1)%n;go()},row))};
 t.slider('Points P',2,4,n,v=>{n=v;f=f.map(j=>j%n);go()});t.slider('Points Q',1,4,f.length,v=>{f=Array.from({length:v},(_,i)=>f[i]??0);buttons();go()});row=t.row();buttons();out=t.say();go();
});
steps('stages','The three stages',['Two smaller cases are known: one point P less, or one point Q less.','First stage: the part Y with P₁ on the line x = 0 and used by no Q. This is the case n − 1 with a free variable.','Middle stage: allow Qₗ to sit on P₁, then Qₗ₋₁, and so on. Each step uses the case l − 1.','Last stage: let P₁ leave the line x = 0. Each function is split into digits with x₁ as the base.'],(i,g)=>{
 const N=(x,y,w,s,on,c)=>g.cell(x,y,w,30,s,on?c:'mist',on?'white':'muted',13);N(8,18,92,'Z(n−1, l)',1,'teal');N(8,126,92,'Z(n, l−1)',1,'purple');N(130,18,56,'Yₗ',i>0,'teal');N(130,72,56,'Yₗ₋₁',i>1,'purple');N(130,126,56,'Y₀',i>1,'purple');N(222,126,90,'Z(n, l)',i>2,'gold');
 if(i>0)g.arrow(102,33,127,33,'teal',2.4);if(i>1){g.arrow(158,50,158,69,'purple',2.4);g.arrow(158,104,158,123,'purple',2.4);g.arrow(102,132,127,94,'purple',2)}if(i>2)g.arrow(188,141,219,141,'gold',2.6);
},166);
{ // ---- second pass ----
const mv=x=>(''+x).replace('-','−'),fact=n=>n<2?1:n*fact(n-1),sup=n=>n>1?[...''+n].map(d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join(''):'',lab=(i,j)=>((i?'x'+sup(i):'')+(j?'y'+sup(j):''))||'1';
const boxes=m=>m.flatMap((r,i)=>Array.from({length:r},(_,j)=>[i,j])),det=A=>{A=A.map(r=>r.slice());let d=1;const n=A.length;for(let c=0;c<n;c++){let p=c;for(let r=c+1;r<n;r++)if(Math.abs(A[r][c])>Math.abs(A[p][c]))p=r;if(Math.abs(A[p][c])<1e-12)return 0;if(p!==c){[A[p],A[c]]=[A[c],A[p]];d=-d}d*=A[c][c];for(let r=c+1;r<n;r++){const f=A[r][c]/A[c][c];for(let q=c;q<n;q++)A[r][q]-=f*A[c][q]}}return d};
widget('deter','From a shape to a determinant',t=>{
 const c=t.canvas(170);let m=[2,1],P=[[0,0],[2,1],[1,2],[2,3]],out;const go=()=>{const g=c.clear(),B=boxes(m),n=B.length,w=Math.min(44,190/n);B.forEach(([i,j])=>g.cell(10+j*40,130-(i+1)*38,37,35,lab(i,j),'teal','white',14));g.text(52,152,'the shape','muted',12);B.forEach(([i,j],k)=>g.text(120+k*w+w/2,16,lab(i,j),'teal',14));const T=P.slice(0,n).map(p=>B.map(([i,j])=>p[0]**i*p[1]**j));T.forEach((r,a)=>r.forEach((v,k)=>g.cell(120+k*w,28+a*30,w-3,27,v,'mist','ink',14)));const d=Math.round(det(T));g.text(120+n*w/2,28+n*30+16,'determinant '+mv(d),d?'purple':'red',15,'middle',700);out('Points: '+P.slice(0,n).map(p=>'('+p+')').join(' ')+'. Each row belongs to a point, each column to a box. '+(d?'':'The determinant is 0 here, for example because two points coincide.'))};
 const s=t.pick('Shape',[['2,1','2, 1'],['3','3'],['1,1,1','1, 1, 1'],['2,2','2, 2'],['3,1','3, 1']],v=>{m=v.split(',').map(Number);go()});const r=t.row();t.button('Other points',()=>{P=P.map(()=>[0,0].map(()=>Math.floor(Math.random()*4)));go()},r);t.button('Let two points meet',()=>{P[1]=P[0].slice();go()},r);out=t.say();go();
});
const spaceDim=B=>{ // number of independent derivatives of the determinant, sorted by degree
 const n=B.length,key=e=>e.join(''),P={};const perm=(a,l,s)=>{if(!l.length){const e=Array(2*n).fill(0);a.forEach((b,p)=>{e[2*p]=B[b][0];e[2*p+1]=B[b][1]});P[key(e)]=(P[key(e)]||0)+s;return}l.forEach((v,i)=>perm([...a,v],l.filter((_,q)=>q!==i),i%2?-s:s))};perm([],B.map((_,i)=>i),1);
 const D=(p,v)=>{const o={};for(const k in p){const e=+k[v];if(e)o[k.slice(0,v)+(e-1)+k.slice(v+1)]=p[k]*e}return o};const red=L=>{const R=[];L.forEach(p=>{p={...p};for(const q of R){const c=p[q.k];if(c){for(const k in q.p){p[k]=(p[k]||0)-c*q.p[k];if(Math.abs(p[k])<1e-9)delete p[k]}}}const k=Object.keys(p)[0];if(k){const c=p[k];for(const z in p)p[z]/=c;R.push({k,p})}});return R.map(r=>r.p)};
 let L=[P],out=[];while(L.length){out.push(L.length);const N=[];L.forEach(p=>{for(let v=0;v<2*n;v++){const q=D(p,v);if(Object.keys(q).length)N.push(q)}});L=red(N)}return out};
widget('count','Count the derivatives',t=>{
 const c=t.canvas(176);let k='2,1',out;const go=()=>{const g=c.clear(),m=k.split(',').map(Number),R=spaceDim(boxes(m)),n=boxes(m).length,tot=R.reduce((a,b)=>a+b,0),mx=Math.max(...R),w=Math.min(46,220/R.length);boxes(m).forEach(([i,j])=>g.rect(8+j*20,130-(i+1)*20,18,18,'teal','none',2));g.line(86,136,314,136,'line',1.5);R.forEach((v,i)=>{const h=v/mx*96;g.rect(90+i*w,136-h,w-4,h,'purple','none',2);g.text(90+i*w+w/2-2,126-h,v,'ink',14);g.text(90+i*w+w/2-2,148,i,'muted',11)});g.text(200,166,'how often differentiated','muted',11);out(R.join(' + ')+' = '+tot+' = '+n+'!. Calculated on the spot by differentiating the determinant.')};
 t.pick('Shape',['2','2,1','3','1,1,1','4','3,1','2,2','2,1,1','1,1,1,1'].map(s=>[s,s.replace(/,/g,', ')]),v=>{k=v;go()}).value=k;out=t.say();go();
});
steps('rankdrop','A rank can fall in the limit',['Two arrows in the plane. They are independent: together they reach every point. Rank 2.','ε gets smaller, and the second arrow turns towards the first. Still rank 2.','ε is very small. The arrows are nearly parallel, but the rank is still 2.','In the limit ε = 0 both point in the same direction. The rank falls to 1. It can never jump up in a limit.'],(i,g)=>{
 const e=[.9,.45,.15,0][i],cx=90,cy=120,u=90;g.arrow(cx,cy,cx+u,cy,'teal',4);g.arrow(cx,cy,cx+u*Math.cos(e),cy-u*Math.sin(e)-(e?0:5),'purple',4);g.text(250,50,'ε = '+['0.9','0.4','0.1','0'][i],'gold',18,'middle',700);g.text(250,96,'rank '+(i<3?2:1),i<3?'teal':'red',24,'middle',700)
},150);
steps('double','Counted twice',['The equation x² = 1 has two solutions: 1 and −1.','x² = 0.25: the solutions move towards each other.','x² = 0.02: they have nearly met.','x² = 0: only one place is left, but it counts twice. In this way the count is always 2.'],(i,g)=>{
 const a=[1,.25,.02,0][i],X=v=>160+v*95,Y=v=>120-v*70;g.line(20,120,300,120,'ink',1.5);let d='';for(let k=0;k<=60;k++){const v=-1.4+2.8*k/60;d+=(k?'L':'M')+X(v).toFixed(1)+' '+Y(v*v-a).toFixed(1)}g.path(d,'teal',2.6);const r=Math.sqrt(a);if(i<3)[-r,r].forEach(v=>g.circle(X(v),120,6,'purple'));else{g.circle(X(0),120,9,'none','purple',2);g.circle(X(0),120,5,'purple');g.text(X(0)+22,136,'× 2','red',16,'middle',700)}
},176);
widget('direction','What an ideal remembers',t=>{
 const c=t.canvas(170);let a=30,b=30,out;const go=()=>{const g=c.clear(),r=a*Math.PI/180,q=b*Math.PI/180;for(let k=-3;k<=3;k++){const nx=-Math.sin(q),ny=Math.cos(q),ox=100+k*16*nx,oy=86-k*16*ny;g.line(ox-90*Math.cos(q),oy+90*Math.sin(q),ox+90*Math.cos(q),oy-90*Math.sin(q),k?'line':'teal',k?1:2.5)}g.arrow(100,86,100+60*Math.cos(r),86-60*Math.sin(r),'red',4);g.circle(100,86,6,'ink');const s=Math.sin(r-q);g.text(256,50,'change along','muted',12);g.text(256,66,'the red arrow','muted',12);g.text(256,98,mv(s.toFixed(2)),Math.abs(s)<.01?'teal':'red',26,'middle',700);out('The lines show a function f that is 0 on the green line. '+(Math.abs(s)<.01?'Along the direction of the collision it does not change at first. So f belongs to the ideal.':'It is 0 at the point, but it changes along the red direction. So f does not belong to the ideal.'))};
 t.slider('Direction of the collision',0,175,a,v=>{a=v;go()},5);t.slider('Direction of the green line',0,175,b,v=>{b=v;go()},5);out=t.say();go();
});
widget('scaling','Stretching the plane',t=>{
 const c=t.canvas(176);let e=0,out;const go=()=>{const g=c.clear(),P=[[.9,.8],[.5,.3],[.2,.75]],f=Math.pow(.5,e),h=Math.pow(.25,e);g.line(20,156,306,156,'line',1.5);g.line(40,8,40,168,'line',1.5);P.forEach((p,k)=>g.circle(40+p[0]*f*250,156-p[1]*h*150,7,['teal','purple','gold'][k]));out(e===0?'Three points in the plane.':e<5?'Both axes are compressed, the vertical one more strongly. The points run towards the corner.':'All three points are practically in the corner, flat along the horizontal axis. The limit is one of the special collisions.')};
 t.slider('Compress',0,6,0,v=>{e=v;go()},.5);out=t.say();go();
});
steps('corner','Taking away a corner box',['The shape 3, 2, 1 has 6 boxes. Which box may be removed so that a shape remains?','Only a box at a corner: nothing may lie to its right or above it.','There are three corners, so three special smaller collisions.','Between them there are mixtures. With 3 corners they form a space of dimension 2.'],(i,g)=>{
 const m=[3,2,1],C=['0,2','1,1','2,0'];boxes(m).forEach(([a,b])=>{const k=C.indexOf(a+','+b);g.rect(20+b*40,140-(a+1)*40,37,37,i>0&&k>=0?'gold':'teal','none',3)});if(i>1){const Q=[[190,130],[300,130],[245,36]];if(i===3)g.poly(Q,'lilac','purple',2);Q.forEach((q,k)=>g.node(...q,k+1,'gold',12))}if(i===3)g.text(245,100,'d = 2','purple',16,'middle',700)
},160);
widget('alt','Alternating polynomials vanish at a collision',t=>{
 const c=t.canvas(170);let d=1,out;const go=()=>{const g=c.clear(),P=[[50,124],[50+d*60,124-d*80],[190,110]],A=((P[1][0]-P[0][0])*(P[2][1]-P[0][1])-(P[2][0]-P[0][0])*(P[1][1]-P[0][1]));g.poly(P,'mint','teal',2);P.forEach((p,k)=>g.node(...p,k+1,k<2?'purple':'teal',11));const v=Math.abs(A)/2/1000;g.rect(230,140-v*30,40,Math.max(1,v*30),'gold','none',2);g.text(250,154,'area','muted',12);g.text(250,130-v*30,v.toFixed(2),'gold',14,'middle',700);out(d?'The points 1 and 2 come closer, and the area becomes smaller. The area divided by their distance has a limit: it remembers the direction.':'The points 1 and 2 have met. The area is 0: every polynomial that changes its sign must be 0 here.')};
 t.slider('Distance of points 1 and 2',0,1,d,v=>{d=v;go()},.05);out=t.say();go();
});
widget('swapq','Two people exchange their places',t=>{
 const c=t.canvas(170);let f=[0,0,2],out;const go=()=>{const g=c.clear(),X=j=>60+j*100;[0,1,2].forEach(j=>{g.rect(X(j)-30,110,60,14,'mist','line',3);g.text(X(j),138,'chair '+(j+1),'muted',12)});const n=[0,0,0];f.forEach((j,i)=>{g.node(X(j)-(f.filter(x=>x===j).length-1)*13+n[j]*26,92,'Q'+'₁₂₃'[i],['teal','purple','gold'][i],13);n[j]++});const same=f[0]===f[1]||f[1]===f[2]||f[0]===f[2];g.text(160,28,same?'p = −p, so p = 0':'p is free here',same?'red':'teal',18,'middle',700);out(same?'Two people sit on the same chair. Exchanging them changes nothing, but the sign of p must change. So p is 0 on this piece.':'Everybody has a chair of his own. There are 3! = 6 such pieces, and exchanging names leads from one to another.')};
 const r=t.row();[0,1,2].forEach(i=>t.button('Move Q'+'₁₂₃'[i],()=>{f[i]=(f[i]+1)%3;go()},r));out=t.say();go();
});
widget('glue','Two functions that agree on the border',t=>{
 const c=t.canvas(170);let a=.5,b=.8,h=0,out;const go=()=>{const g=c.clear(),X=v=>160+v*130,Y=v=>90-v*50,L=v=>a*v+.3,R=v=>b*v+.3+h;g.line(20,90,300,90,'line',1.2);g.line(160,10,160,164,'gold',2.5);let p='',q='';for(let i=0;i<=20;i++){const v=i/20;p+=(i?'L':'M')+X(-v)+' '+Y(L(-v));q+=(i?'L':'M')+X(v)+' '+Y(R(v))}g.path(p,'teal',3);g.path(q,'purple',3);const ok=Math.abs(h)<.01;g.circle(160,Y(L(0)),6,'teal');g.circle(160,Y(R(0)),6,ok?'teal':'red');g.text(70,20,'g on one piece','teal',12);g.text(250,20,'h on the others','purple',12);out(ok?'On the border both have the same value. Together they are one function on the whole space.':'On the border the values differ by '+mv(h.toFixed(1))+'. This pair is not a function on the whole space.')};
 t.slider('Slope of g',-1,1,a,v=>{a=v;go()},.1);t.slider('Slope of h',-1,1,b,v=>{b=v;go()},.1);t.slider('Shift of h',-1,1,0,v=>{h=v;go()},.1);out=t.say();go();
});
steps('codim','A line cannot cover a surface',['A denominator is 0 on a surface: one equation.','The dangerous places satisfy two equations. In space they form only a line.','So on the surface there are places away from the line. There the fraction would have to be finite, but it is not. So there is no denominator.'],(i,g)=>{
 g.poly([[40,130],[200,150],[290,50],[130,30]],'mint','teal',2);if(i>0)g.line(84,82,246,100,'red',4);if(i>1){g.node(150,122,'','gold',8);g.text(168,130,'here','gold',14,'start',700)}g.text(262,150,i?'red: two equations':'one equation',i?'red':'teal',12)
},170);
widget('vander','One row: a basis you can write down',t=>{
 const c=t.canvas(150);let a=[0,0,0,0],n=3,out;const go=()=>{const g=c.clear(),y=i=>'y'+'₁₂₃₄'[i];const tot=fact(n),e=Array.from({length:n},(_,i)=>i-a[i]);for(let i=0;i<n;i++){g.text(40+i*70,18,y(i),'ink',16);for(let k=0;k<=i;k++)g.cell(26+i*70,128-(k+1)*24,28,22,k,a[i]===k?'gold':'mist',a[i]===k?'white':'ink',14)}g.text(160,142,'gold: how often we differentiate','muted',11);const mon=e.map((v,i)=>v?y(i)+sup(v):'').reverse().join('')||'1';out('Largest term of this derivative: '+mon+'. From it you can read off the choice. Number of choices: '+Array.from({length:n},(_,i)=>i+1).join(' · ')+' = '+tot+'.')};
 t.slider('Number of points',2,4,n,v=>{n=v;a=[0,0,0,0];go()});t.button('Next choice',()=>{let i=0;for(;i<n;i++){if(a[i]<i){a[i]++;break}a[i]=0}go()});out=t.say();go();
});
}
lesson({scene:'triangle',frames:[0,1,1,2],title:'Count the derivatives',question:'How many independent derivatives does the determinant of a shape with 4 boxes have?',options:['24','16','It depends on the shape'],correct:0,link:'For every shape with n boxes the number is n!.',next:['grid','collide','stages']});
})();
