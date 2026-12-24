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
lesson({scene:'triangle',frames:[0,1,1,2],title:'Count the derivatives',question:'How many independent derivatives does the determinant of a shape with 4 boxes have?',options:['24','16','It depends on the shape'],correct:0,link:'For every shape with n boxes the number is n!.',next:['grid','collide','stages']});
})();
