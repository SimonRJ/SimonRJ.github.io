// Pictures for the Stanley-02 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W,PI=Math.PI;
const solids={'Octahedron':[1,3,3,1],'Cube':[1,5,5,1],'Square pyramid':[1,2,2,1],'Hexagonal prism':[1,9,9,1],'4-dim. cube':[1,12,14,12,1],'24-cell (4-dim.)':[1,20,30,20,1],'Pyramid over a cube':[1,5,5,5,1],'5-dim. cube':[1,27,42,42,27,1],'6-dim. cube':[1,58,127,132,127,58,1]};
widget('hill','The h-list of a solid',t=>{
 const c=t.canvas(160);let k='Cube',out;const go=()=>{const g=c.clear(),h=solids[k],m=Math.max(...h),b=Math.min(44,280/h.length),x=160-b*h.length/2;h.forEach((v,j)=>{const H=Math.max(2,104*v/m);g.rect(x+j*b+2,134-H,b-4,H,j<=(h.length-1)/2?'teal':'mint','none',3);g.text(x+j*b+b/2,126-H,v,'ink',12);g.text(x+j*b+b/2,148,'h'+'₀₁₂₃₄₅₆'[j],'muted',12)});out(k+': '+h.join(', ')+'. It is the same from both ends and rises to the middle.')};
 t.pick('Solid',Object.keys(solids),v=>{k=v;go()}).value=k;out=t.say();go();
});
steps('square','Four corners, three numbers',['The cone over a triangle, seen from above. Any three corner values fit one linear function.','Over a square, values such as 1, 1, 1, 1 fit a linear function. So do 2, 1, 0, 1: opposite corners have the same sum.','But 1, −1, 1, −1 do not fit. Opposite corners add to 2 and to −2.','Split the square at a middle ray v and give it the value 0. Now the function is linear on each of the four parts. It is the one extra function that we allow.'],(i,g)=>{
 const q=[[100,24],[220,24],[220,136],[100,136]];
 if(!i){const T=[[160,24],[230,136],[90,136]];g.poly(T,'mint','teal',2);[['3',0,-12],['1',14,6],['−2',-16,6]].forEach(([s,a,b],j)=>{g.circle(...T[j],5,'teal');g.text(T[j][0]+a,T[j][1]+b,s,'gold',15)});return}
 g.poly(q,i===2?'rose':'mint','teal',2);const L=i===1?['2','1','0','1']:['1','−1','1','−1'];
 if(i===3){q.forEach(p=>g.line(...p,160,80,'teal',2));g.circle(160,80,5,'purple');g.text(174,80,'0','purple',15)}
 q.forEach((p,j)=>{g.circle(...p,5,'teal');g.text(p[0]+(j===0||j===3?-18:18),p[1],L[j],'gold',15)});
},156);
const dir=a=>[Math.cos(a),Math.sin(a)],det=(u,v)=>u[0]*v[1]-u[1]*v[0];
const corner=(u,a,v,b)=>{const d=det(u,v);return [(a*v[1]-b*u[1])/d,(u[0]*b-v[0]*a)/d]};
function poly(U,l){return U.map((u,i)=>{const j=(i+1)%U.length;return corner(u,l[i],U[j],l[j])})}
const area=V=>V.reduce((s,p,i)=>s+det(p,V[(i+1)%V.length]),0)/2;
widget('polygon','A polygon from its side distances',t=>{
 const c=t.canvas(200);const U=[-18,54,126,198,270].map(a=>dir(a*PI/180)),l=[1,1,1,1,1];let out;
 const go=()=>{const g=c.clear(),V=poly(U,l),S=56,o=[160,100],P=p=>[o[0]+S*p[0],o[1]-S*p[1]];
  U.forEach(u=>g.line(...o,...P([u[0]*2.6,u[1]*2.6]).map((v,k)=>Math.max(4,Math.min(k?196:316,v))),'line',1.5));g.poly(V.map(P),'mint','teal',2.2);
  U.forEach((u,i)=>{g.line(...o,...P([u[0]*l[i],u[1]*l[i]]),'gold',2);g.circle(...P([u[0]*l[i],u[1]*l[i]]),3.5,'gold')});g.circle(...o,3.5,'ink');
  const d=(i,j)=>Math.abs(det(U[i],U[j]));let tot=0;const n=5;for(let i=0;i<n;i++){const a=(i+4)%n,b=(i+1)%n;const w=corner(U[a],l[a],U[i],l[i]),s=l[b]-(w[0]*U[b][0]+w[1]*U[b][1]);tot+=l[i]*s/d(i,b)}
  out('Total ⟨ℓ²⟩ = '+tot.toFixed(2)+'. Area = '+area(V).toFixed(2)+'. The total is twice the area.')};
 l.forEach((v,i)=>{if(i<3)t.slider('Side '+(i+1),.75,1.2,1,v=>{l[i]=v;go()},.05)});out=t.say();go();
});
widget('signs','Plus and minus signs in the plane',t=>{
 const c=t.canvas(130);let r=5,out;const go=()=>{const g=c.clear();for(let j=0;j<r;j++){const a=-PI/2+j*2*PI/r;g.line(66,64,66+52*Math.cos(a),64+52*Math.sin(a),'teal',2.5)}g.circle(66,64,4,'ink');
  for(let j=0;j<r-2;j++)g.node(150+(j%5)*34,44+Math.floor(j/5)*38,j?'−':'+',j?'red':'teal',14);out(r+' rays: the space H₁ has dimension '+(r-2)+'. The form has 1 plus sign and '+(r-3)+' minus sign'+(r===4?'':'s')+'.')};
 t.slider('Rays',3,10,5,v=>{r=v;go()});out=t.say();go();
});
function eig3(M){const [a,d,f,b,e,c]=M,p1=d*d+f*f+e*e,q=(a+b+c)/3,p=Math.sqrt(((a-q)**2+(b-q)**2+(c-q)**2+2*p1)/6)||1e-9,A=(a-q)/p,B=(b-q)/p,C=(c-q)/p,D=d/p,E=e/p,G=f/p,r=Math.max(-1,Math.min(1,(A*(B*C-E*E)-D*(D*C-E*G)+G*(D*E-B*G))/2)),h=Math.acos(r)/3,x=q+2*p*Math.cos(h),z=q+2*p*Math.cos(h+2*PI/3);return [x,3*q-x-z,z]}
scene('slide','Moving five rays',16,(i,g)=>{
 const s=i/16,A=[0,70,140,215,290],B=[0,110,150,190,300],a=A.map((x,j)=>(x+(B[j]-x)*s)*PI/180),U=a.map(dir),n=5;
 U.forEach((u,j)=>g.arrow(80,86,80+60*u[0],86-60*u[1],'teal',2.4));
 const F=(j,k)=>{const nb=(j+1)%n,pr=(j+n-1)%n,v=x=>x===k?1:0,w=corner(U[pr],v(pr),U[j],v(j));return (v(nb)-w[0]*U[nb][0]-w[1]*U[nb][1])/Math.abs(det(U[j],U[nb]))};
 const e=eig3([F(2,2),F(2,3),F(2,4),F(3,3),F(3,4),F(4,4)]);g.line(172,64,312,64,'ink',1.5);g.text(306,54,'0','muted',11);
 e.forEach((v,j)=>{const H=Math.min(56,18*Math.sqrt(Math.abs(v)));g.rect(186+j*42,v>0?64-H:64,28,Math.max(2,H),v>0?'teal':'red','none',2);g.text(200+j*42,v>0?74:54,v>0?'+':'−',v>0?'teal':'red',14)});
 return i===0?'Five rays, and the three eigenvalues of the form on H₁: one plus, two minus.':i<16?'The rays move. The eigenvalues change, but none of them can cross 0.':'At the end there is still one plus and two minus.';
},160);
steps('star','Looking along one ray',['A fan in space, cut by a sphere around the origin. Each dot is a ray, each triangle is a cone.','The star of the gold ray u: all cones that contain it.','Look along u. The five walls at u become five rays, and we see a complete fan in the plane.'],(i,g)=>{
 const c=[160,82],R=[0,1,2,3,4].map(k=>{const a=-PI/2+k*2*PI/5+.15;return [c[0]+52*Math.cos(a)*1.15,c[1]+52*Math.sin(a)]}),O=[0,1,2,3,4].map(k=>{const a=-PI/2+(k+.5)*2*PI/5+.15;return [c[0]+100*Math.cos(a)*1.25,c[1]+76*Math.sin(a)]});
 if(i<2)O.forEach((p,k)=>{g.line(...p,...R[k],'line',1.5);g.line(...p,...R[(k+1)%5],'line',1.5);g.line(...p,...O[(k+1)%5],'line',1.5);g.circle(...p,3.5,'muted')});
 if(i<2)g.poly(R,i?'mint':'none',i?'teal':'line',i?2.4:1.5);R.forEach((p,k)=>{i<2?g.line(...c,...p,i?'teal':'line',i?2.4:1.5):g.arrow(...c,...p,'teal',2.6);if(i<2)g.circle(...p,3.5,i?'teal':'muted')});g.circle(...c,6,'gold');g.text(c[0]+14,c[1]-10,'u','gold',15);
},166);
widget('cut','Whole = rest + piece',t=>{
 const c=t.canvas(190);let d=.7,out;const go=()=>{const g=c.clear(),S=62,o=[150,104],P=p=>[o[0]+S*p[0],o[1]-S*p[1]],V=[[1,1],[-1.2,1],[-1.2,-1],[1,-1]],k=2-d*.9,a=[k-1,1],b=[1,k-1],R=[a,V[1],V[2],V[3],b],T=[b,V[0],a];
  g.poly(R.map(P),'mint','teal',2.2);g.poly(T.map(P),'sand','gold',2.2);const m=[(a[0]+b[0])/2,(a[1]+b[1])/2];g.arrow(...P(m),...P([m[0]+.45,m[1]+.45]),'purple',2.4);g.text(...P([m[0]+.62,m[1]+.52]),'v','purple',15);g.arrow(...P(m),...P([m[0]-.45,m[1]-.45]),'gold',2.4);g.text(...P([m[0]-.6,m[1]-.42]),'−v','gold',14);
  out('Whole: '+area([...V]).toFixed(2)+'. Rest: '+area(R).toFixed(2)+'. Piece: '+area(T).toFixed(2)+'. The piece has two sides of P and one new side, which faces the other way.')};
 t.slider('Knife',.2,1,.7,v=>{d=v;go()},.05);out=t.say();go();
});
steps('chain','The order of the proof',['Split the cones of the fan until all of them are simplex cones.','At the simplicial end the sign rule is McMullen’s theorem.','Undo one cut. The formula “whole = rest + piece” carries the sign rule back, once the piece is known.','The piece is handled by dimension n − 1 and by sliding.','After all cuts have been undone, the rule holds for the fan at the start.'],(i,g)=>{
 const X=[36,118,200,282],N=['Σ','Σ₂','Σ₁','Σ₀'];X.forEach((x,j)=>{const ok=i>=4?true:j>=(i<1?9:i<2?3:2);g.node(x,40,N[j],ok?'teal':'blue',18);if(j<3){i<1?g.arrow(x,40,X[j+1],40,'line',2.2,22):g.arrow(X[j+1],40,x,40,j>=(i>=4?0:i<2?9:2)?'gold':'line',2.4,22)}});
 g.text(36,72,'any fan','muted',11);g.text(282,72,'simplex cones','muted',11);if(i>=3){g.cell(150,96,100,26,'the piece','sand','gold',13);g.arrow(214,94,236,50,'gold',2.2);g.cell(16,96,112,26,'dimension n − 1','sky','ink',12);g.arrow(130,109,148,109,'gold',2.2)}
},132);
{ // ---- second pass ----
const mv=x=>(''+x).replace('-','−'),f2=x=>mv(Math.abs(x-Math.round(x))<1e-9?Math.round(x):+x.toFixed(2)),sp=n=>n>1?'⁰¹²³⁴⁵⁶'[n]:'',pol=a=>{let s='';for(let k=a.length-1;k>=0;k--){const v=a[k];if(!v)continue;const m=k?'x'+sp(k):'';s+=(s?(v<0?' − ':' + '):v<0?'−':'')+(Math.abs(v)===1&&k?'':Math.abs(v))+m}return s||'0'};
const mulp=(a,b)=>{const r=Array(a.length+b.length-1).fill(0);a.forEach((x,i)=>b.forEach((y,j)=>r[i+j]+=x*y));return r},add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0));
const SO={'cube':[8,12,[[6,4]]],'octahedron':[6,12,[[8,3]]],'tetrahedron':[4,6,[[4,3]]],'triangular prism':[6,9,[[2,3],[3,4]]],'square pyramid':[5,8,[[4,3],[1,4]]],'dodecahedron':[20,30,[[12,5]]],'icosahedron':[12,30,[[20,3]]]};
widget('recipe','From corners, edges and faces to the hill',t=>{
 const c=t.canvas(190);let k='cube',fix=t.arg!=='naive',out;const go=()=>{const g=c.clear(),[v,e,F]=SO[k],X=[-1,1],n=F.reduce((a,[m])=>a+m,0),last=F.reduce((a,[m,q])=>add(a,[m,fix?m*(q-3):0]),[0]),R=[['whole',mulp(mulp(X,X),X)],[v+' corners',mulp(X,X).map(z=>z*v)],[e+' edges',X.map(z=>z*e)],[n+' faces',last]];R.forEach(([s,p],i)=>{g.text(12,16+i*22,s,'muted',13,'start');g.text(306,16+i*22,pol(p),'ink',14,'end')});g.line(12,96,308,96,'ink',1.5);const S=R.reduce((a,[,p])=>add(a,p),[0]);while(S.length<4)S.push(0);g.text(306,114,pol(S),'teal',15,'end',700);S.forEach((z,i)=>g.cell(60+i*52,134,46,34,mv(z),z<0?'red':'teal','white',17));const ok=S.every((z,i)=>z===S[3-i]);g.text(160,182,ok?'symmetric':'not symmetric',ok?'teal':'red',12);out(fix?'With the correction 1 + (k − 3)x for each face with k corners. The list is '+S.map(mv).join(', ')+'. The middle number is '+v+' − 3.':'Without the correction every face counts 1. '+(ok?'That is enough here, because all faces are triangles.':'For faces with more than three corners the list becomes wrong.'))};
 t.pick('Solid',Object.keys(SO),x=>{k=x;go()});const s=t.pick('Correction',['with','without'],x=>{fix=x==='with';go()});s.value=fix?'with':'without';out=t.say();go();
});
const ray=a=>[Math.cos(a),Math.sin(a)],dt=(a,b)=>a[0]*b[1]-a[1]*b[0],co=(x,a,b)=>{const d=dt(a,b);return[dt(x,b)/d,dt(a,x)/d]};
const fanTotal=(U,f,h,x)=>U.map((u,i)=>{const w=U[(i+1)%U.length],[p,q]=co(x,u,w),j=(i+1)%U.length;return(f[i]*p+f[j]*q)*(h[i]*p+h[j]*q)/(Math.abs(dt(u,w))*p*q)});
const bend=(U,f,i)=>{const n=U.length,a=U[(i+n-1)%n],u=U[i],b=U[(i+1)%n],[p,q]=co(b,a,u);return(f[(i+1)%n]-(f[(i+n-1)%n]*p+f[i]*q))/Math.abs(dt(u,b))};
widget('folds','Where does the function bend?',t=>{
 const c=t.canvas(200),A=[10,80,150,225,300].map(d=>d*Math.PI/180),U=A.map(ray);let f=t.arg==='tent'?[0,1,0,0,0]:[1,1,1,1,1],out;const go=()=>{const g=c.clear(),cx=160,cy=102,R=66;U.forEach((u,i)=>{const w=U[(i+1)%5];g.poly([[cx,cy],[cx+R*u[0],cy-R*u[1]],[cx+R*w[0],cy-R*w[1]]],i%2?'mist':'sky','white',1)});U.forEach((u,i)=>{const s=bend(U,f,i),X=cx+R*u[0],Y=cy-R*u[1];g.line(cx,cy,X,Y,Math.abs(s)<.005?'line':s>0?'teal':'red',Math.abs(s)<.005?1.5:Math.min(9,2+Math.abs(s)*2.4));g.node(X,Y,f2(f[i]),'gold',13);g.text(cx+(R+34)*u[0],cy-(R+22)*u[1],f2(s),Math.abs(s)<.005?'muted':s>0?'teal':'red',13,'middle',700)});out('Gold: the values at the five rays. Outside: the bend at each ray. Green bends upwards, red downwards, 0 means no fold.')};
 f.forEach((v,i)=>t.slider('Value at ray '+(i+1),-1,2,v,x=>{f[i]=x;go()},.25));t.button('Make it linear on the whole plane',()=>{f=U.map(u=>+(u[0]*.8+u[1]*.5).toFixed(6));go()});out=t.say();go();
});
widget('total','Fractions that add up to a constant',t=>{
 const c=t.canvas(200),A=[0,95,215].map(d=>d*Math.PI/180),U=A.map(ray),f=[1,1,1.4];let a=40,out;const go=()=>{const g=c.clear(),x=ray(a*Math.PI/180),T=fanTotal(U,f,f,x),S=T.reduce((p,q)=>p+q,0),cx=70,cy=96;U.forEach((u,i)=>{g.line(cx,cy,cx+58*u[0],cy-58*u[1],'teal',2.5)});g.arrow(cx,cy,cx+48*x[0],cy-48*x[1],'gold',3);g.text(cx,186,'point x','gold',12);const m=v=>Math.sign(v)*Math.min(74,Math.abs(v)*7);g.line(150,96,312,96,'ink',1.4);T.forEach((v,i)=>{const h=m(v);g.rect(158+i*36,h>0?96-h:96,28,Math.max(1,Math.abs(h)),['purple','blue','red'][i],'none',2);g.text(172+i*36,h>0?86-h:108-h,Math.abs(v)>99?'huge':f2(v),'ink',11)});const h=m(S);g.rect(276,96-h,28,h,'gold','none',2);g.text(290,86-h,f2(S),'gold',14,'middle',700);g.text(290,186,'sum','gold',12);out('Each slice gives one fraction. Turn x towards a green ray: two of the fractions become huge with opposite signs. The sum stays '+f2(S)+' all the time.')};
 t.slider('Direction of x in degrees',2,358,a,v=>{a=v;if([0,95,215].includes(v))a=v+.5;go()},3);out=t.say();go();
});
const eig=M=>{const n=M.length;let A=M.map(r=>r.slice());for(let s=0;s<60;s++)for(let p=0;p<n;p++)for(let q=p+1;q<n;q++){if(Math.abs(A[p][q])<1e-12)continue;const th=.5*Math.atan2(2*A[p][q],A[q][q]-A[p][p]),C=Math.cos(th),S=Math.sin(th);for(let k=0;k<n;k++){const x=A[p][k],y=A[q][k];A[p][k]=C*x-S*y;A[q][k]=S*x+C*y}for(let k=0;k<n;k++){const x=A[k][p],y=A[k][q];A[k][p]=C*x-S*y;A[k][q]=S*x+C*y}}return A.map((r,i)=>r[i]).sort((a,b)=>b-a)};
widget('eigen','Signs while the rays move',t=>{
 const c=t.canvas(200);let r=+(t.arg||5),w=.4,out;const go=()=>{const g=c.clear(),A=Array.from({length:r},(_,i)=>2*Math.PI*i/r+w*.35*Math.sin(2.3*i+1)*3/r),U=A.map(ray);const M=U.map((_,i)=>U.map((_,j)=>{const f=Array(r).fill(0);f[j]=1;return bend(U,f,i)})),E=eig(M),Z=E.slice().sort((a,b)=>Math.abs(a)-Math.abs(b)).slice(0,2),L=E.filter(v=>!Z.includes(v));g.line(74,74,74,74,'ink',1);U.forEach(u=>g.line(74,80,74+62*u[0],80-62*u[1],'teal',3));g.line(150,80,314,80,'ink',1.5);g.line(210,60,210,100,'muted',1.5);g.text(210,114,'0','muted',12);const X=v=>210+Math.sign(v)*Math.min(96,Math.log1p(Math.abs(v))*46);L.forEach(v=>g.circle(X(v),80,8,v>0?'teal':'red','white',1.5));const p=L.filter(v=>v>1e-9).length;g.text(160,166,p+' plus, '+(L.length-p)+' minus','purple',18,'middle',700);out(r+' rays. The points show the '+(r-2)+' values of the form on the space of folds. Move the rays: the points wander, but none of them ever crosses 0.')};
 t.slider('Number of rays',3,8,r,v=>{r=v;go()});t.slider('Move the rays',0,1,.4,v=>{w=v;go()},.05);out=t.say();go();
});
widget('mink','Mixing two rectangles',t=>{
 const c=t.canvas(170);let w=3,h=1,p=1,q=2,out;const go=()=>{const g=c.clear(),L=2*w*h,F=2*p*q,X=w*q+h*p,u=16;g.rect(14,120-h*u,w*u,h*u,'teal','none',2);g.text(14+w*u/2,136,'ℓ','teal',15);if(p>0&&q>0){g.rect(90,120-q*u,p*u,q*u,'purple','none',2)}else g.text(104,100,'f','purple',15);g.text(90+Math.max(1,p)*u/2,136,'f','purple',15);const a=X*X,b=L*F,m=140/Math.max(a,Math.abs(b),1);g.text(160,38,'⟨ℓf⟩²','gold',14,'start');g.rect(160,50,a*m,20,'gold','none',2);g.text(160,92,'⟨ℓ²⟩·⟨f²⟩','ink',14,'start');g.rect(160,104,Math.max(1,Math.abs(b)*m),20,b<0?'red':'blue','none',2);out('⟨ℓf⟩² = ('+f2(X)+')² = '+f2(a)+' and ⟨ℓ²⟩⟨f²⟩ = '+f2(L)+' · '+f2(F)+' = '+f2(b)+'. The first is never smaller. '+(Math.abs(a-b)<1e-9?'They are equal because both rectangles have the same shape.':''))};
 [['Width of ℓ',1,4,w,v=>w=v],['Height of ℓ',1,4,h,v=>h=v],['Width of f',-3,4,p,v=>p=v],['Height of f',-3,4,q,v=>q=v]].forEach(([s,a,b,v,z])=>t.slider(s,a,b,v,x=>{z(x);go()},.5));out=t.say();go();
});
widget('tilt','Adding a linear function moves the polygon',t=>{
 const c=t.canvas(200),U=[90,162,234,306,18].map(d=>ray(d*Math.PI/180));let a=0,b=0,out;const go=()=>{const g=c.clear(),l=U.map(u=>1+a*u[0]+b*u[1]),P=U.map((u,i)=>{const j=(i+1)%5,w=U[j],d=dt(u,w);return[(l[i]*w[1]-l[j]*u[1])/d,(u[0]*l[j]-w[0]*l[i])/d]}),X=p=>[160+p[0]*48,104-p[1]*48];g.poly(P.map(X),'mint','teal',2.5);g.circle(160,104,5,'red');g.text(172,96,'0','red',13);const ar=Math.abs(P.reduce((s,p,i)=>s+dt(p,P[(i+1)%5]),0)/2);g.text(270,24,'area '+ar.toFixed(2),'purple',15,'middle',700);out('ℓ at the five rays: '+l.map(v=>f2(v)).join(', ')+'. Only the position of the polygon changes, not its area. '+(l.every(v=>v>0)?'The origin lies inside, so all values are positive.':'The origin has left the polygon: some values are no longer positive.'))};
 t.slider('Tilt to the right',-1.4,1.4,0,v=>{a=v;go()},.1);t.slider('Tilt upwards',-1.2,1.2,0,v=>{b=v;go()},.1);out=t.say();go();
});
steps('opposite','From −v to +v',['A wall τ (green) and the opposite ray −v. Together they span a cone. Its fraction has the coordinate of −v below.','Now the ray v on the other side of the same wall. The formula of the function stays the same.','Along v the coordinate has the opposite sign: what was c is now −c. So Φ changes its sign.','Minus the fraction for −v is plus the fraction for v. In this way the subtracted terms become the terms of the split fan.'],(i,g)=>{
 const O=[110,90],T=[220,90],D=[90,160],V=[130,18];if(i<3||1)g.poly([O,T,D],i===0||i===2?'lilac':'mist','none',0);if(i>0)g.poly([O,T,V],i===1||i===3?'mint':'mist','none',0);g.arrow(...O,...T,'teal',4);g.arrow(...O,...D,'purple',3);g.text(74,158,'−v','purple',16);g.text(232,90,'τ','teal',17);if(i>0){g.arrow(...O,...V,'gold',3);g.text(148,20,'v','gold',16)}if(i===2){g.text(268,40,'c → −c','red',17,'middle',700);g.text(268,64,'Φ → −Φ','red',17,'middle',700)}if(i===3)g.text(266,140,'− ( · / −Φ ) = · / Φ','teal',14,'middle',700)
},176);
widget('stack','Push the stack straight',t=>{
 const c=t.canvas(170);let s=1,out;const go=()=>{const g=c.clear(),n=9;for(let k=0;k<n;k++){const sh=s*(34*Math.sin(k*.75)+k*5);g.rect(110+sh-18*s,140-k*14,110,12,['teal','purple','gold'][k%3],'none',2)}g.line(60,154,290,154,'ink',1.5);out('Shift τ = '+f2(s)+'. '+(s?'Every card is shifted by a different amount. The number and size of the cards do not change.':'No shift is left: an honest product.')+' During the motion no sign can change.')};
 t.slider('Shift τ',0,1,1,v=>{s=v;go()},.05);out=t.say();go();
});
widget('brion','Two corners give the whole interval',t=>{
 const c=t.canvas(176);let a=-1,b=2,x=.8,out;const go=()=>{const g=c.clear(),R=Math.exp(b*x)/x,L=-Math.exp(a*x)/x,I=R+L,m=Math.max(Math.abs(R),Math.abs(L),I),u=Math.min(60/m,8),X=v=>150+v*44;let P=[[X(a),84]];for(let i=0;i<=30;i++){const y=a+(b-a)*i/30;P.push([X(y),84-Math.min(76,Math.exp(y*x)*8)])}P.push([X(b),84]);g.poly(P,'mint','teal',2);g.line(20,84,300,84,'ink',1.4);g.node(X(a),84,'a','purple',9);g.node(X(b),84,'b','red',9);[[f2(R),'red','corner b'],[f2(L),'purple','corner a'],[f2(I),'teal','sum = area']].forEach(([v,cl,s],i)=>{g.text(60+i*100,124,v,cl,17,'middle',700);g.text(60+i*100,146,s,'muted',12)});out('The green area is the integral of e^(yx) from a to b. It is e^(bx)/x − e^(ax)/x: one fraction for each corner. '+(Math.abs(x)<.25?'Near x = 0 both fractions are huge, but their sum is close to the length '+f2(b-a)+'.':''))};
 t.slider('a',-3,0,a,v=>{a=v;go()},.5);t.slider('b',.5,3,b,v=>{b=v;go()},.5);t.slider('x',.1,1.2,x,v=>{x=v;go()},.05);out=t.say();go();
});
steps('conesum','Cones at the corners',['An interval from a to b. At the corner b the infinite cone points to the left.','At the corner a the infinite cone points to the right.','Add both. Between a and b every point is counted twice, everywhere else once.','The whole line counts as 0. Take it away: exactly the interval is left, counted once.'],(i,g)=>{
 const a=110,b=210,Y=[34,66,104,140];g.line(14,152,306,152,'ink',1.4);g.text(a,166,'a','purple',15);g.text(b,166,'b','red',15);if(i<4){g.rect(14,Y[0]-8,b-14,16,'rose','none',2);if(i>0)g.rect(a,Y[1]-8,306-a,16,'lilac','none',2);if(i===2){g.rect(14,Y[2]-8,292,16,'mint','none',2);g.rect(a,Y[2]-8,b-a,16,'teal','none',2);g.text(60,Y[2],'1','ink',13);g.text(160,Y[2],'2','white',13);g.text(258,Y[2],'1','ink',13)}if(i===3){g.rect(a,Y[2]-8,b-a,16,'teal','none',2);g.text(160,Y[2],'1','white',13);g.text(60,Y[2],'0','muted',13);g.text(258,Y[2],'0','muted',13)}}
},176);
steps('columns','Old and new functions',['The spaces for the cube: 1, 5, 5 and 1 dimensions, in degrees 0 to 3.','Multiplying by ℓ leads one degree higher. From degree 0 comes one element in degree 1: ℓ itself.','The other four elements of degree 1 are new. They are the primitive ones: 5 − 1 = 4.','The sign rule: plus for the column that starts in degree 0, minus for the four that start in degree 1.'],(i,g)=>{
 [1,5,5,1].forEach((n,k)=>{const y=126-k*36;g.text(20,y+14,'H'+'₀₁₂₃'[k],'muted',15);for(let j=0;j<n;j++){const f=i===0?'teal':j===0?'teal':i===1?'mist':'gold';g.rect(56+j*48,y,40,28,i===3&&j>0?'red':f,'none',4);if(i===3)g.text(76+j*48,y+14,j?'−':'+','white',18,'middle',700)}});if(i>0)for(let k=0;k<3;k++){g.arrow(76,126-k*36-1,76,126-k*36-7,'ink',2)}if(i>1)[1,2,3,4].forEach(j=>g.arrow(76+j*48,89,76+j*48,83,'ink',2));if(i===1)g.text(200,144,'· ℓ','teal',16,'middle',700)
},170);
}
lesson({scene:'slide',frames:[0,5,11,16],title:'Why the signs cannot change',question:'How could a plus sign turn into a minus sign while the rays move slowly?',options:['Only by passing through 0','It can jump at any time','By moving faster'],correct:0,link:'The proof shows that 0 never occurs, so the signs stay.',next:['cut','polygon','star']});
})();
