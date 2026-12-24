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
lesson({scene:'slide',frames:[0,5,11,16],title:'Why the signs cannot change',question:'How could a plus sign turn into a minus sign while the rays move slowly?',options:['Only by passing through 0','It can jump at any time','By moving faster'],correct:0,link:'The proof shows that 0 never occurs, so the signs stay.',next:['cut','polygon','star']});
})();
