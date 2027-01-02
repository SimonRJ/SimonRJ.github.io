// Pictures for the OPAC-019 explanation. All numbers are calculated here from the Cartan matrices.
(()=>{
'use strict';
const {steps,widget,lesson}=W;
const at=(t,...d)=>{const a=String(t.arg??'').split(',');return d.map((v,i)=>a[i]!==undefined&&a[i]!==''?(isNaN(+a[i])?a[i]:+a[i]):v)}; // the starting state a note asks for: picture@a,b
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a);
const fr=(a,b)=>{const g=gcd(a,b)||1;a/=g;b/=g;if(b<0){a=-a;b=-b}return (a<0?'−':'')+Math.abs(a)+(b===1?'':'/'+b)};
// Gram matrices. Long roots have square length 2 (times 6 to stay in whole numbers).
function gram(ty){const t=ty[0],n=+ty.slice(1),L=Array(n).fill(12);let E=[...Array(n-1)].map((_,i)=>[i,i+1]);
 if(t==='B')L[n-1]=6;if(t==='C')L.fill(6,0,n-1);if(t==='D')E=E.slice(0,-1).concat([[n-3,n-1]]);if(t==='E')E=[[0,2],[1,3]].concat([...Array(n-3)].map((_,i)=>[i+2,i+3]));if(t==='F'){L[2]=L[3]=6}if(t==='G')L[0]=4;
 const G=L.map((x,i)=>L.map((_,j)=>i===j?x:0));E.forEach(([a,b])=>{G[a][b]=G[b][a]=-Math.max(L[a],L[b])/2});return {G,L,E,n,t}}
const det=M=>{const n=M.length;if(!n)return 1;if(n===1)return M[0][0];let s=0;M[0].forEach((v,j)=>{if(v)s+=(j%2?-1:1)*v*det(M.slice(1).map(r=>r.filter((_,k)=>k!==j)))});return s};
const memo={};
function sys(ty){if(memo[ty])return memo[ty];const S=gram(ty),{G,L,n}=S;S.C=G.map((r,i)=>r.map((v,j)=>2*v/G[j][j]));S.f=det(S.C);
 const cut=(a,b)=>S.C.filter((_,i)=>i!==a).map(r=>r.filter((_,j)=>j!==b));S.fs=L.map((_,s)=>det(cut(s,s)));S.adj=(i,j)=>((i+j)%2?-1:1)*det(cut(j,i));
 S.q=L.map(x=>12/x);S.val=s=>[2*S.fs[s]-S.q[s]*S.f,S.fs[s]];S.num=s=>2-S.q[s]*S.f/S.fs[s];S.best=S.fs.reduce((b,_,s)=>S.num(s)>S.num(b)+1e-9?s:b,0);
 S.roots=()=>{if(S.R)return S.R;const start=L.map((_,i)=>L.map((_,j)=>+(i===j))),seen=new Set(start.map(String)),todo=start.slice();S.R=start.slice();
  while(todo.length){const r=todo.pop();for(let i=0;i<n;i++){const q=r.slice();q[i]-=Math.round(2*r.reduce((a,x,j)=>a+x*G[j][i],0)/G[i][i]);if(!seen.has(''+q)){seen.add(''+q);todo.push(q);S.R.push(q)}}}return S.R};
 S.ip=(x,y)=>x.reduce((a,u,i)=>a+(u?y.reduce((b,w,j)=>b+w*G[i][j],0)*u:0),0);S.long=()=>S.roots().filter(r=>S.ip(r,r)===12);S.co=r=>r.map((x,i)=>x*L[i]/12);// coroot coefficients of a long root
 return memo[ty]=S}
const kap=ty=>{const S=sys(ty);return S.num(S.best)>1?S.val(S.best):[1,1]};
const sub='₀₁₂₃₄₅₆₇₈₉',name=ty=>ty[0]+[...ty.slice(1)].map(d=>sub[d]).join('');
// Where the nodes of a Dynkin diagram stand.
function spots(S,x=40,y=40,w=240,h=34){const {t,n}=S;if(t==='D'){const d=w/Math.max(1,n-2);return S.L.map((_,i)=>i<n-2?[x+i*d,y]:[x+(n-2)*d-d*.25,y+(i===n-2?-h*.75:h*.75)])}
 if(t==='E'){const d=w/(n-2);return S.L.map((_,i)=>i===1?[x+2*d,y+h]:[x+(i?i-1:0)*d,y])}const d=n>1?w/(n-1):0;return S.L.map((_,i)=>[x+i*d,y])}
function dynkin(g,S,P,o={}){const {off=-1,lab,r=13,fill}=o;S.E.forEach(([a,b])=>{const k=12/Math.min(S.L[a],S.L[b])/(12/Math.max(S.L[a],S.L[b])),c=a===off||b===off?'line':'ink',[x,y]=P[a],[u,v]=P[b],dash=a===off||b===off;
  for(let j=0;j<k;j++){const e=(j-(k-1)/2)*4.5;g.line(x,y+e,u,v+e,c,2,dash)}
  if(k>1){const up=S.L[a]>S.L[b]?1:-1,m=(x+u)/2;g.path(`M${m-5*up} ${y-9} L${m+5*up} ${y} L${m-5*up} ${y+9}`,c,2)}});
 P.forEach(([x,y],i)=>{const f=fill?fill(i):'teal';if(i===off)g.circle(x,y,r,'white','gold',2.5);else g.circle(x,y,r,f);g.text(x,y+.5,lab?lab(i):i+1,i===off?'gold':f==='mist'||f==='sand'?'ink':'white',r*1.05)})}
const ALL=['A4','A5','B4','C4','D4','D5','E6','E7','E8','F4','G2'];
widget('minor','Take one node out',t=>{
 const c=t.canvas(262);let [ty,s]=at(t,'E8',0),out,sl;const sized=()=>{const n=sys(ty).n;sl.max=n;s=Math.min(s||sys(ty).best+1,n);sl.set(s)};
 const go=()=>{const S=sys(ty),g=c.clear(),n=S.n,i0=s-1,w=Math.min(21,150/n),X=14,Y=96;dynkin(g,S,spots(S,40,34),{off:i0});
  S.C.forEach((r,i)=>r.forEach((v,j)=>{const cut=i===i0||j===i0;g.cell(X+j*w,Y+i*w,w-1.5,w-1.5,cut?'':(''+v).replace('-','−'),cut?'sand':v?(i===j?'mint':'rose'):'mist','ink',Math.min(12,w*.58))}));
  g.text(184,112,'whole matrix: '+S.f,'ink',13,'start');g.text(184,136,'without node '+s+': '+S.fs[i0],'gold',13,'start','700');if(S.q[i0]>1)g.text(184,160,'node '+s+' is short: times '+S.q[i0],'muted',12,'start');
  const [a,b]=S.val(i0);g.text(184,190,'2 − '+(S.q[i0]>1?S.q[i0]+' · ':'')+S.f+'/'+S.fs[i0]+' = '+fr(a,b),'teal',16,'start','700');g.text(184,214,(S.num(i0)<=1?'factor 1':i0===S.best||S.num(i0)>S.num(S.best)-1e-9?'the largest factor':'factor '+fr(a,b)),'muted',13,'start');
  out(name(ty)+', node '+s+'. The determinant of the Cartan matrix is '+S.f+'. Without row and column '+s+' it is '+S.fs[i0]+'. The constant of '+name(ty)+' is '+fr(...kap(ty))+'.')};
 const p=t.pick('Type',ALL,v=>{ty=v;s=0;sized();go()});p.value=ty;sl=t.slider('Node',1,sys(ty).n,s||1,v=>{s=v;go()});sized();out=t.say();go();
});
widget('bars','The factor at every node',t=>{
 const c=t.canvas(214);let [ty]=at(t,'E8'),out;const go=()=>{const S=sys(ty),g=c.clear(),w=270/S.n,top=S.num(S.best);g.line(30,24,310,24,'red',1.5,1);g.text(18,24,'2','red',13);g.line(30,98,310,98,'muted',1.2,1);g.text(18,98,'1','muted',13);g.line(30,172,310,172,'ink',1.3);
  S.L.forEach((_,i)=>{const v=S.num(i),h=Math.max(0,v)*74;g.rect(34+i*w,172-h,w-8,Math.max(h,1),v>top-1e-9?'gold':'mint','none',2);g.text(34+i*w+(w-8)/2,Math.min(160,172-h+12),fr(...S.val(i)),v>top-1e-9?'white':'ink',Math.min(13,w*.36));g.text(34+i*w+(w-8)/2,188,'node '+(i+1),'muted',Math.min(11,w*.3))});
  out(name(ty)+': the value 2 − (|α|²/|αₛ|²)·f(Φ)/f(Φₛ) at each node. Values below 1 count as 1. The constant is '+fr(...kap(ty))+'.')};
 const p=t.pick('Type',ALL,v=>{ty=v;go()});p.value=ty;out=t.say();go();
});
widget('inverse','The inverse Cartan matrix',t=>{
 const c=t.canvas(222);let [ty,s]=at(t,'A2',1),out,sl;const go=()=>{const S=sys(ty),g=c.clear(),n=S.n,w=Math.min(46,170/n),X=20,Y=34,i0=s-1;g.text(X+n*w/2,16,'(matrix)⁻¹','muted',12);
  S.L.forEach((_,i)=>S.L.forEach((_,j)=>{const d=i===i0&&j===i0;g.cell(X+j*w,Y+i*w,w-2,w-2,fr(S.adj(i,j),S.f),d?'gold':i===i0?'sand':'mist',d?'white':'ink',Math.min(15,w*.34))}));
  const a=S.fs[i0],x=X+n*w+16;g.text(x,Y+10,'gold: '+a+'/'+S.f,'gold',15,'start','700');g.text(x,Y+36,a+': without row','muted',12,'start');g.text(x,Y+51,'and column '+s,'muted',12,'start');g.text(x,Y+72,S.f+': whole matrix','muted',12,'start');
  g.text(x,Y+102,'|ω'+sub[s]+'|² = '+fr(a*S.L[i0],S.f*12),'teal',15,'start','700');
  out('Row '+s+': ω'+sub[s]+' = '+S.L.map((_,j)=>fr(S.adj(i0,j),S.f)+'·α'+sub[j+1]).join(' + ')+'. Long roots have square length 2 here.')};
 const p=t.pick('Type',['A2','A3','A4','B3','C3','D4','F4','G2'],v=>{ty=v;s=Math.min(s,sys(ty).n);sl.max=sys(ty).n;sl.set(s);go()});p.value=ty;sl=t.slider('Node',1,sys(ty).n,s,v=>{s=v;go()});out=t.say();go();
});
// B3: long roots ±ei±ej, short roots ±ei. Slices perpendicular to the fundamental weights.
const q=Math.SQRT1_2,BL=[];for(let i=0;i<3;i++)for(let j=i+1;j<3;j++)for(const a of [1,-1])for(const b of [1,-1]){const v=[0,0,0];v[i]=a;v[j]=b;BL.push(v)}
const BS=[[1,0,0],[0,1,0],[0,0,1],[-1,0,0],[0,-1,0],[0,0,-1]],dot=(a,b)=>a.reduce((s,x,i)=>s+x*b[i],0);
const SL=[{n:[1,0,0],u:[0,1,0],v:[0,0,1],k:1},{n:[q,q,0],u:[q,-q,0],v:[0,0,1],k:1.5},{n:[1,1,1].map(x=>x/Math.sqrt(3)),u:[q,-q,0],v:[1,1,-2].map(x=>x/Math.sqrt(6)),k:1}];
function hull(P){P=P.slice().sort((a,b)=>a[0]-b[0]||a[1]-b[1]);const h=(Q)=>{const r=[];Q.forEach(p=>{while(r.length>1){const [a,b]=r.slice(-2);if((b[0]-a[0])*(p[1]-a[1])-(b[1]-a[1])*(p[0]-a[0])<=1e-9)r.pop();else break}r.push(p)});r.pop();return r};return h(P).concat(h(P.slice().reverse()))}
const inS=(s,v)=>Math.abs(dot(s.n,v))<1e-9,pr=(s,v)=>[dot(s.u,v),dot(s.v,v)];
const small=s=>hull(BL.concat(BS).filter(v=>inS(s,v)).map(v=>pr(s,v))),image=s=>hull(BL.map(v=>pr(s,v)));
widget('solid','The root polytope and a slice',t=>{
 const c=t.canvas(226);let [k,a]=at(t,2,25),out;const go=()=>{const g=c.clear(),s=SL[k-1],z=a/100;// the view turns from a slanted one to the direction perpendicular to the slice
  let n=[.38,.30,.87].map((x,i)=>x*(1-z)+s.n[i]*z);const l=Math.hypot(...n);n=n.map(x=>x/l);const up=Math.abs(s.v[2])>.9?s.v:s.v,y0=up.map((x,i)=>x-dot(up,n)*n[i]),ly=Math.hypot(...y0),Y=y0.map(x=>x/ly),X=[Y[1]*n[2]-Y[2]*n[1],Y[2]*n[0]-Y[0]*n[2],Y[0]*n[1]-Y[1]*n[0]];
  const P=v=>[160+66*dot(X,v),112-66*dot(Y,v)],E=[];BL.forEach((v,i)=>BL.forEach((w,j)=>{if(j>i&&Math.abs(dot(v,w)-1)<1e-9)E.push([v,w])}));
  E.forEach(([v,w])=>{const d=dot(n,v)+dot(n,w);if(d<0)g.line(...P(v),...P(w),'line',1.3)});
  const sp=small(s).map(([x,y])=>P(s.u.map((e,i)=>e*x+s.v[i]*y)));g.poly(sp,'sand','gold',2.5,.85);E.forEach(([v,w])=>{const d=dot(n,v)+dot(n,w);if(d>=0)g.line(...P(v),...P(w),'purple',2)});
  BL.forEach(v=>g.circle(...P(v),inS(s,v)?5:3.6,inS(s,v)?'gold':'purple'));BS.forEach(v=>g.circle(...P(v),inS(s,v)?4:2.6,inS(s,v)?'gold':'muted'));
  out((z<1?'':'We look straight along ω'+sub[k]+'. The outline is now the projection onto the slice. ')+'B₃: 12 long roots at the corners (purple), 6 short roots (grey). Gold: the slice without node '+k+' and its own root polytope.')};
 t.slider('Node taken out',1,3,k,v=>{k=v;go()});t.slider('Turn the view in %',0,100,a,v=>{a=v;go()});out=t.say();go();
});
widget('stretch','Enlarge the small polytope',t=>{
 const c=t.canvas(226);let [k,f]=at(t,2,100),out;const go=()=>{const g=c.clear(),s=SL[k-1],z=f/100,P=([x,y],m=1)=>[160+72*m*x,113-72*m*y],I=image(s),K=small(s);
  g.poly(I.map(p=>P(p)),'lilac','purple',2);g.poly(K.map(p=>P(p,z)),'sand','gold',2.5,.55);g.poly(K.map(p=>P(p)),'none','gold',1.5);I.forEach(p=>g.circle(...P(p),4,'purple'));
  out('Purple: the projection of the big polytope. Gold: '+z.toFixed(2)+' times the polytope of the slice. '+(z>s.k-1e-9?(z<s.k+1e-9?'It just covers the projection. The factor is '+s.k+'.':'It covers the projection. '+(s.k<z?'The least factor is '+s.k+'.':'')):'Some purple part is still outside.'))};
 t.slider('Node taken out',1,3,k,v=>{k=v;go()});t.slider('Factor in %',100,160,f,v=>{f=v;go()},5);out=t.say();go();
});
widget('line','A line that decides',t=>{
 const c=t.canvas(232);let [f]=at(t,100),out;const s=SL[1],p=pr(s,[1,0,1]);const go=()=>{const g=c.clear(),z=f/100,P=([x,y])=>[150+66*x,126-66*y];g.poly(image(s).map(P),'none','line',1.5);g.poly(small(s).map(P),'sand','gold',2.5);
  const n=Math.hypot(...p),L=m=>{const o=[p[0]*m/(n*n),p[1]*m/(n*n)],d=[-p[1]/n,p[0]/n];return [[o[0]+1.5*d[0],o[1]+1.5*d[1]],[o[0]-1.5*d[0],o[1]-1.5*d[1]]].map(P)};
  const [a,b]=L(z);g.line(...a,...b,z>1.495?'teal':z>.995&&z<1.005?'gold':'muted',3);g.arrow(...P([0,0]),...P(p),'teal',3);g.text(P(p)[0]+16,P(p)[1]-8,'p','teal',16);small(s).forEach(v=>g.circle(...P(v),5,'gold'));g.circle(...P([0,0]),3.5,'ink');g.text(b[0]-4,b[1]+14,'λ = '+z.toFixed(2),'ink',13);
  out(z<.995?'The line λ = '+z.toFixed(2)+' still cuts the small polytope.':z<1.005?'At λ = 1 the line touches the small polytope. No root of the slice lies beyond it.':z<1.495?'Between the small polytope and the point p.':'The line reaches p at λ = 1.5. So the small polytope must grow by the factor 3/2 before it can contain p.')};
 t.slider('λ in %',0,150,f,v=>{f=v;go()},5);out=t.say();go();
});
widget('dist','Distance and factor',t=>{
 const c=t.canvas(206);let [d]=at(t,71),out;const go=()=>{const g=c.clear(),x=d/100,h=Math.min(x,1.414),p=Math.sqrt(Math.max(0,2-h*h)),O=[34,160],s=92;g.line(14,160,226,160,'gold',3);g.text(222,174,'U','gold',15);g.line(O[0]+s*p,160,O[0]+s*p,160-s*h,'red',2.5,1);g.arrow(...O,O[0]+s*p,160-s*h,'purple',3);g.arrow(...O,O[0]+s*p,160,'teal',4);
  g.text(O[0]+s*p+12,160-s*h-8,'α','purple',17);g.text(O[0]+s*p/2,178,'p','teal',16);g.text(O[0]+s*p+16,160-s*h/2,h.toFixed(2),'red',12,'start');
  const v=2-h*h;g.line(272,160,272,20,'ink',1.3);g.rect(258,160-70*v,28,70*v,v>1?'gold':'mint','none',2);g.line(250,20,296,20,'red',1.5,1);g.text(306,20,'2','red',13);g.line(250,90,296,90,'muted',1.2,1);g.text(306,90,'1','muted',13);g.text(272,178,v.toFixed(2),'ink',13);
  out('|α|² = 2. The distance from U is '+h.toFixed(2)+', so this root needs the factor 2 − '+h.toFixed(2)+'² = '+v.toFixed(2)+(v<1?'. Less than 1 counts as 1.':'.')+(h<.005?' Distance 0 is not allowed: then α lies in U and needs no more than 1.':''))};
 t.slider('Distance in hundredths',1,141,d,v=>{d=v;go()});out=t.say();go();
});
widget('long','Short roots are inside',t=>{
 const c=t.canvas(226);let [k]=at(t,'B2'),out;const go=()=>{const g=c.clear(),G=k==='G2',n=G?6:4,r=88,O=[160,113],P=(a,l)=>[O[0]+r*l*Math.cos(a),O[1]-r*l*Math.sin(a)],w=2*Math.PI/n,L=[...Array(n)].map((_,i)=>P(w*i+(G?Math.PI/6:Math.PI/4),1)),sh=G?1/Math.sqrt(3):q,Q=[...Array(n)].map((_,i)=>P(w*i,sh));
  g.poly(L,'mist','line',1.5);const a=w/2;const A=P(a,1),B=P(-a,1),b=P(0,sh);g.line(...P(Math.PI/2,1.12),...P(-Math.PI/2,1.12),'line',1.5,1);g.line(...A,...B,'gold',2.5);L.forEach(p=>g.circle(...p,5,'purple'));Q.forEach(p=>g.circle(...p,4,'muted'));g.arrow(...O,...A,'purple',2.5);g.arrow(...O,...B,'purple',2.5);g.arrow(...O,...b,'teal',3);
  if(G)g.circle((A[0]+B[0])/2,(A[1]+B[1])/2,4,'gold');g.text(A[0]+13,A[1]-9,'α','purple',16);g.text(B[0]+18,B[1]+11,'−α′','purple',16);g.text(b[0]-10,b[1]-13,'β','teal',16);
  out(G?'G₂: m = 3. The midpoint of α and −α′ is the gold point. The short root β is 2/3 of it.':'B₂: m = 2. The short root β is exactly the midpoint of the long roots α and −α′.')};
 const p=t.pick('Type',['B2','G2'],v=>{k=v;go()});p.value=k;out=t.say();go();
});
widget('dual','Simple roots and their dual basis',t=>{
 const c=t.canvas(232);let [ty,a,b]=at(t,'A2',1,0),out;const go=()=>{const g=c.clear(),an={'A1×A1':90,A2:120,B2:135}[ty]*Math.PI/180,l1=ty==='B2'?1:1,l2=ty==='B2'?Math.SQRT2:1,s=46,O=[170,126],P=([x,y])=>[O[0]+s*x,O[1]-s*y],B=[[l1,0],[l2*Math.cos(an),l2*Math.sin(an)]],D=B[0][0]*B[1][1]-B[0][1]*B[1][0],U=[[B[1][1]/D,-B[1][0]/D],[-B[0][1]/D,B[0][0]/D]];
  const p=[-(a*U[0][0]+b*U[1][0]),-(a*U[0][1]+b*U[1][1])].map(x=>x/(ty==='B2'?1:2)*1.0);B.forEach((v,i)=>{g.arrow(...P([0,0]),...P(v),'purple',3);g.text(P(v)[0]+(i?-14:14),P(v)[1]-4,'β'+sub[i+1],'purple',15)});U.forEach((v,i)=>{g.arrow(...P([0,0]),...P(v),'gold',2.5);g.text(P(v)[0]+(i?14:12),P(v)[1]+(i?-8:10),'b'+sub[i+1],'gold',15)});
  if(a||b){g.arrow(...P([0,0]),...P(p),'teal',4);g.text(P(p)[0]-12,P(p)[1]+10,'p','teal',17)}
  out('s₁ = '+a+', s₂ = '+b+'. The simple roots form an angle of '+Math.round(an*180/Math.PI)+'°, the dual vectors one of '+Math.round(180-an*180/Math.PI)+'°. So the dual vectors never point away from each other, and p = −d(s₁b₁ + s₂b₂) lies opposite to them.')};
 const k=t.pick('Simple roots',['A1×A1','A2','B2'],v=>{ty=v;go()});k.value=ty;t.slider('s₁',0,2,a,v=>{a=v;go()});t.slider('s₂',0,2,b,v=>{b=v;go()});out=t.say();go();
});
steps('orbit','The average of mirror images',['A₂: the simple roots β₁ and β₂, and the polytope of all six roots.','The dual vector b₁ is perpendicular to β₂. The mirror of β₂ keeps b₁ in place.','The mirror sends β₁ to β₁ + β₂.','The midpoint of β₁ and its image is fixed by the mirror, so it lies on the line of b₁. It is b₁/|b₁|², here 3/4 of b₁, and it lies in the polytope.'],(i,g)=>{
 const O=[150,112],r=84,P=(a,l=1)=>[O[0]+r*l*Math.cos(a*Math.PI/180),O[1]-r*l*Math.sin(a*Math.PI/180)],b=2/Math.sqrt(3);g.poly([0,60,120,180,240,300].map(a=>P(a)),'mist','line',1.5);if(i>0){g.line(...P(30,1.45),...P(210,1.2),'line',1.5,1);g.arrow(...O,...P(30,b),'gold',3);g.text(P(30,b)[0]+14,P(30,b)[1]-10,'b₁','gold',16)}
 g.arrow(...O,...P(0),'purple',3);g.text(P(0)[0]+16,P(0)[1]+8,'β₁','purple',16);g.arrow(...O,...P(120),'purple',3);g.text(P(120)[0]-14,P(120)[1]-6,'β₂','purple',16);if(i>1){g.arrow(...O,...P(60),'teal',3);g.text(P(60)[0]+4,P(60)[1]-14,'β₁ + β₂','teal',14)}if(i>2){g.line(...P(0),...P(60),'teal',2);g.circle(...P(30,Math.sqrt(3)/2),6,'red')}
},226);
widget('square','Whole numbers and their squares',t=>{
 const c=t.canvas(150);let [a,b]=at(t,1,2),out;const go=()=>{const g=c.clear(),u=14;[[a,'s₁'],[b,'s₂']].forEach(([s,n],i)=>{const y=14+i*66;g.text(24,y+12,n,'ink',15);g.text(24,y+36,n+'²','ink',15);for(let k=0;k<s;k++)g.cell(50+k*u,y+2,u-2,18,'','gold');for(let k=0;k<s*s;k++)g.cell(50+k*u,y+26,u-2,18,'','teal')});
  out('s₁ + s₂ = '+(a+b)+' and s₁² + s₂² = '+(a*a+b*b)+'. For whole numbers the squares are never smaller. They are equal only if every s is 0 or 1.')};
 t.slider('s₁',0,4,a,v=>{a=v;go()});t.slider('s₂',0,4,b,v=>{b=v;go()});out=t.say();go();
});
widget('gap','The estimate against the true factor',t=>{
 const c=t.canvas(206);let [s]=at(t,3),out;const go=()=>{const g=c.clear(),Y=v=>160-66*v;g.line(40,Y(2),300,Y(2),'red',1.4,1);g.text(28,Y(2),'2','red',13);g.line(40,Y(1),300,Y(1),'muted',1.2,1);g.text(28,Y(1),'1','muted',13);g.line(40,160,300,160,'ink',1.3);
  [[[2*s-2,s],[2*s-2,s],'long root 2e₁'],[[2*s-1,s],[3*s-2,2*s],'short root e₁ + eₙ']].forEach(([L,T,n],i)=>{const x=64+i*126;[[L,'sand'],[T,i?'teal':'teal']].forEach(([v,k],j)=>{const h=66*v[0]/v[1];g.rect(x+j*48,160-h,42,Math.max(h,1),k,'none',2);g.text(x+j*48+21,Math.max(18,160-h-9),fr(...v),'ink',13)});g.text(x+45,178,n,'ink',12);g.text(x+21,194,'estimate','muted',10);g.text(x+69,194,'true','muted',10)});
  out('Cₙ with node '+s+' taken out. For the long root the estimate is exact. For the short root it is '+fr(2*s-1,s)+', but the true factor is '+fr(3*s-2,2*s)+'.')};
 t.slider('Node',2,8,s,v=>{s=v;go()});out=t.say();go();
});
widget('levels','Long roots on levels',t=>{
 const c=t.canvas(214);let [ty,s]=at(t,'E8',4),out,sl;const go=()=>{const S=sys(ty),g=c.clear(),N={};S.long().forEach(r=>{const k=S.co(r)[s-1];N[k]=(N[k]||0)+1});const top=Math.max(...Object.keys(N).map(Number)),m=Math.max(...Object.values(N)),h=180/(top+1);
  for(let k=0;k<=top;k++){const y=196-k*h-h*.5,w=210*(N[k]||0)/m;g.line(46,y+h*.32,312,y+h*.32,k?'line':'gold',k?1:3);if(N[k])g.rect(50,y-h*.28,Math.max(w,2),h*.56,k===1?'gold':k?'mint':'sand','none',2);g.text(28,y,k,'ink',14);g.text(56+w,y,N[k]||0,'ink',12,'start')}
  const sq=[12*S.f,S.L[s-1]*S.fs[s-1]];// (1/|ω|)² with |α|²=2
  out(name(ty)+', node '+s+'. Level k: the long roots whose coroot has the coefficient k at node '+s+'. Level 0 is the slice. Level 1 has the squared distance '+fr(...sq)+' (long roots have square length 2), and level k has k² times as much. The levels below 0 are the same again.')};
 const p=t.pick('Type',ALL,v=>{ty=v;s=Math.min(s,sys(ty).n);sl.max=sys(ty).n;sl.set(s);go()});p.value=ty;sl=t.slider('Node',1,sys(ty).n,s,v=>{s=v;go()});out=t.say();go();
});
widget('descend','Step down to level 1',t=>{
 const c=t.canvas(150);let [ty,s]=at(t,'E6',4),r,k,out,sl;const start=()=>{const S=sys(ty);r=S.long().reduce((a,b)=>b.reduce((x,y)=>x+y,0)>a.reduce((x,y)=>x+y,0)?b:a);k=0;go('The highest long root.')};
 const go=w=>{const S=sys(ty),g=c.clear(),C=S.co(r);dynkin(g,S,spots(S,40,54,240,38),{lab:i=>C[i],r:16,fill:i=>i===s-1?'gold':C[i]?'teal':'mist'});g.text(160,124,'sum '+C.reduce((a,b)=>a+b,0)+'   ·   level '+C[s-1],'ink',15);out(w+' The numbers are the coefficients of the coroot of α. The level is the gold number.'+(C[s-1]===1?' Level 1 is reached.':''))};
 const step=()=>{const S=sys(ty),C=S.co(r);if(C[s-1]===1)return start();const pos=S.L.map((_,i)=>i).filter(i=>S.ip(r,S.L.map((_,j)=>+(i===j)))>0),i=pos.find(x=>x!==s-1)??pos[0],a=2*S.ip(r,S.L.map((_,j)=>+(i===j)))/S.L[i];r=r.slice();r[i]-=a;k++;go('Step '+k+': one simple coroot less at node '+(i+1)+'.')};
 const p=t.pick('Type',['A4','B4','C4','D5','E6','E7','E8','F4','G2'],v=>{ty=v;s=Math.min(s,sys(ty).n);sl.max=sys(ty).n;sl.set(s);start()});p.value=ty;sl=t.slider('Node',1,sys(ty).n,s,v=>{s=v;start()});const q2=t.row();t.button('One step down',step,q2);t.button('Start again',start,q2);out=t.say();start();
});
steps('hyper','Make the slice larger',['The slice U is a line here. The long root α is outside. Its distance from U is the red line.','Add a root that keeps α outside. The slice grows to a plane H.','The distance from H is shorter than the distance from U, or equal. No root can be added any more without reaching α: H is a hyperplane.','The vector v is perpendicular to H. Turn the picture until v points along a fundamental weight. The distance stays the same.'],(i,g)=>{
 const P=(x,y,z)=>[120+70*x+34*y,150-26*y-74*z],O=P(0,0,0),a=[1.1,.9,1.05];if(i>0){g.poly([P(-.9,-1,0),P(1.9,-1,0),P(1.9,1.3,0),P(-.9,1.3,0)],'sand','gold',1.5,.8);g.text(...P(1.65,-.75,0),'H','gold',16)}g.line(...P(-.9,0,0),...P(1.9,0,0),'gold',4);g.text(P(-.9,0,0)[0]-10,P(-.9,0,0)[1],'U','gold',16);
 const A=P(...a);if(i===0)g.line(...A,...P(a[0],0,0),'red',3);else{g.line(...A,...P(a[0],0,0),'line',1.5,1);g.line(...A,...P(a[0],a[1],0),'red',3)}g.arrow(...O,...A,'purple',3.5);g.text(A[0]+12,A[1]-10,'α','purple',18);if(i>2){g.arrow(...O,...P(0,0,1.5),'teal',3.5);g.text(P(0,0,1.5)[0]-14,P(0,0,1.5)[1]+4,'v','teal',17)}
 g.text(304,206,i===0?'distance 1.38':'distance 1.05','red',14,'end')
},222);
widget('chamber','Turn a vector into the chamber',t=>{
 const c=t.canvas(226);let [a]=at(t,200),z=a,n=0,out,sl;const go=w=>{const g=c.clear(),O=[160,113],r=92,P=(x,l=1)=>[O[0]+r*l*Math.cos(x*Math.PI/180),O[1]-r*l*Math.sin(x*Math.PI/180)],arc=[O];for(let x=30;x<=90;x+=5)arc.push(P(x,1.05));g.poly(arc,'sand','none',0);[30,90,150].forEach(x=>g.line(...P(x,1.08),...P(x+180,1.08),'line',1.5,1));
  g.arrow(...O,...P(0,.8),'purple',3);g.text(P(0,.8)[0]+14,P(0,.8)[1]+10,'α₁','purple',15);g.arrow(...O,...P(120,.8),'purple',3);g.text(P(120,.8)[0]-14,P(120,.8)[1]-4,'α₂','purple',15);g.arrow(...O,...P(z,.95),'teal',4);g.text(...P(z,1.12),'v','teal',17);
  const u=Math.cos(z*Math.PI/180),v=Math.cos((z-120)*Math.PI/180),s=x=>Math.abs(x)<1e-9?'zero':x>0?'positive':'negative';out(w+' (v, α₁) is '+s(u)+', (v, α₂) is '+s(v)+'.'+(u>-1e-9&&v>-1e-9?' v is in the chamber (sand).'+(s(u)==='zero'||s(v)==='zero'?' It lies on an edge, so it points along a fundamental weight, and the line perpendicular to it contains roots.':''):''))};
 sl=t.slider('Direction of v in degrees',0,355,a,v=>{z=v;n=0;go('Start.')},5);const q2=t.row();t.button('Mirror of a simple root',()=>{const u=Math.cos(z*Math.PI/180),v=Math.cos((z-120)*Math.PI/180);if(u<-1e-9){z=((180-z)%360+360)%360;n++;go('Mirror of α₁, step '+n+'.')}else if(v<-1e-9){z=((60-z)%360+360)%360;n++;go('Mirror of α₂, step '+n+'.')}else go('Nothing to do.')},q2);out=t.say();go('Start.');
});
const FAM={A:[2,12],B:[2,12],C:[3,12],D:[4,12],E:[6,8],F:[4,4],G:[2,2]};
const closed=(t,n)=>t==='A'?n===2?[1,1]:[2*Math.ceil((n+1)/2)*Math.floor((n+1)/2)-(n+1),Math.ceil((n+1)/2)*Math.floor((n+1)/2)]:t==='B'?[2*n-3,n-1]:t==='C'?[2*n-2,n]:t==='D'?[2*n-5,n-2]:t==='E'?[[11,6],[23,12],[59,30]][n-6]:t==='F'?[11,6]:[3,2];
widget('table','The constant for every type',t=>{
 const c=t.canvas(214);let [f,n]=at(t,'E',8),out,sl;const go=()=>{const g=c.clear(),X=m=>44+(m-2)*26,Y=v=>186-160*(v-1);g.line(36,Y(2),314,Y(2),'red',1.5,1);g.text(24,Y(2),'2','red',13);g.line(36,Y(1),314,Y(1),'ink',1.3);g.text(24,Y(1),'1','ink',13);for(let m=2;m<=12;m++)g.text(X(m),200,m,'muted',11);
  Object.entries(FAM).forEach(([k,[a,b]])=>{for(let m=a;m<=b;m++){const [x,y]=closed(k,m);if(k!==f)g.circle(X(m),Y(x/y),3,'line')}});const [a,b]=FAM[f];let last;for(let m=a;m<=b;m++){const [x,y]=closed(f,m),p=[X(m),Y(x/y)];if(last)g.line(...last,...p,'teal',2);last=p;g.circle(...p,m===n?7:4.5,m===n?'gold':'teal')}
  const v=closed(f,n);g.text(X(n)+(n>8?-10:10),Y(v[0]/v[1])+(v[0]/v[1]>1.85?16:-14),fr(...v),'gold',15,n>8?'end':'start','700');out('κ('+f+[...String(n)].map(d=>sub[d]).join('')+') = '+fr(...v)+', and 2 − κ = '+fr(2*v[1]-v[0],v[1])+'. The rank is on the bottom line. Every value stays below 2.')};
 const p=t.pick('Family',Object.keys(FAM),v=>{f=v;n=Math.max(FAM[f][0],Math.min(FAM[f][1],n));sl.min=FAM[f][0];sl.max=FAM[f][1];sl.set(n);go()});p.value=f;sl=t.slider('Rank',...FAM[f],n,v=>{n=v;go()});out=t.say();go();
});
widget('arms','Three arms',t=>{
 const c=t.canvas(190);let [p,r,s]=at(t,2,3,5),out;const go=()=>{const g=c.clear(),O=[190,70],d=Math.min(30,150/Math.max(2,s-1)),e=Math.min(30,100/Math.max(2,r-1));const N=(k,dx,dy,col)=>{for(let j=1;j<k;j++){g.line(O[0]+dx*(j-1),O[1]+dy*(j-1),O[0]+dx*j,O[1]+dy*j,'line',2,j===1)}for(let j=1;j<k;j++)g.circle(O[0]+dx*j,O[1]+dy*j,8,col)};
  N(p,0,-27,'purple');N(r,e,0,'teal');N(s,-d,0,'blue');g.circle(...O,10,'white','gold',2.5);const a=r*s+p*s+p*r-p*r*s,b=p*r*s;g.text(160,118,`1/${p} + 1/${r} + 1/${s} − 1 = `+fr(a,b),'ink',18,'middle','700');g.text(160,146,a>0?'index of connection: '+a+', without the gold node: '+b:'not positive: no finite root system',a>0?'teal':'red',12.5);
  const n=p+r+s-2,ty=a>0?(p===2&&r===2?'D'+(s+2):p===2&&r===3?'E'+n:''):'';g.text(160,170,ty?'type '+ty+', κ = 2 − '+fr(a,b)+' = '+fr(2*b-a,b):'','gold',15);out('The arms are counted with the gold node. Without it there are chains with '+(p-1)+', '+(r-1)+' and '+(s-1)+' nodes, and their indices '+p+', '+r+', '+s+' multiply to '+b+'.')};
 t.slider('p',2,3,p,v=>{p=v;go()});t.slider('q',2,4,r,v=>{r=v;go()});t.slider('r',2,7,s,v=>{s=v;go()});out=t.say();go();
});
widget('pieces','Two pieces',t=>{
 const c=t.canvas(196);let [a,b]=at(t,'D4','E6'),out;const go=()=>{const g=c.clear();[a,b].forEach((ty,i)=>{const S=sys(ty),v=kap(ty),y=36+i*72;dynkin(g,S,spots(S,26,y,150,24),{r:9,off:S.best});g.text(206,y,name(ty),'ink',15,'start');g.text(246,y,fr(...v),i===(kap(a)[0]/kap(a)[1]>=kap(b)[0]/kap(b)[1]?0:1)?'gold':'muted',20,'start','700')});const A=kap(a),B=kap(b),m=A[0]/A[1]>=B[0]/B[1]?A:B;g.line(20,160,300,160,'line',1.3);g.text(160,178,'both together: κ = '+fr(...m),'gold',16,'middle','700');out('The pieces are perpendicular to each other. The larger of the two constants decides.')};
 const L=['A3','A5','B4','C4','D4','D5','E6','E7','E8','F4','G2'],p=t.pick('First',L,v=>{a=v;go()}),r=t.pick('Second',L,v=>{b=v;go()});p.value=a;r.value=b;out=t.say();go();
});
steps('known','What is known',['2019: Hopkins and Postnikov prove κ < 2 type by type and compute the values. For E₈ the value is 59/30.','2021: Cellini and Marietti reduce the bound to one inequality for each simple root. Its constant comes from fundamental weights of the smaller diagram.','2026: Li proves κ < 2 without any list of types (preprint). This is the answer to OPAC-018.','2027: this paper gives the exact number by the index of connection (not refereed). For E₈: 2 − 1/30.'],(i,g)=>{
 const X=v=>24+270*(v-1),L=[['D₄',1.5],['E₆',11/6],['E₇',23/12],['E₈',59/30]];g.line(X(1),96,X(2),96,'ink',2);g.text(X(1),116,'1','ink',14);g.text(X(2),116,'2','red',14);g.line(X(2),40,X(2),104,'red',2.5,1);L.forEach(([n,v],k)=>{g.line(X(v),90,X(v),102,'teal',3);g.text(X(v),78-(k===1?0:k===2?16:k===3?32:0),n,'teal',13)});
 const S=sys('E8'),P=spots(S,40,142,230,26);dynkin(g,S,P,{r:9,off:i===0?-1:3});g.text(160,196,['59/30','one node at a time','always below 2','2 − f(E₈)/(2·3·5) = 2 − 1/30'][i],'gold',16,'middle','700')
},214);
lesson({title:'From a projection to a diagram',scene:'known',frames:[0,1,2,3],question:'What decides the constant κ(Φ)?',options:['The node that leaves the largest index of connection, compared with the whole diagram','The number of roots','The Coxeter number'],correct:0,link:'The pictures below show the slice, the nearest root and the diagram.',next:['stretch','dist','minor']});
})();
