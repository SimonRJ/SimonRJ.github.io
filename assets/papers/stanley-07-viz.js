// Pictures for the Stanley-07 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const O=[[70,14],[214,14],[214,158],[70,158]],I=[[108,52],[176,52],[176,120],[108,120]],V=[...O,...I];
const ED=[];for(let i=0;i<4;i++){ED.push([i,(i+1)%4],[4+i,4+(i+1)%4],[i,4+i])}
const mid=(a,b)=>[(a[0]+b[0])/2,(a[1]+b[1])/2];
function cube(g,o={}){ED.forEach(([a,b],j)=>g.line(...V[a],...V[b],o.edge?.(j,a,b)||'teal',o.wide?.(j,a,b)||2));V.forEach((p,j)=>o.dot===false||g.circle(...p,o.r||4,o.corner?.(j)||'teal'))}
steps('stairs','Climbing on a cube',['A cube, flattened. The outer square is one of the six faces.','Level 1: choose one of the 8 corners.','Level 2: choose one of the 3 edges at this corner.','Level 3: choose one of the 2 squares at this edge. This gives 8 × 3 × 2 = 48 full staircases.'],(i,g)=>{
 if(i>2)g.poly([V[0],V[1],V[5],V[4]],'sand');cube(g,{edge:(j,a,b)=>i>1&&a===0&&b===4?'purple':'line',wide:(j,a,b)=>i>1&&a===0&&b===4?5:2,corner:()=>'line'});if(i>0)g.circle(...V[0],8,'gold');
 ['corner','edge','square'].forEach((s,j)=>{if(i>j)g.text(268,56+j*28,s,['gold','purple','gold'][j],14)});
},172);
const T={'Hexagon':[2,{cc:1,d:4}],'Tetrahedron':[3,{ccc:1,dc:2,cd:2}],'Square pyramid':[3,{ccc:1,dc:3,cd:3}],'Cube':[3,{ccc:1,dc:6,cd:4}],'Octahedron':[3,{ccc:1,dc:4,cd:6}],'Hexagonal prism':[3,{ccc:1,dc:10,cd:6}],'4-dim. cube':[4,{cccc:1,dcc:14,cdc:16,ccd:6,dd:20}],'Pyramid over a cube':[4,{cccc:1,dcc:7,cdc:11,ccd:5,dd:10}]};
widget('table','The cd-index of a solid',t=>{
 const c=t.canvas(150);let k='Cube',out;const go=()=>{const g=c.clear(),[n,r]=T[k],w=Object.keys(r),m=Math.max(...Object.values(r));w.forEach((s,j)=>{const y=12+j*27;let x=14;for(const q of s){g.cell(x,y,q==='c'?16:32,20,q,q==='c'?'teal':'purple','white',13);x+=q==='c'?18:34}g.rect(100,y+2,Math.max(3,170*r[s]/m),16,'sand','none',3);g.text(106+170*r[s]/m,y+10,r[s],'ink',14,'start',700)});
  const full=w.reduce((s,x)=>s+r[x]*2**x.length,0);out(k+': '+w.map(s=>(r[s]===1?'':r[s]+' ')+s).join(' + ')+'. With all t = 1 this gives '+full+', the number of full staircases.')};
 t.pick('Solid',Object.keys(T),v=>{k=v;go()}).value=k;out=t.say();go();
});
const ham=[[0,1],[1,2],[2,3],[3,7],[7,6],[6,5],[5,4],[4,0]],isH=(a,b)=>ham.some(([x,y])=>x===a&&y===b||x===b&&y===a);
steps('trip','A round trip on the cube',['Start at a corner and walk along edges.','Eight edges visit all eight corners once and lead back to the start. This is a polygon with 8 corners: cc + 6 d.','Four edges are left out. Each of them adds one cd. Together: ccc + 6 dc + 4 cd.'],(i,g)=>{
 cube(g,{edge:(j,a,b)=>i===0?(a===0&&b===1?'gold':'line'):isH(a,b)?'gold':i===2?'purple':'line',wide:(j,a,b)=>i&&isH(a,b)?4:i===2?4:a===0&&b===1&&i===0?4:2,corner:j=>j===0?'gold':'teal'});
 if(i>0)g.text(268,60,'8 edges','gold',14);if(i>1)g.text(268,90,'4 left out','purple',14);
},172);
steps('machine','C and D at work on the cube',['The table 1: each square, edge and corner has the number 1, and so has the empty face.','The letter c at the end of dc: forget the squares.','Now the letter d. Forget the edges too. Above the empty face: 8 corners minus 1 gives E = 7, and minus 1 leaves 6. So dc has the coefficient 6.','The word cd starts with d. Forget the squares. E at a corner: 3 edges minus the corner itself, 3 − 1 = 2. Subtract 1: each corner keeps 1.','For the empty face: 12 − 8 + 1 = 5. Subtract 1 and get 4. The letter c only forgets the corners. So cd has the coefficient 4.'],(i,g)=>{
 const sq=i===0,ed=i<2,co=i<2||i===3;cube(g,{edge:()=>ed?'teal':'line',dot:false});
 if(sq)[[142,32],[142,140],[89,86],[195,86],[142,86],[232,86]].forEach(p=>g.node(...p,'1','gold',9.5));
 if(ed)ED.forEach(([a,b])=>{const p=mid(V[a],V[b]);g.node(...p,'1','purple',8)});
 V.forEach(p=>co?g.node(...p,'1','teal',9.5):g.circle(...p,3.5,'line'));
 g.text(280,120,'empty face','muted',11.5);g.node(280,144,i<2||i===3?(i===3?'?':'1'):i===2?'6':'4',i===2||i===4?'red':'ink',14);
 g.text(280,24,['start','c','d, then c','d','c, then d'][i],'ink',13);
},172);
steps('square','Why the maps fit',['Four levels meet here: π on level m + 1, two faces σ and σ′ on level m, and τ on level m − 1.','To build the map for σ, go up to π, use φ, and come down again.','For τ there are two ways through π: by σ and by σ′. They have opposite signs, so together they give 0. The maps fit.'],(i,g)=>{
 const p=[160,24],a=[84,84],b=[236,84],t=[160,144];[[p,a],[p,b],[a,t],[b,t]].forEach(([x,y],j)=>g.arrow(...x,...y,i===2?(j%2?'red':'teal'):'line',i===2?3:2,18));
 if(i===1){g.arrow(...a,...p,'gold',3,18);g.arrow(...p,...a,'gold',3,18);g.text(196,14,'φ','gold',17)}
 g.node(...p,'π','gold',16);g.node(...a,'σ','teal',16);g.node(...b,'σ′','teal',16);g.node(...t,'τ','purple',16);if(i===2){g.text(92,120,'+','teal',20);g.text(228,120,'−','red',20)}
},166);
{ // ---- second pass ----
const mn=x=>(''+x).replace('-','−'),FS={Tetrahedron:['123','124','134','234'],Cube:['1234','5678','1265','2376','3487','4158'],Octahedron:['123','134','145','152','623','634','645','652'],'Square pyramid':['1234','125','235','345','415'],'Triangular prism':['123','456','1254','2365','3146']};
const LAT={};for(const k in FS){const F=FS[k].map(s=>[...s]),E=new Set();F.forEach(f=>f.forEach((a,i)=>E.add([a,f[(i+1)%f.length]].sort().join(''))));LAT[k]=[[''],[...new Set(F.flat())],[...E],FS[k]]}
const inn=(a,b)=>[...a].every(v=>b.includes(v)),fS=(L,S)=>{let cnt=null,prev;for(const l of S){const now=L[l].map((x,j)=>cnt?L[prev].reduce((s,y,i)=>s+(inn(y,x)?cnt[i]:0),0):1);cnt=now;prev=l}return cnt?cnt.reduce((a,b)=>a+b,0):1};
const SUB=[[],[1],[2],[3],[1,2],[1,3],[2,3],[1,2,3]],hS=(L,T)=>SUB.filter(S=>S.every(x=>T.includes(x))).reduce((s,S)=>s+((T.length-S.length)%2?-1:1)*fS(L,S),0),nS=S=>S.length?'{'+S.join(',')+'}':'∅';
widget('stops','Choose the floors where you stop',t=>{
 const c=t.canvas(170);let k='Cube',S=[1,3],out;const go=()=>{const g=c.clear(),L=LAT[k];[3,2,1].forEach((l,j)=>{const y=18+j*50,on=S.includes(l);g.cell(20,y,130,36,L[l].length+' '+['','corners','edges','faces'][l],on?['','teal','purple','gold'][l]:'mist',on?'white':'muted',14)});const s=[...S].sort();for(let i=0;i+1<s.length;i++){const a=s[i],b=s[i+1];g.arrow(168,36+(3-a)*50,168,36+(3-b)*50,'ink',3.5)}g.text(238,60,'staircases','muted',13);g.text(238,92,fS(L,s),'red',34,'middle',700);out('f with S = '+nS(s)+' is '+fS(L,s)+' for the '+k.toLowerCase()+'. '+(s.length===3?'Four staircases for each edge: two ends and two sides.':s.length===0?'There is one way to stop nowhere.':''))};
 t.pick('Solid',Object.keys(FS),v=>{k=v;go()}).value=k;const r=t.row();[1,2,3].forEach(l=>t.button('Floor '+l,()=>{S=S.includes(l)?S.filter(x=>x!==l):[...S,l];go()},r));out=t.say();go();
});
widget('hmirror','The mirror in the h numbers',t=>{
 const c=t.canvas(176);let k='Cube',out;const go=()=>{const g=c.clear(),L=LAT[k],P=[[[],[1,2,3]],[[1],[2,3]],[[2],[1,3]],[[3],[1,2]]];P.forEach(([A,B],j)=>{const y=12+j*41,a=hS(L,A),b=hS(L,B),m=60/Math.max(...P.map(p=>hS(L,p[0])));g.text(30,y+14,nS(A),'ink',13);g.text(290,y+14,nS(B),'ink',13);g.rect(140-a*m,y,a*m,28,'teal','none',3);g.rect(180,y,b*m,28,'purple','none',3);g.text(160,y+14,a,'ink',15,'middle',700)});out('The floors on the left are those visited, on the right the others. Both sides always have the same number. For the '+k.toLowerCase()+': '+P.map(p=>hS(L,p[0])).join(', ')+'.')};
 t.pick('Solid',Object.keys(FS),v=>{k=v;go()}).value=k;out=t.say();go();
});
widget('build','Build the polynomial from words',t=>{
 const M=['1','t₁','t₂','t₃','t₁t₂','t₁t₃','t₂t₃','t₁t₂t₃'],W3={ccc:[1,1,1,1,1,1,1,1],dc:[0,1,1,0,0,1,1,0],cd:[0,0,1,1,1,1,0,0]};const c=t.canvas(176);let k='Cube',b=0,q=0,out;const go=()=>{const g=c.clear(),L=LAT[k],H=SUB.map(S=>hS(L,S)),mx=Math.max(...H,1+b+q),u=112/mx;let ok=true;M.forEach((m,i)=>{const x=10+i*38.5;let y=138;[[1,'ccc','muted'],[b,'dc','teal'],[q,'cd','purple']].forEach(([n,w,col])=>{const v=n*W3[w][i]*u;if(v){y-=v;g.rect(x,y,28,v,col,'white',1)}});const got=1+b*W3.dc[i]+q*W3.cd[i];if(got!==H[i])ok=false;g.line(x-3,138-H[i]*u,x+31,138-H[i]*u,'red',3);g.text(x+14,152,m,'ink',11);g.text(x+14,168,got,got===H[i]?'teal':'red',12.5)});out('ccc + '+b+' dc + '+q+' cd. '+(ok?'All eight numbers of the '+k.toLowerCase()+' are hit.':'The red marks are the numbers to reach. Not all are hit yet.'))};
 const s=t.pick('Solid',Object.keys(FS),v=>{k=v;go()});s.value=k;t.slider('dc (green)',0,8,b,v=>{b=v;go()});t.slider('cd (purple)',0,8,q,v=>{q=v;go()});out=t.say();go();
});
widget('ngon','The index of a polygon',t=>{
 const c=t.canvas(170);let n=5,out;const go=()=>{const g=c.clear(),P=[...Array(n)].map((_,i)=>[90+66*Math.sin(2*Math.PI*i/n),84-66*Math.cos(2*Math.PI*i/n)]);if(n>2)g.poly(P,'mint','teal',3);else g.path('M90 18Q40 84 90 150Q140 84 90 18','teal',3,'mint');P.forEach(p=>g.circle(...p,6,'gold'));g.text(236,34,'corners: '+n,'gold',14);g.text(236,60,'sides: '+n,'teal',14);g.text(236,86,'pairs: '+2*n,'ink',14);g.text(236,128,'cc'+(n>2?' + '+(n-2)+' d':''),'purple',20,'middle',700);out('h = '+(n-1)+' at t₁ and at t₂. cc gives 1 of it, so d must give '+(n-2)+'.'+(n===2?' A figure with two corners has no d at all.':''))};
 t.slider('Corners',2,12,n,v=>{n=v;go()});out=t.say();go();
});
widget('euler','Alternating sum above a face',t=>{
 const c=t.canvas(170);let k='Cube',l=0,out;const go=()=>{const g=c.clear(),L=LAT[k],s=L[l][0],N=[];for(let j=3;j>=l;j--)N.push([j,L[j].filter(x=>inn(s,x)).length]);let tot=0;N.forEach(([j,n],i)=>{const sg=(3-j)%2?-1:1;tot+=sg*n;const y=12+i*38;g.cell(20,y,130,30,n+' '+['empty face','corner','edge','face'][j]+(n>1?'s':''),['muted','teal','purple','gold'][j],'white',14);g.text(180,y+15,sg>0?'+':'−',sg>0?'teal':'red',24,'middle',700);g.text(215,y+15,n,'ink',18)});g.line(170,12+N.length*38-2,240,12+N.length*38-2,'ink',2);g.text(276,80,'= '+tot,'red',24,'middle',700);out('Start at '+['the empty face','a corner','an edge','a face'][l]+' of the '+k.toLowerCase()+'. Add with alternating signs: always 1.'+(l===0?' This is Euler’s formula '+L[3].length+' − '+L[2].length+' + '+L[1].length+' − 1 = 1.':''))};
 t.pick('Solid',Object.keys(FS),v=>{k=v;go()}).value=k;t.pick('Start at',[[0,'the empty face'],[1,'a corner'],[2,'an edge'],[3,'a face']],v=>{l=+v;go()}).value=l;out=t.say();go();
});
widget('run','Run the machine yourself',t=>{
 const c=t.canvas(176);let k='Cube',w='dc',s=0,out;const go=()=>{const g=c.clear(),L=LAT[k];let f=L.map(r=>r.map(()=>1)),hist=[f],notes=['The table 1: each face carries the number 1.'];[...w].reverse().forEach(q=>{let a=f.slice(0,-1);notes.push('The letter '+q+': forget the top level.');hist.push(a);if(q==='d'){const m=a.length-1,e=a.map((r,l)=>r.map((_,i)=>{let z=0;for(let j=l;j<=m;j++)L[j].forEach((x,n)=>{if(inn(L[l][i],x))z+=((m-j)%2?-1:1)*a[j][n]});return z-a[l][i]}));a=e.slice(0,-1);hist.push(a);notes.push('Still the letter d: take E minus 1. The new top level is 0 and goes too.')}f=a});const at=Math.min(s,hist.length-1),h=hist[at];[3,2,1,0].forEach((l,j)=>{const y=10+j*41;g.text(8,y+15,['empty face','corners','edges','faces'][l],'muted',12,'start');if(h[l]){const n=h[l].length,z=Math.min(26,226/n);h[l].forEach((v,i)=>g.cell(88+i*z,y,z-2,28,z<16?(v>9?'':v):v,['red','teal','purple','gold'][l],'white',z<20?10:14))}else g.text(100,y+15,'forgotten','line',12,'start')});out('Step '+at+' of '+(hist.length-1)+'. '+notes[at]+(at===hist.length-1?' What is left on the empty face is the coefficient of '+w+': '+h[0][0]+'.':''))};
 t.pick('Solid',Object.keys(FS),v=>{k=v;s=0;go()}).value=k;t.pick('Word',['dc','cd','ccc'],v=>{w=v;s=0;go()}).value=w;const r=t.row();t.button('Next step',()=>{s++;go()},r);t.button('Start again',()=>{s=0;go()},r);out=t.say();go();
});
steps('row','The row at a corner of a cube',['A corner of the cube, seen from above: three squares and three edges meet here.','Place spaces side by side: three lines for the squares, three for the edges, one for the corner.','Each square passes its number to its two edges with opposite signs, and each edge to the corner.','The numbers (1, 1, 1) on the squares cancel on every edge. Only their multiples go to 0: a space of dimension 1.','The signed sum of the dimensions gives the same: 3 − 3 + 1 = 1.'],(i,g)=>{
 const O=[76,88],A=[-90,30,150].map(a=>[O[0]+62*Math.cos(a*Math.PI/180),O[1]+62*Math.sin(a*Math.PI/180)]),K=['mint','sand','lilac'];A.forEach((p,j)=>{const q=A[(j+1)%3],r=[p[0]+q[0]-O[0],p[1]+q[1]-O[1]];g.poly([O,p,r,q],K[j],'line',1.5);if(i>=3)g.text((O[0]+r[0])/2,(O[1]+r[1])/2,'1','ink',16,'middle',700)});A.forEach(p=>g.line(...O,...p,'purple',4));g.circle(...O,8,'teal');if(i>0){[['squares',3,'gold'],['edges',3,'purple'],['corner',1,'teal']].forEach(([s,n,c],j)=>{const x=178+j*56;for(let m=0;m<n;m++)g.rect(x-16,40+m*24,32,18,c,'none',3);g.text(x,124,s,c,11.5);g.text(x,146,i>3?['3','−3','+1'][j]:'dim '+n,'ink',i>3?18:12.5);if(i>1&&j<2)g.arrow(x+18,73,x+38,73,'ink',2)});if(i===4)g.text(234,168,'= 1','red',18,'middle',700)}
},178);
widget('kernel','The kernel of a map',t=>{
 const c=t.canvas(176);let a=1,b=1,x=1,y=1,out;const go=()=>{const g=c.clear(),O=[90,88],u=20;g.line(10,88,170,88,'line',1);g.line(90,8,90,168,'line',1);const n=Math.hypot(a,b)||1;if(a||b)g.line(O[0]-b/n*76,O[1]-a/n*76,O[0]+b/n*76,O[1]+a/n*76,'gold',5);else g.rect(12,10,156,156,'sand','none',0);g.arrow(...O,O[0]+x*u,O[1]-y*u,'purple',3.5);const v=a*x+b*y;g.arrow(182,88,212,88,'ink',2);g.line(262,10,262,166,'line',2);g.circle(262,88-v*8,8,v===0?'gold':'teal');g.text(290,88-v*8,mn(v),'ink',15);g.text(262,88,'–','ink',14);out('The map sends (x, y) to '+mn(a)+'·x + '+mn(b)+'·y. The vector ('+mn(x)+', '+mn(y)+') goes to '+mn(v)+'. Gold: everything that goes to 0. '+(a||b?'The map is onto the line, and the kernel has dimension 2 − 1 = 1.':'This map is not onto. So the subtraction rule cannot be used.'))};
 t.slider('Map: a',-2,2,a,v=>{a=v;go()});t.slider('Map: b',-2,2,b,v=>{b=v;go()});t.slider('Vector: x',-3,3,x,v=>{x=v;go()});t.slider('Vector: y',-3,3,y,v=>{y=v;go()});out=t.say();go();
});
widget('positive','What positive definite means',t=>{
 const M={'x² + y²':[1,0,1],'2x² + 2xy + y²':[2,1,1],'x² − y²':[1,0,-1],'x² (no y)':[1,0,0]};const c=t.canvas(176);let k='x² + y²',th=30,out;const go=()=>{const g=c.clear(),[p,q,r]=M[k],O=[88,88],f=a=>{const X=Math.cos(a),Y=Math.sin(a);return p*X*X+2*q*X*Y+r*Y*Y};for(let d=0;d<360;d+=6){const a=d*Math.PI/180,v=f(a),l=16+Math.min(1,Math.abs(v)/2)*46;g.line(O[0]+14*Math.cos(a),O[1]-14*Math.sin(a),O[0]+l*Math.cos(a),O[1]-l*Math.sin(a),v>1e-9?'teal':v<-1e-9?'red':'gold',4)}const a=th*Math.PI/180;g.arrow(...O,O[0]+76*Math.cos(a),O[1]-76*Math.sin(a),'purple',3);const v=f(a);g.text(240,60,'number for','muted',13);g.text(240,78,'this direction','muted',13);g.text(240,110,mn(v.toFixed(2)),Math.abs(v)<.005?'gold':v>0?'teal':'red',26,'middle',700);out({ 'x² + y²':'Every direction gives a positive number. This form is positive definite.','2x² + 2xy + y²':'Not round, but positive in every direction. It is positive definite too.','x² − y²':'Some directions give negative numbers (red). Not positive definite.','x² (no y)':'Never negative, but the vertical direction gives 0. Not positive definite.'}[k])};
 t.pick('Form',Object.keys(M),v=>{k=v;go()}).value=k;t.slider('Direction',0,360,th,v=>{th=v;go()},5);out=t.say();go();
});
widget('fib','All words of a given length',t=>{
 const c=t.canvas(176);let n=4,out;const go=()=>{const g=c.clear(),W=m=>m<0?[]:m===0?['']:[...W(m-1).map(w=>w+'c'),...W(m-2).map(w=>w+'d')],L=W(n),cols=L.length>8?2:1,u=cols===2?16:Math.min(30,150/n);L.forEach((w,i)=>{const rows=Math.ceil(L.length/cols),h=Math.min(26,166/rows);let x=cols===2?20+Math.floor(i/rows)*155:80;const y=6+(i%rows)*h;for(const q of w){const z=q==='c'?u:2*u;g.cell(x,y,z-2,h-4,q,q==='c'?'teal':'purple','white',Math.min(13,h-6));x+=z}});out(L.length+' words for dimension '+n+': '+W(n-1).length+' end in c and '+W(n-2).length+' end in d. One coefficient is always 1. So '+(L.length-1)+' number'+(L.length===2?'':'s')+' determine all '+2**n+' staircase numbers.')};
 t.slider('Dimension',2,7,n,v=>{n=v;go()});out=t.say();go();
});
widget('zigzag','Orders that go up and down',t=>{
 const c=t.canvas(176);let n=4,j=0,out,L=[];const perms=a=>a.length<2?[a]:a.flatMap((x,i)=>perms([...a.slice(0,i),...a.slice(i+1)]).map(p=>[x,...p]));const go=()=>{L=perms([...Array(n)].map((_,i)=>i+1)).filter(p=>p.every((x,i)=>i===0||(i%2?x>p[i-1]:x<p[i-1])));j%=L.length;const g=c.clear(),p=L[j],P=p.map((v,i)=>[40+i*240/(n-1),156-(v-1)*136/(n-1)]);for(let i=0;i+1<n;i++)g.line(...P[i],...P[i+1],i%2?'purple':'teal',4);P.forEach((q,i)=>g.node(...q,p[i],'gold',15));out('Number '+(j+1)+' of '+L.length+': '+p.join(', ')+'. '+(n===4?'The five orders match the sum 1 + 2 + 2 = 5 for the tetrahedron.':n===5?'Sixteen orders, as the sum for the four-dimensional simplex.':n===6?'Sixty-one orders, as the sum for the five-dimensional simplex.':'Two orders, as the sum for the triangle: cc + d.'))};
 t.slider('How many numbers',3,6,n,v=>{n=v;j=0;go()});const r=t.row();t.button('Next order',()=>{j++;go()},r);out=t.say();go();
});
widget('four','Test the inequality in dimension 4',t=>{
 const D={'simplex':[5,10,30],'4-dim. cube':[16,24,96],'pyramid over a cube':[9,18,60],'pyramid over an octahedron':[7,20,60],'24-cell':[24,96,288]};const c=t.canvas(150);let k='simplex',out;const go=()=>{const g=c.clear(),[a,b,p]=D[k],R=2*a+2*b-4,m=230/p;g.rect(20,24,p*m,34,'teal','none',4);g.text(30,41,'pairs: '+p,'white',15,'start',700);g.rect(20,84,R*m,34,'purple','none',4);g.text(30,101,'2·'+a+' + 2·'+b+' − 4 = '+R,'white',14,'start',700);g.line(20+R*m,66,20+p*m,66,'red',4);g.text(286,66,p-R,'red',20,'middle',700);out('The '+k+' has '+a+' corners and '+b+' polygons. The surplus '+(p-R)+' is the coefficient of dd. It is never negative.')};
 t.pick('Solid',Object.keys(D),v=>{k=v;go()}).value=k;out=t.say();go();
});
}
lesson({scene:'machine',frames:[0,1,2,4],title:'Read off a coefficient',question:'Which operation could create a negative number?',options:['D, because it subtracts','C, because it forgets a level','Neither subtracts'],correct:0,link:'The proof shows that even D never gives a negative number: each entry is a dimension.',next:['table','trip','square']});
})();
