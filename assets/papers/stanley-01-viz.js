// Pictures for the Stanley-01 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W,PI=Math.PI,sub='₀₁₂₃₄₅₆';
const S={'Tetrahedron':[[4,6,4],[1,1,1,1]],'Octahedron':[[6,12,8],[1,3,3,1]],'Icosahedron':[[12,30,20],[1,9,9,1]],'16-cell':[[8,24,32,16],[1,4,6,4,1]],'600-cell':[[120,720,1200,600],[1,116,486,116,1]],'5-dim. cross':[[10,40,80,80,32],[1,5,10,10,5,1]],'Cyclic, 8 corners':[[8,28,52,50,20],[1,3,6,6,3,1]]};
widget('lists','From face numbers to the h-list',t=>{
 const c=t.canvas(166);let k='Octahedron',out;const go=()=>{const g=c.clear(),[f,h]=S[k],m=Math.max(...h),b=Math.min(46,280/h.length),x=160-b*h.length/2;h.forEach((v,j)=>{const H=Math.max(3,104*v/m);g.rect(x+j*b+2,138-H,b-4,H,j<=(h.length-1)/2?'teal':'mint','none',3);g.text(x+j*b+b/2,129-H,v,'ink',12);g.text(x+j*b+b/2,152,'h'+sub[j],'muted',12)});const G=[1];for(let j=1;j<=(h.length-1)/2;j++)G.push(h[j]-h[j-1]);out('Faces: '+f.join(', ')+'. h-list: '+h.join(', ')+'. Steps up to the middle: '+G.join(', ')+'.')};
 t.pick('Sphere',Object.keys(S),v=>{k=v;go()}).value=k;out=t.say();go();
});
const binom=(n,k)=>{if(k<0||k>n)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-k+i)/i;return Math.round(r)};
widget('pile','The speed limit',t=>{
 const c=t.canvas(120);let a=4,k=2,out;const go=()=>{const g=c.clear(),up=[],dn=[];let r=a,i=k;while(r>0&&i>0){let n=i;while(binom(n+1,i)<=r)n++;dn.push([n,i]);up.push([n+1,i+1]);r-=binom(n,i);i--}const lim=up.reduce((s,[n,j])=>s+binom(n,j),0),m=Math.max(a,lim),row=(v,y,col,l)=>{const w=Math.min(18,250/Math.max(1,m));for(let j=0;j<v;j++)g.circle(54+w*(j+.5),y,Math.min(7,w*.42),col);g.text(6,y,l,'ink',12,'start')};row(a,34,'teal','deg. '+k);row(lim,82,'gold','deg. '+(k+1));out(a+' = '+dn.map(([n,j])=>'C('+n+','+j+')').join(' + ')+'. So at most '+up.map(([n,j])=>'C('+n+','+j+')').join(' + ')+' = '+lim+' of degree '+(k+1)+'.')};
 t.slider('How many',1,20,4,v=>{a=v;go()});t.slider('Degree',1,4,2,v=>{k=v;go()});out=t.say();go();
});
const Q=[[160,18],[232,84],[160,150],[88,84]];
steps('ring','The ring of a square',['Four corners, four variables. Joined corners may be multiplied.','Corners 1 and 3 are not joined, so x₁x₃ = 0. In the same way x₂x₄ = 0.','The sums of the coordinates are set to 0: x₁ − x₃ = 0 and x₂ − x₄ = 0.','So x₁² = x₁x₃ = 0. What is left: 1 | x₁, x₂ | x₁x₂. The sizes are 1, 2, 1.'],(i,g)=>{
 if(i===2){g.line(66,84,254,84,'line',1.4);g.line(160,4,160,164,'line',1.4)}
 if(i<3){Q.forEach((p,j)=>g.line(...p,...Q[(j+1)%4],'teal',2.6));if(i===1){g.line(...Q[0],...Q[2],'red',2,'5 5');g.line(...Q[1],...Q[3],'red',2,'5 5')}
  Q.forEach((p,j)=>g.node(...p,'x'+sub[j+1],i===2?(j%2?'purple':'gold'):'teal',15))}
 else{g.cell(130,16,60,30,'1','teal','white');g.cell(88,66,60,30,'x₁','gold','white');g.cell(172,66,60,30,'x₂','purple','white');g.cell(124,116,72,30,'x₁x₂','teal','white')}
},168);
scene('wobble','A frame that leans, and one that does not',24,(i,g)=>{
 const stiff=i>13,j=stiff?0:i,a=stiff?.12*Math.sin((i-14)*1.3)*Math.max(0,1-(i-14)/8):.62*Math.sin(j*PI/6.5),L=92,A=[102,150],B=[A[0]+L+14,150],s=stiff?a*.15:a,C=[B[0]+L*Math.sin(s),150-L*Math.cos(s)],D=[A[0]+L*Math.sin(s),150-L*Math.cos(s)];
 [[A,B],[B,C],[C,D],[D,A]].forEach(([p,q])=>g.line(...p,...q,stiff?'teal':'gold',5));if(stiff)g.line(...A,...C,'purple',5);[A,B,C,D].forEach(p=>g.circle(...p,7,'white','ink',2.4));g.line(70,162,250,162,'line',2);
 if(!stiff&&i)g.arrow(D[0]-36,D[1],D[0]-12,D[1],'red',2.6);if(stiff)g.arrow(D[0]-36,D[1],D[0]-12,D[1],'red',2.6);
 return i===0?'Four joints and four rods.':!stiff?'Four rods: 4 is less than 2·4 − 3 = 5. The frame can lean over.':'Five rods: 5 = 2·4 − 3. Two triangles, and the frame holds.';
},172);
const R5=k=>[0,1,2,3,4].map(j=>[160+66*Math.sin(j*2*PI/5),88-66*Math.cos(j*2*PI/5)])[k];
const six=[[60,130],[60,40],[130,85],[190,85],[260,40],[260,130]];
const L={'Two triangles, 3 links':{p:six,e:[[0,1],[1,2],[0,2],[3,4],[4,5],[3,5],[2,3],[1,4],[0,5]]},'Pentagon with 2 diagonals':{p:[0,1,2,3,4].map(R5),e:[[0,1],[1,2],[2,3],[3,4],[4,0],[0,2],[0,3]]},'Square full, one tail':{p:[[70,40],[170,40],[170,140],[70,140],[250,90]],e:[[0,1],[1,2],[2,3],[3,0],[0,2],[1,3],[2,4]],bad:[0,1,2,3]},'Six joints, crowded':{p:[[60,46],[150,46],[150,136],[60,136],[220,60],[272,120]],e:[[0,1],[1,2],[2,3],[3,0],[0,2],[1,3],[1,4],[4,5],[2,4]],bad:[0,1,2,3]},'All of three to three':{p:[[60,40],[160,40],[260,40],[60,140],[160,140],[260,140]],e:[[0,3],[0,4],[0,5],[1,3],[1,4],[1,5],[2,3],[2,4],[2,5]]}};
widget('laman','Count the rods in each group',t=>{
 const c=t.canvas(176);let k='Square full, one tail',show=0,out;const go=()=>{const g=c.clear(),{p,e,bad}=L[k];e.forEach(([a,b])=>{const x=show&&bad&&bad.includes(a)&&bad.includes(b);g.line(...p[a],...p[b],x?'red':'teal',x?5:4)});p.forEach((q,j)=>g.circle(...q,8,show&&bad&&bad.includes(j)?'rose':'white','ink',2.2));const n=p.length;out(show?(bad?'The red group has 4 joints and 6 rods, but 2·4 − 3 = 5. It is crowded, so another part is loose: this frame wobbles.':'No group is crowded. In general position this frame is stiff.'):n+' joints, '+e.length+' rods = 2·'+n+' − 3. Is it stiff?')};
 t.pick('Frame',Object.keys(L),v=>{k=v;show=0;go()}).value=k;t.button('Show the answer',()=>{show=1;go()},t.row());out=t.say();go();
});
widget('fit','Faces per face one size smaller',t=>{
 const c=t.canvas(150);let n=8,k='edges on a ball',out;const go=()=>{const g=c.clear(),flat=k==='edges on a ball',F=m=>flat?[m,3*m-6]:[m*(m-1)/2,10+6*(m-5)+4*binom(m-4,2)],B=flat?3:4,X=m=>40+264*(m-6)/54,Y=r=>132-(r/B)*104;g.line(40,132,308,132,'ink',1.5);g.line(40,Y(B),308,Y(B),'red',2,'6 4');g.text(34,Y(B),B,'red',13,'end');let d='';for(let m=6;m<=60;m++){const [a,b]=F(m);d+=(d?'L':'M')+X(m)+' '+Y(b/a)}g.path(d,'teal',3);const [a,b]=F(n);g.circle(X(n),Y(b/a),6,'gold');g.text(300,144,'corners','muted',11,'end');out(n+' corners: '+b+(flat?' edges':' triangles')+' and '+a+(flat?' corners':' edges')+'. Ratio '+(b/a).toFixed(3)+', always below '+B+'.')};
 t.pick('Count',['edges on a ball','triangles in 4-dim. space'],v=>{k=v;go()}).value=k;t.slider('Corners',6,60,8,v=>{n=v;go()});out=t.say();go();
});
widget('biased','Four points and one determinant',t=>{
 const c=t.canvas(184);let a=150,out;const go=()=>{const g=c.clear(),P=[0,100,a,285].map(x=>[Math.cos(x*PI/180),Math.sin(x*PI/180)]),o=[112,92],q=p=>[o[0]+70*p[0],o[1]-70*p[1]],D=(i,j)=>P[i][0]*P[j][1]-P[i][1]*P[j][0];g.line(20,92,206,92,'line',1.3,'4 4');P.forEach((p,j)=>g.line(...q(p),...q(P[(j+1)%4]),'teal',2.6));P.forEach((p,j)=>{g.line(...o,...q(p),j%2?'line':'gold',1.8);g.node(...q(p),j+1,j%2?'purple':'gold',12)});const s=-D(0,2)/(D(0,1)*D(1,2)),r=-D(2,0)/(D(2,3)*D(3,0)),bar=(x,v,l)=>{const H=Math.max(-66,Math.min(66,46*v));g.rect(x,H>0?92-H:92,24,Math.max(2,Math.abs(H)),Math.abs(v)<.02?'red':'purple','none',2);g.text(x+12,176,l,'ink',11)};g.line(224,92,312,92,'ink',1.4);bar(234,s,'x₂²');bar(278,r,'x₄²');out(Math.abs(D(0,2))<.01?'Points 1 and 3 are on one line through the origin: both numbers are 0, and x₂ has no partner.':'The numbers for x₂² and x₄² are '+s.toFixed(2)+' and '+r.toFixed(2)+'. Neither is 0, so the pairing works.')};
 t.slider('Angle of point 3',115,245,150,v=>{a=v;go()},5);out=t.say();go();
});
steps('poles','One formula from two poles',['The sphere Σ, drawn as a circle seen from the side.','Two poles n and s, each joined to all of Σ. This is the suspension S.','The poles are not joined to each other: xₙ·xₛ = 0.','The last sum says xₙ + c·xₛ + ℓ = 0. Here ℓ holds the heights of the corners of Σ.','Multiply by xₙ: xₙ² = −ℓ·xₙ. The square of the pole is the height map.'],(i,g)=>{
 const P=[0,1,2,3,4,5].map(j=>{const a=j*PI/3+.3;return [118+66*Math.cos(a),92+15*Math.sin(a)-(i>=3?[8,-9,12,-6,10,-12][j]:0)]}),n=[118,16],s=[118,168];
 if(i)P.forEach(p=>{g.line(...p,...n,'gold',1.6);g.line(...p,...s,'purple',1.6)});P.forEach((p,j)=>g.line(...p,...P[(j+1)%6],'teal',3));P.forEach(p=>g.circle(...p,4,'teal'));if(i>=3)P.forEach(p=>g.line(p[0],92,...p,'red',2));
 if(i){g.node(...n,'n','gold',11);g.node(...s,'s','purple',11)}if(i===2)g.path('M129 16 C214 40 214 144 129 168','red',2,'none','5 5');
 const T=['','','xₙ xₛ = 0','xₙ + c xₛ + ℓ = 0','xₙ² = −ℓ xₙ'][i];if(T)g.text(256,92,T,i===4?'teal':'ink',i===3?13:16,'middle',700);
},184);
scene('mix','A lost direction is rescued',18,(i,g)=>{
 const phase=i<7?0:1,s=phase?0:i/6,e=phase?Math.min(1,(i-7)/9):0,o=[60,96],P=[160,96],T=([x,y])=>phase?[x+e*.25*y,e*.62*y]:[x,y*(1-s)],pt=(a)=>{const [x,y]=T(a);return [P[0]+30*x,P[1]-30*y]};
 for(let k=-2;k<=2;k++){g.line(...pt([k,-2]),...pt([k,2]),'gold',1.8);g.line(...pt([-2,k]),...pt([2,k]),'teal',1.8)}
 g.arrow(...pt([0,0]),...pt([1.9,0]),'teal',3.4);if(s<.95||e>.05)g.arrow(...pt([0,0]),...pt([0,1.9]),'gold',3.4);g.circle(...P,4,'ink');g.text(20,20,phase?'α + ε·β':'α','ink',16,'start',700);g.text(20,40,phase?'ε = '+(e*.62).toFixed(2):'','muted',12,'start');
 return i===0?'The plane before the map α.':i<6?'The map α presses the plane flat.':i<8?'All gold arrows have become 0. This direction is lost.':i<18?'A small part of β is mixed in. It sends the gold direction to a new place.':'The mix loses nothing: α and β do not lose the same direction.';
},186);
steps('peel','Corner after corner',['A sphere, seen from outside. No corner has been treated.','The first corner w. Its link is the circle around it.','The next corner. The part of its link that was already treated is an arc.','One more. Again it is an arc. The part treated so far is a disk.','In a good order this goes on to the end. The last link is treated completely.'],(i,g)=>{
 const N=[[160,90]],a=[];for(let j=0;j<6;j++)N.push([160+44*Math.cos(j*PI/3),90+40*Math.sin(j*PI/3)]);for(let j=0;j<6;j++)N.push([160+92*Math.cos((j+.5)*PI/3),90+78*Math.sin((j+.5)*PI/3)]);
 const T=[];for(let j=0;j<6;j++){const n=(j+1)%6;T.push([0,1+j,1+n],[1+j,1+n,7+j],[1+n,7+j,7+n])}
 const order=[0,1,2,3],done=i===4?[...Array(13).keys()]:order.slice(0,i);T.forEach(t=>{const d=t.some(v=>done.slice(0,i===4?13:-1).includes(v)),cur=i&&i<4&&t.includes(order[i-1]);g.poly(t.map(v=>N[v]),cur?'sand':d?'mint':'white','line',1.6)});
 if(i&&i<4){const w=order[i-1];T.filter(t=>t.includes(w)).forEach(t=>{const [p,q]=t.filter(v=>v!==w);g.line(...N[p],...N[q],'purple',4);})}
 N.forEach((p,j)=>g.circle(...p,done.includes(j)?6:3.5,i&&i<4&&j===order[i-1]?'gold':done.includes(j)?'teal':'muted'));
},180);
steps('rail','Tracks, wall and double',['A thin shape Δ inside the sphere. The order of its corners may be bad.','Lay extra tracks with bridges and tunnels. Now the corners have a good order.','Thicken the tracks to a wall U with a rim.','Join two copies of the wall along the rim. This closed wall is tested corner by corner.'],(i,g)=>{
 const P=[[52,120],[108,48],[164,118],[220,46],[272,112]],E=[[0,1],[1,2],[2,3],[3,4]],X=[[0,2],[1,3],[2,4]];
 const B=(p,q,s)=>{const mx=(p[0]+q[0])/2,my=(p[1]+q[1])/2+s;return 'M'+p+' Q'+mx+' '+my+' '+q};
 g.rect(14,8,292,158,'none','line',16);
 if(i>=2)[...E.map(([a,b])=>['M'+P[a]+' L'+P[b]]),...X.map(([a,b],j)=>[B(P[a],P[b],j===1?-34:36)])].forEach(([d])=>{g.path(d,i===3?'purple':'gold',i===3?26:20);});
 if(i>=2)[...E.map(([a,b])=>['M'+P[a]+' L'+P[b]]),...X.map(([a,b],j)=>[B(P[a],P[b],j===1?-34:36)])].forEach(([d])=>g.path(d,i===3?'lilac':'sand',i===3?20:14));
 if(i>=1)X.forEach(([a,b],j)=>g.path(B(P[a],P[b],j===1?-34:36),'gold',3,'none',i===1?'7 4':undefined));
 E.forEach(([a,b])=>g.line(...P[a],...P[b],'teal',3.4));P.forEach((p,j)=>i?g.node(...p,j+1,'teal',11):g.circle(...p,6,'teal'));
},174);
lesson({scene:'mix',frames:[0,6,11,18],title:'How to lose nothing',question:'When does a small push by β rescue what α has lost?',options:['When β sends the lost direction to a new place','When β is very large','Always'],correct:0,link:'This is the mixing lemma. The biased pairing checks its condition at each corner.',next:['mix','poles','biased']});
})();
