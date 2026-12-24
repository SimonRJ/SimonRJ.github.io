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
lesson({scene:'machine',frames:[0,1,2,4],title:'Read off a coefficient',question:'Which operation could create a negative number?',options:['D, because it subtracts','C, because it forgets a level','Neither subtracts'],correct:0,link:'The proof shows that even D never gives a negative number: each entry is a dimension.',next:['table','trip','square']});
})();
