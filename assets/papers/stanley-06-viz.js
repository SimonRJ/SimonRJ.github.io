// Pictures for the Stanley-06 explanation. The face data matches checks/stanley_06.py.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const X='1249 1269 1569 1589 1489 1458 1457 4578 1256 0125 0256 0123 1234 1347'.split(' ');
const seam='0234678';
const P={a:[70,140],b:[130,38],c:[190,140],d:[250,38]};
const mid=s=>[0,1].map(k=>[...s].reduce((t,v)=>t+P[v][k],0)/s.length);
function strip(g,own){
 const c=f=>own[f]||'none';
 for(const t of ['abc','bcd'])g.poly([...t].map(v=>P[v]),own[t]||'white','line',1.5,.55);
 for(const e of ['ab','ac','bc','bd','cd'])g.line(...P[e[0]],...P[e[1]],own[e]==='mint'?'teal':own[e]==='lilac'?'purple':'line',own[e]?6:3);
 for(const v of 'abcd')g.node(...P[v],v,own[v]==='mint'?'teal':own[v]==='lilac'?'purple':'muted',14);
}
const first=Object.fromEntries('a b c ab ac bc abc'.split(' ').map(k=>[k,'mint'])),second=Object.fromEntries('d bd cd bcd'.split(' ').map(k=>[k,'lilac']));
steps('strip','Share out twelve faces',['Two triangles share the edge bc. Their faces are 1 empty face, 4 corners, 5 edges and 2 triangles.',
 'Triangle abc starts from the empty face. It takes every face inside it, 8 in all, including the shared edge bc.',
 'Triangle bcd cannot use b, c or bc again. What is left for it to start from?',
 'It starts at the corner d and takes d, bd, cd and bcd. Now 8 + 4 = 12, and every face has one owner.'],
 (i,g)=>strip(g,i===0?{}:i<3?first:{...first,...second}));
steps('link','Look around from the shared corner',['Two triangles touch only at the corner p.','Stand at p and look at the edge opposite you on the left.','On the right there is another edge. The two edges do not touch.',
 'The view from p is in two pieces. That is a hidden hole, so this shape is not Cohen–Macaulay.'],(i,g)=>{
 const p=[160,92],L=[[50,38],[50,146]],R=[[270,38],[270,146]];
 g.poly([p,...L],'mint','line',1.5,.6);g.poly([p,...R],'mint','line',1.5,.6);
 if(i>0)g.line(...L[0],...L[1],'gold',6);if(i>1)g.line(...R[0],...R[1],'gold',6);
 if(i===3){g.text(50,170,'piece 1','gold',13);g.text(270,170,'piece 2','gold',13)}
 [...L,...R].forEach(q=>g.circle(...q,6,'ink'));g.node(...p,'p','purple',14);
});
const say=[
 ['489 lies in only one tetrahedron, 1489. So 1489 owns it.',[['489','1489']]],
 ['489 and 148 overlap in the missing edge 48. So 1489 cannot own 148, and 1458 must.',[['489','1489'],['148','1458']]],
 ['148 and 458 overlap in 48 too. So 1458 cannot own 458, nor the edge 45 beneath it.',[['489','1489'],['148','1458'],['45','not 1458']]],
 ['That leaves 1457 or 4578 for the edge 45. The edge 57 has the same two choices.',[['489','1489'],['148','1458'],['45','1457 or 4578'],['57','1457 or 4578']]],
 ['Both edges sit under the triangle 457, which has one owner. So 45 and 57 share an owner, and it owns their overlap, 5.',[['489','1489'],['148','1458'],['45','1457 or 4578'],['57','the same one'],['5','1457 or 4578']]],
 ['Now hold up the mirror. The same steps with 26 in place of 48 say that 5 is owned by 0125 or 0256. Corner 5 cannot have two owners.',[['269','1269'],['126','1256'],['25','0125 or 0256'],['05','the same one'],['5','0125 or 0256']]]];
scene('chain','Forced to a contradiction',5,(i,g)=>{
 const rows=say[i][1];
 rows.forEach(([f,o],j)=>{const y=14+j*34,last=j===rows.length-1;
  g.cell(18,y,64,27,f,f==='5'?'gold':'teal','white',15);g.arrow(90,y+13,132,y+13,last?'gold':'muted',2.2);
  g.cell(140,y,162,27,o,o.startsWith('not')?'rose':last?'sand':'mist','ink',14)});
 return say[i][0];
},190);
const f=n=>[1,7+3*n,11+20*n,5+31*n,14*n];
scene('glue','Copies on one seam',2,(i,g)=>{
 const n=i+1,spots=[[[160,64]],[[82,64],[238,64]],[[62,72],[160,42],[258,72]]][i];
 spots.forEach(([x,y],j)=>{g.path('M '+(x-34)+' '+y+' Q '+x+' '+(y-54)+' '+(x+34)+' '+y+' L 160 142 Z',['teal','purple','gold'][j],2,['mint','lilac','sand'][j]);g.text(x,y-10,'copy '+(j+1),'ink',12)});
 g.line(112,146,208,146,'red',9);g.text(160,165,'the shared seam A: 24 faces','red',12.5);
 const c=f(n);
 return n+(n>1?' copies have ':' copy has ')+c[1]+' corners, '+c[2]+' edges, '+c[3]+' triangles and '+c[4]+' tetrahedra. '+(n===1?'It can be split.':n===2?'It can still be split.':'Now it cannot be split.');
});
widget('who','Which tetrahedra could own this face?',t=>{
 const c=t.canvas(170),faces=['489','148','458','45','57','457','5','269','126','256','25','05','025','1','9'];
 const say=t.say.bind(t);let out;
 const go=v=>{const g=c.clear(),hit=X.filter(F=>[...v].every(d=>F.includes(d)));
  X.forEach((F,j)=>g.cell(12+(j%5)*60,8+Math.floor(j/5)*50,54,40,F,hit.includes(F)?'teal':'mist',hit.includes(F)?'white':'muted',15));
  out('The face '+v+' is in '+hit.length+(hit.length===1?' tetrahedron: ':' tetrahedra: ')+hit.join(', ')+'.'+(hit.length===1?' So its owner is decided.':''))};
 t.pick('Face',faces,go);out=say();go('489');
});
widget('try','Split a strip of three triangles',t=>{
 const Q={a:[40,140],b:[100,40],c:[160,140],d:[220,40],e:[280,140]},tri=['abc','bcd','cde'];
 const sub=s=>[...Array(1<<s.length).keys()].map(m=>[...s].filter((_,k)=>m>>k&1).join('')),all=[...new Set(tri.flatMap(sub))];
 const pick={abc:'',bcd:'b',cde:'e'},c=t.canvas(176);let out;
 const go=()=>{const g=c.clear(),n={};all.forEach(f=>n[f]=0);
  tri.forEach(F=>sub(F).forEach(f=>{if([...pick[F]].every(v=>f.includes(v)))n[f]++}));
  const col=f=>n[f]===1?'teal':n[f]?'red':'line';
  tri.forEach(F=>g.poly([...F].map(v=>Q[v]),n[F]===1?'mint':'rose','line',1,.7));
  all.filter(f=>f.length===2).forEach(e=>g.line(...Q[e[0]],...Q[e[1]],col(e),5));
  [...'abcde'].forEach(v=>g.node(...Q[v],v,n[v]?col(v):'muted',13));
  g.cell(4,6,76,24,'empty face',n['']===1?'teal':n['']?'red':'mist',n['']?'white':'ink',11.5);
  const free=all.filter(f=>!n[f]).length,twice=all.filter(f=>n[f]>1).length;
  out(free+twice?free+' of the 16 faces unclaimed and '+twice+' claimed more than once. Keep trying.':'Every one of the 16 faces has exactly one owner. That is a splitting.')};
 tri.forEach(F=>{const s=t.pick(F+' starts from',sub(F).map(f=>[f,f||'the empty face']),v=>{pick[F]=v;go()});s.value=pick[F]});
 out=t.say();go();
});
widget('pigeon','Two owners, three copies',t=>{
 const c=t.canvas(150),at={48:1,26:2};let out;
 const go=()=>{const g=c.clear(),free=[1,2,3].filter(k=>k!==at[48]&&k!==at[26]);
  [1,2,3].forEach(k=>{const x=14+(k-1)*100,no=free.includes(k);g.rect(x,12,92,118,no?'rose':'mint',no?'red':'teal',10);g.text(x+46,30,'copy '+k,'ink',13);
   let y=48;for(const e of [48,26])if(at[e]===k){g.cell(x+18,y,56,26,e,'gold','white',14);y+=34}
   if(no)g.text(x+46,78,'neither','red',13)});
  out((free.length>1?'Copies ':'Copy ')+free.join(' and ')+(free.length>1?' own':' owns')+' neither edge. The proof for Q runs there, and corner 5 gets two owners.')};
 for(const e of [48,26]){const s=t.pick('Owner of edge '+e+' is in copy',[1,2,3],v=>{at[e]=+v;go()});s.value=at[e]}
 out=t.say();go();
});
lesson({scene:'strip',question:'Which face should triangle bcd start from?',options:['The corner d','The corner b','The empty face'],correct:0,link:'Everything else in bcd contains d.',next:['chain','glue','link']});
})();
