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
{ // ---- second pass ----
const subs=s=>[...Array(1<<s.length).keys()].map(m=>[...s].filter((_,k)=>m>>k&1).join('')),has=(a,b)=>[...b].every(v=>a.includes(v)),nm=s=>s||'∅',mv=x=>(''+x).replace('-','−'),C=(n,k)=>k<0||k>n?0:k?C(n-1,k-1)*n/k:1;
const lattice=(g,F,paint,y0=14,dy=36)=>{const d=F.length,P={};for(let k=0;k<=d;k++){const L=subs(F).filter(s=>s.length===k);L.forEach((s,i)=>P[s]=[160+(i-(L.length-1)/2)*Math.min(50,300/L.length),y0+(d-k)*dy])}subs(F).forEach(s=>[...F].forEach(v=>{if(!s.includes(v)){const t=[...F].filter(q=>s.includes(q)||q===v).join('');const on=paint(s)&&paint(t);g.line(...P[s],...P[t],on?'ink':'line',on?2.2:1)}}));subs(F).forEach(s=>{const c=paint(s);g.cell(P[s][0]-20,P[s][1]-11,40,22,nm(s),c||'mist',c&&c!=='sand'?'white':'muted',12)})};
widget('block','A block of faces',t=>{
 const c=t.canvas(176);let R='a',out;const F='abcd';const go=()=>{const g=c.clear();lattice(g,F,s=>has(s,R)?(s===R?'gold':'teal'):null);out('The block starts at '+(R||'the empty face')+' and contains every face between it and '+F+': 2'+['⁰','¹','²','³','⁴'][4-R.length]+' = '+2**(4-R.length)+' faces. The other '+(4-R.length)+' corners may be used or not.')};
 const s=t.pick('Start R',subs(F).sort((a,b)=>a.length-b.length).map(f=>[f,f||'the empty face']),v=>{R=v;go()});s.value=R;out=t.say();go();
});
widget('counts','From face counts to h',t=>{
 const L={'one triangle':[1,3,3,1],'two triangles, common edge':[1,4,5,2],'two triangles, common corner':[1,5,6,2],'surface of an octahedron':[1,6,12,8],'the seam A':[1,7,11,5],'the solid X':[1,10,31,36,14],'three copies':[1,16,71,98,42]};const c=t.canvas(170);let k='two triangles, common edge',out;const go=()=>{const g=c.clear(),f=L[k],d=f.length-1,h=f.map((_,j)=>f.slice(0,j+1).reduce((s,v,i)=>s+((j-i)%2?-1:1)*C(d-i,j-i)*v,0)),w=Math.min(56,280/f.length),N=['empty','corners','edges','triangles','tetra'];f.forEach((v,i)=>{const x=160+(i-(f.length-1)/2)*w;g.cell(x-w/2+3,20,w-6,32,v,'teal','white',16);g.text(x,64,N[i],'muted',11);g.cell(x-w/2+3,106,w-6,32,mv(h[i]),h[i]<0?'red':'gold','white',16);g.text(x,150,'h'+'₀₁₂₃₄'[i],'muted',12)});g.arrow(160,74,160,98,'ink',2);const S=h.reduce((a,b)=>a+b,0);out('Sum of the h numbers: '+S+', the number of top pieces. '+(h.some(v=>v<0)?'One of them is negative, so blocks are impossible, and the shape is not Cohen–Macaulay.':'None is negative.'))};
 const s=t.pick('Shape',Object.keys(L),v=>{k=v;go()});s.value=k;out=t.say();go();
});
widget('forced','What an owner must also own',t=>{
 const c=t.canvas(176);let F='1489',a='489',b='148',out;const E={'1489':['48'],'1458':['48']};const go=()=>{const fs=subs(F);if(!fs.includes(a))a=F==='1458'?'148':'489';if(!fs.includes(b))b=F==='1458'?'458':'148';const m=[...a].filter(v=>b.includes(v)).join(''),g=c.clear();lattice(g,F,s=>s===a||s===b?'purple':s==='48'?'sand':has(s,m)?'teal':null,13,34);if(has('48',m)&&a!==b)g.text(160,170,'48 is needed, but it was taken away','red',13,'middle',700);out('If '+F+' owns '+nm(a)+' and '+nm(b)+' (purple), it must own '+nm(m)+' and everything above it (green). '+(has('48',m)?'This includes the erased edge 48. So one tetrahedron cannot own both.':'The erased edge 48 is not among them: no conflict here.'))};
 let sa,sb;const sync=()=>{[[sa,()=>a],[sb,()=>b]].forEach(([s,v])=>{s.replaceChildren(...subs(F).filter(f=>f&&f!==F&&f!=='48').sort((x,y)=>y.length-x.length).map(f=>new Option(f,f)));s.value=v()})};
 t.pick('Tetrahedron',['1489','1458'],v=>{F=v;a=v==='1489'?'489':'148';b=v==='1489'?'148':'458';sync();go()});sa=t.pick('First face',['489'],v=>{a=v;go()});sb=t.pick('Second face',['148'],v=>{b=v;go()});out=t.say();sync();go();
});
const SP={3:[160,128],2:[115,48],4:[205,48],0:[75,128],7:[245,128],6:[35,48],8:[285,48]},ST=['026','023','234','347','478'];
steps('mirror','The seam and its mirror',['The seam: a strip of five triangles on seven corners.','The mirror exchanges 0 and 7, 2 and 4, 6 and 8. The corner 3 stays.','The strip goes to itself: the triangle 026 becomes 478, and 023 becomes 347.','The edge 48 goes to 26. So every argument about 48 is also an argument about 26.'],(i,g)=>{
 ST.forEach(f=>g.poly([...f].map(v=>SP[v]),i===2?(f==='026'||f==='478'?'sand':f==='023'||f==='347'?'lilac':'mint'):'mint','teal',2));if(i>0)g.line(160,8,160,160,'red',2,'5 4');if(i===3){g.line(...SP[4],...SP[8],'gold',7);g.line(...SP[2],...SP[6],'gold',7)}if(i===1)[['0','7',150],['2','4',26],['6','8',14]].forEach(([a,b,y])=>g.path(`M${SP[a][0]} ${SP[a][1]+(y>100?14:-14)}Q160 ${y>100?186:y-12} ${SP[b][0]} ${SP[b][1]+(y>100?14:-14)}`,'purple',1.6,'none','4 3'));Object.keys(SP).forEach(v=>g.node(...SP[v],v,'ink',12))
},182);
widget('shell','Build piece by piece',t=>{
 const Q={a:[40,140],b:[95,44],c:[150,140],d:[205,44],e:[260,140]},T=['abc','bcd','cde'],c=t.canvas(176);let S=[],out,row;const go=()=>{const g=c.clear(),old=new Set(S.slice(0,-1).flatMap(subs)),F=S[S.length-1],fr=F?subs(F).filter(f=>!old.has(f)):[],mn=fr.filter(f=>!fr.some(h=>h!==f&&has(f,h)));T.forEach(f=>g.poly([...f].map(v=>Q[v]),f===F?'sand':S.includes(f)?'mint':'white','line',1.5));T.flatMap(subs).filter(f=>f.length===2).forEach(e=>{const nw=fr.includes(e),in_=S.some(f=>has(f,e));g.line(...Q[e[0]],...Q[e[1]],mn.includes(e)?'red':nw?'gold':in_?'teal':'line',nw?5:in_?3:1.5)});[...'abcde'].forEach(v=>g.node(...Q[v],v,mn.includes(v)?'red':fr.includes(v)?'gold':S.some(f=>f.includes(v))?'teal':'mist',13,S.some(f=>f.includes(v))?'white':'muted'));out(!F?'Choose a first triangle.':'New faces of '+F+' (gold): '+fr.length+'. Smallest new face (red): '+mn.map(nm).join(' and ')+'. '+(mn.length===1?'Only one, so the new faces form a block.':'There are two smallest ones, so this step is not allowed.'))};
 row=t.row();T.forEach(f=>t.button('Add '+f,()=>{if(!S.includes(f)){S.push(f);go()}},row));t.button('Start again',()=>{S=[];go()},row);out=t.say();S=['abc','bcd'];go();
});
widget('views','What a face sees',t=>{
 const n=6,R=[...Array(n)].map((_,k)=>[118+66*Math.cos(k*Math.PI/3),88+66*Math.sin(k*Math.PI/3)]),O=[118,88],P=v=>v==='m'?O:R[+v],T=[...Array(n)].map((_,k)=>['m',''+k,''+(k+1)%n]);const c=t.canvas(176);let f='m',out;const L={m:'the middle corner','0':'a corner on the edge','m0':'an inner edge','01':'an outer edge'};const go=()=>{const g=c.clear(),s=[...f],st=T.filter(x=>s.every(v=>x.includes(v))),lk=st.map(x=>x.filter(v=>!s.includes(v)));T.forEach(x=>g.poly(x.map(P),st.includes(x)?'mint':'white','line',1.5));lk.forEach(e=>e.length===2?g.line(...P(e[0]),...P(e[1]),'gold',6):g.circle(...P(e[0]),9,'gold'));if(s.length===2)g.line(...P(s[0]),...P(s[1]),'purple',6);s.forEach(v=>g.circle(...P(v),9,'purple'));g.text(252,60,'purple: the face','purple',12);g.text(252,82,'gold: its link','gold',12);out('You stand on '+L[f]+'. '+{m:'All around you there is a closed ring of six edges. It is in one piece: allowed.','0':'You see a path of two edges, in one piece: allowed.','m0':'You see two points. The link has dimension 0, and for this the test demands only that it is not empty: allowed.','01':'You see a single point: allowed.'}[f])};
 t.pick('Stand on',Object.keys(L).map(k=>[k,L[k]]),v=>{f=v;go()}).value=f;out=t.say();go();
});
widget('many','How many copies?',t=>{
 const c=t.canvas(176);let n=3,out;const go=()=>{const g=c.clear(),w=Math.min(40,290/n);for(let k=0;k<n;k++){const x=160+(k-(n-1)/2)*w;g.path(`M${x-w*.4} 70Q${x} 6 ${x+w*.4} 70L160 116Z`,'teal',1.2,['mint','lilac','sand'][k%3])}g.line(120,118,200,118,'red',7);g.text(160,134,'seam: 24 faces','red',12);[['corners',7+3*n],['edges',11+20*n],['triangles',5+31*n],['tetrahedra',14*n]].forEach(([s,v],i)=>{g.text(42+i*79,152,v,'ink',16,'middle',700);g.text(42+i*79,168,s,'muted',11)});out(n+(n>1?' copies. ':' copy. ')+(n<3?'This shape can still be shared out.':n<25?'The simple count of 24 seam faces does not decide this yet, but two edges are enough: at most two copies hold their owners, so one copy is left out.':'More copies than seam faces: one copy surely owns nothing of the seam.'))};
 t.slider('Copies',1,30,n,v=>{n=v;go()});out=t.say();go();
});
steps('overlap','When does gluing make a hole?',['Two arcs without holes.','Glue them at one end. The common part is one point, in one piece. No loop arises.','Glue them at both ends. The common part consists of two separate points.','Now there is a loop. A hole in the union comes from a gap in the overlap, one dimension lower.'],(i,g)=>{
 const A=(x,k,c)=>g.path(`M${x} 30Q${x+k*90} 88 ${x} 146`,c,6);if(i===0){A(130,-1,'teal');A(190,1,'purple')}if(i===1){g.path('M60 40Q30 110 160 120','teal',6);g.path('M160 120Q290 110 260 40','purple',6);g.circle(160,120,9,'gold')}if(i>=2){A(160,-1,'teal');A(160,1,'purple');g.circle(160,30,9,'gold');g.circle(160,146,9,'gold');if(i===3){g.circle(160,88,20,'rose','red',2);g.text(160,88,'hole','red',12)}}
},172);
widget('sides','Some sides of a tetrahedron',t=>{
 const c=t.canvas(176),Q={a:[160,16],b:[60,130],c:[250,140],d:[185,96]},S={a:'bcd',b:'acd',c:'abd',d:'abc'};let on=new Set(['a','b']),out;const go=()=>{const g=c.clear(),K=['mint','sand','lilac','sky'];[...'abcd'].forEach((v,i)=>on.has(v)&&g.poly([...S[v]].map(q=>Q[q]),K[i],'none',0));subs('abcd').filter(e=>e.length===2).forEach(e=>{const u=[...on].some(v=>has(S[v],e));g.line(...Q[e[0]],...Q[e[1]],u?'teal':'line',u?3:1.5)});const com=on.size?[...'abcd'].filter(v=>!on.has(v)):[];[...'abcd'].forEach(v=>g.node(...Q[v],v,com.includes(v)?'gold':'ink',12));out(on.size===4?'All four sides: a closed surface with one hollow space inside, of the highest allowed kind. No smaller holes.':on.size?on.size+' side'+(on.size>1?'s':'')+'. The gold corner'+(com.length>1?'s belong':' belongs')+' to every chosen side. So the union is a cone and can be shrunk to this corner: no holes.':'Choose at least one side.')};
 const r=t.row();[...'abcd'].forEach(v=>t.button('Side '+S[v],()=>{on.has(v)?on.delete(v):on.add(v);go()},r));out=t.say();go();
});
widget('grid','Which lines may fail?',t=>{
 const Q=[[50,40],[200,40],[200,136],[50,136]],E=[[0,1],[1,2],[2,3],[3,0],[0,2]],c=t.canvas(176);let bad=new Set([0]),out;const conn=B=>{const f=[0,1,2,3],r=x=>f[x]===x?x:r(f[x]);E.forEach(([a,b],i)=>{if(!B.has(i))f[r(a)]=r(b)});return new Set([0,1,2,3].map(r)).size===1};const cnt=[0,0,0,0];for(let m=0;m<32;m++){const B=new Set([0,1,2,3,4].filter(i=>m>>i&1));if(conn(B))cnt[B.size]++}const go=()=>{const g=c.clear(),ok=conn(bad);E.forEach(([a,b],i)=>{g.line(...Q[a],...Q[b],bad.has(i)?'line':'teal',bad.has(i)?1.5:5);const m=i===4?[95,69]:[(Q[a][0]+Q[b][0])/2,(Q[a][1]+Q[b][1])/2];g.circle(...m,10,'white','muted',1.2);g.text(...m,i+1,'ink',12)});Q.forEach(q=>g.circle(...q,9,'ink'));g.text(268,40,'allowed sets','muted',12);cnt.forEach((v,k)=>k<3&&g.text(268,64+k*24,k+' lines: '+v,k===bad.size&&ok?'teal':'ink',14));out(bad.size+' line'+(bad.size===1?'':'s')+' failed. '+(ok?'All four places are still connected: this set of lines is a face of the complex.':'The network has fallen apart: this set is not a face.')+' The h numbers of this complex are 1, 3, 4.')};
 const r=t.row();E.forEach((_,i)=>t.button('Line '+(i+1),()=>{bad.has(i)?bad.delete(i):bad.add(i);go()},r));out=t.say();go();
});
widget('colours','Colour the corners',t=>{
 const Q=SP,c=t.canvas(176),K=['teal','purple','gold'];let col={0:0,2:1,6:2,3:2,4:0,7:0,8:2},out;const go=()=>{const g=c.clear();let ok=0;ST.forEach(f=>{const s=new Set([...f].map(v=>col[v])).size===3;ok+=s;g.poly([...f].map(v=>Q[v]),s?'mint':'rose','line',2)});Object.keys(Q).forEach(v=>g.node(...Q[v],v,K[col[v]],13));out(ok+' of the 5 triangles have all three colours. '+(ok===5?'Balanced!':'Tap on a corner number to change its colour.'))};
 const r=t.row();Object.keys(Q).forEach(v=>t.button(v,()=>{col[v]=(col[v]+1)%3;go()},r));out=t.say();go();
});
}
lesson({scene:'strip',question:'Which face should triangle bcd start from?',options:['The corner d','The corner b','The empty face'],correct:0,link:'Everything else in bcd contains d.',next:['chain','glue','link']});
})();
