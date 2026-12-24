// Pictures for the Stanley-19B explanation. The table was computed by research/tools/originals/checks/stanley_19b.py.
(()=>{
'use strict';
const raise=n=>String(n).replace(/\d/g,d=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]);
const {scene,steps,widget,lesson}=W;
const DATA={"1234":[["","","",""],["","","",""],["","","",""]],"1243":[["","","1","0 1"],["","","",""],["","","",""]],"1324":[["","1","0 1",""],["","","",""],["","","",""]],"2134":[["1","0 1","",""],["","","",""],["","","",""]],"1342":[["","","0 1",""],["","1","0 1","0 0 1"],["","","",""]],"1423":[["","","0 1",""],["","1","0 1","0 0 1"],["","","",""]],"2143":[["","","",""],["","","",""],["","","",""]],"2314":[["","0 1","",""],["1","0 1","0 0 1",""],["","","",""]],"3124":[["","0 1","",""],["1","0 1","0 0 1",""],["","","",""]],"1432":[["","","",""],["","1 1","0 1 1","0 0 1 1"],["","","",""]],"2341":[["","","",""],["","0 1","0 0 1",""],["1","0 1","0 0 1","0 0 0 1"]],"2413":[["","","",""],["","0 1","0 0 1",""],["1","0 1","0 0 1","0 0 0 1"]],"3142":[["","","",""],["","0 1","0 0 1",""],["1","0 1","0 0 1","0 0 0 1"]],"3214":[["","","",""],["1 1","0 1 1","0 0 1 1",""],["","","",""]],"4123":[["","","",""],["","0 1","0 0 1",""],["1","0 1","0 0 1","0 0 0 1"]],"2431":[["","","",""],["","0 1 1","0 0 1","0 0 0 1"],["1 1","0 1 1","0 0 1 1","0 0 0 1 1"]],"3241":[["","","",""],["0 1","0 0 1","0 0 1 1",""],["1 1","0 1 1","0 0 1 1","0 0 0 1 1"]],"3412":[["","","",""],["","0 1 1","0 0 1 1",""],["1 1","0 1 1","0 0 1 1","0 0 0 1 1"]],"4132":[["","","",""],["","0 1 1","0 0 1","0 0 0 1"],["1 1","0 1 1","0 0 1 1","0 0 0 1 1"]],"4213":[["","","",""],["0 1","0 0 1","0 0 1 1",""],["1 1","0 1 1","0 0 1 1","0 0 0 1 1"]],"3421":[["","","",""],["","0 0 1","0 0 0 1",""],["1 2 1","0 1 2 1","0 0 1 2 1","0 0 0 1 2 1"]],"4231":[["","","",""],["0 1 1","0 0 1 1","0 0 1 1","0 0 0 1 1"],["1 2 1","0 1 2 1","0 0 1 2 1","0 0 0 1 2 1"]],"4312":[["","","",""],["","0 0 1","0 0 0 1",""],["1 2 1","0 1 2 1","0 0 1 2 1","0 0 0 1 2 1"]],"4321":[["","","",""],["","","",""],["1 2 2 1","0 1 2 2 1","0 0 1 2 2 1","0 0 0 1 2 2 1"]]};
const COL=['teal','purple','gold','blue','red'],num=s=>s?s.split(' ').map(Number):[],add=(a,b)=>Array.from({length:Math.max(a.length,b.length)},(_,i)=>(a[i]||0)+(b[i]||0));
widget('cycle','The share of each point',t=>{
 const c=t.canvas(186),n=6;let p=[1,2,0,4,3,5],a=3,sel=-1,out;const X=[...Array(n)].map((_,i)=>[90+66*Math.sin(i*Math.PI/3),93-66*Math.cos(i*Math.PI/3)]);
 const cyc=i=>{const o=[i];for(let j=p[i];j!==i;j=p[j])o.push(j);return o};
 const go=()=>{const g=c.clear();let k=0;p.forEach((_,i)=>{if(Math.min(...cyc(i))===i)k++});const sg=(n-k)%2?-1:1,f=p.map((_,i)=>cyc(i).length>=a?sg*(a%2?1:-1):0);
  p.forEach((j,i)=>{if(j!==i)g.arrow(...X[i],...X[j],'muted',2,17)});X.forEach(([x,y],i)=>g.node(x,y,i+1,f[i]>0?'teal':f[i]<0?'red':'mist',15,f[i]?'white':'ink'));
  g.text(250,20,'share','muted',12);f.forEach((v,i)=>{g.text(220,42+i*19,'point '+(i+1),'ink',13);g.text(290,42+i*19,v>0?'+1':v<0?'−1':'0',v>0?'teal':v<0?'red':'muted',14,'middle',700)});const S=f.reduce((x,y)=>x+y,0);g.line(200,152,312,152,'line',1.4);g.text(220,168,'sum','ink',13);g.text(290,168,S,'ink',15,'middle',700);
  out('a = '+a+'. The sign of this rearrangement is '+(sg>0?'+1':'−1')+'. Points in cycles with at least '+a+' points get a share.')};
 t.slider('a',2,6,a,v=>{a=v;go()});const r=t.row();for(let i=0;i<n;i++)t.button('Target of '+(i+1),()=>{if(sel<0||sel===i){sel=i;out('Now choose a second point to exchange the targets.');return}[p[sel],p[i]]=[p[i],p[sel]];sel=-1;go()},r);out=t.say();go();
});
widget('shares','Four shares and their sum',t=>{
 const c=t.canvas(196);let w='4231',a=3,out;const go=()=>{const g=c.clear(),S=DATA[w][a-2].map(num),T=S.reduce(add,[]);[...S,T].forEach((v,k)=>{const y=34+k*37;g.text(4,y-8,k<4?'point '+(k+1):'sum',k<4?COL[k]:'ink',13,'start',600);g.line(66,y,312,y,'line',1);if(!v.length)g.text(78,y-9,'0','muted',13);v.forEach((x,i)=>{if(!x)return;const h=x*4.6;g.rect(70+i*34,y-h,30,h,k<4?COL[k]:'ink','none',2);g.text(85+i*34,h>14?y-h/2:y-h-7,x,h>14?'white':'ink',12)})});
  out('w = '+w+', hook ('+a+', 1'.concat(a<3?', 1':'',a<4?'':'',')').replace('(4, 1)','(4)')+'. The columns are the powers 1, q, q², … '+(T.length?'The sum is symmetric with one hill.':'All shares are 0.'))};
 const s=t.pick('w',Object.keys(DATA),v=>{w=v;go()});s.value=w;t.slider('a',2,4,a,v=>{a=v;go()});out=t.say();go();
});
steps('ladder','Down the ladder',['At length k: put a new point in front and forget the last point.','Forget first, then insert any point that is not left: the forgotten one may come back.','If it comes back, this is a rotation. All other cases are the operation at length k.','Insert first, then forget: this is the same operation at length k − 1. So we are one rung lower.'],(i,g)=>{
 const S=(x,y,a,c)=>a.forEach((s,k)=>g.cell(x+k*24,y,22,24,s,c[k]||'mist',c[k]?'white':'ink',14));
 S(20,20,['3','1','5'],[]);g.text(56,8,'length k','muted',12);
 if(i===0){g.arrow(100,32,176,32,'ink',2);S(190,20,['4','3','1'],['teal']);g.text(226,60,'5 is forgotten, 4 is new','muted',13)}
 if(i>0){g.arrow(56,50,56,88,'purple',2);g.text(96,69,'forget','purple',13);S(32,94,['3','1'],[])}
 if(i===1||i===2){g.arrow(90,106,176,46,'teal',2);S(190,20,['5','3','1'],['gold']);g.text(226,10,'rotation','gold',12);g.arrow(90,110,176,110,'teal',2);S(190,98,['4','3','1'],['teal']);g.text(226,140,'or 2, 6, …: length k','teal',13)}
 if(i===3){g.arrow(90,106,176,106,'teal',2);S(190,94,['4','3'],['teal']);g.text(226,140,'length k − 1','teal',14)}
},160);
widget('border','Two neighbours',t=>{
 const c=t.canvas(150);let l=5,a=4,k=7,out;const go=()=>{const g=c.clear(),e=x=>Math.abs(x-l)>=a-1?((a+Math.abs(x-l)+1)%2?-1:1):0;for(let x=1;x<=11;x++){const v=e(x),X=20+(x-1)*28;g.text(X,34,x===l?'l':x,x===l?'purple':'muted',13,'middle',x===l?700:400);g.cell(X-12,48,24,28,v>0?'+1':v<0?'−1':'0',v>0?'teal':v<0?'red':'mist',v?'white':'muted',13)}
  g.rect(20+(k-1)*28-15,42,58,40,'none','gold',6);const S=e(k)+e(k+1);g.text(160,112,'sum of the pair: '+S,S?'teal':'ink',16,'middle',700);out('The anchor is at '+l+' and a = '+a+'. The values are 0 near the anchor and alternate farther away. The pair at '+k+' and '+(k+1)+' gives '+S+'.')};
 t.slider('Pair starts at k',1,10,k,v=>{k=v;go()});t.slider('a',2,6,a,v=>{a=v;go()});t.slider('Anchor',1,11,l,v=>{l=v;go()});out=t.say();go();
});
widget('hills','Two hills',t=>{
 const c=t.canvas(170);let d=6,out;const A=[1,2,3,2,1];const go=()=>{const g=c.clear(),T=[];for(let i=0;i<14;i++){const x=A[i]||0,y=A[i-d]||0;T.push(x+y);const X=12+i*21.5;if(y)g.rect(X,150-y*22,19,y*22,'purple','none',2);if(x)g.rect(X,150-(x+y)*22,19,x*22,'teal','none',2);if(x+y)g.text(X+9.5,160,x+y,'ink',12)}
  let up=0;const B=T.slice(0,d+5);let pk=0;B.forEach((v,i)=>{let l=i-1;while(l>=0&&B[l]===v)l--;let r=i+1;while(r<B.length&&B[r]===v)r++;if((l<0||B[l]<v)&&(r>=B.length||B[r]<v)&&(i===0||B[i-1]!==v))pk++});out('Distance of the centres: '+d+'. The sum has '+(pk===1?'one peak.':pk+' peaks.'))};
 t.slider('Distance of the centres',0,8,d,v=>{d=v;go()});out=t.say();go();
});
widget('string','Complete the string',t=>{
 const c=t.canvas(120);let L=7,j=1,out;const go=()=>{if(2*j>=L)j=Math.floor((L-1)/2);const g=c.clear();for(let i=0;i<L;i++){const X=160-(L-1)*17+i*34,on=i>=j&&i<=L-1-j;g.circle(X,50,14,i===j?'gold':on?'teal':'mist');g.text(X,50,i,on?'white':'muted',14,'middle',600)}g.line(160,18,160,82,'purple',1.5);g.text(160,100,'centre '+(L-1)/2,'purple',13);out('Difference of lengths '+L+', start at q'+raise(j)+': the string goes from q'+raise(j)+' to q'+raise(L-1-j)+'. It has '+(L-2*j)+' terms.')};
 t.slider('Difference of lengths',1,9,L,v=>{L=v;go()});t.slider('j',0,4,j,v=>{j=v;go()});out=t.say();go();
});
steps('flag','Position of a flag',['In three dimensions, drawn as a flat picture: a flag is a point on a line.','The matrix X moves the point and the line.','If the image of the point lies on the old line, the flag moves only a little.','If the whole flag stays where it is, it is fixed. The corners of the triangle of eigenvectors give six such flags.'],(i,g)=>{
 const T=[[160,12],[60,150],[260,150]];g.poly(T,'none','line',1.6);const L=(a,b,k,c)=>g.line(a[0]+(a[0]-b[0])*k,a[1]+(a[1]-b[1])*k,b[0]+(b[0]-a[0])*k,b[1]+(b[1]-a[1])*k,c,2.4);
 if(i<3){const p=[130,100],q=[205,75];L(p,q,.6,'teal');g.circle(...p,6,'teal');g.text(118,88,'F','teal',14);if(i===1){const r=[170,128],s=[232,112];L(r,s,.6,'purple');g.circle(...r,6,'purple');g.text(182,142,'XF','purple',14)}if(i===2){const r=[190,80],s=[150,40];L(r,s,.7,'purple');g.circle(...r,6,'purple');g.text(210,92,'XF','purple',14)}}
 else{L(T[0],T[1],.12,'gold');g.circle(...T[0],7,'gold');g.text(184,16,'fixed','gold',14)}T.forEach(p=>g.circle(p[0],p[1],3,'ink'));
},166);
widget('arrows','Directions on a graph',t=>{
 const G={'path 1–2–3–4':[4,[[1,2],[2,3],[3,4]]],'two triangles':[4,[[1,2],[1,3],[2,3],[2,4],[3,4]]],'complete, 4 points':[4,[[1,2],[1,3],[1,4],[2,3],[2,4],[3,4]]],'five points':[5,[[1,2],[1,3],[2,3],[2,4],[3,4],[4,5]]]},P={4:[[70,140],[110,40],[210,140],[250,40]],5:[[40,130],[90,36],[150,136],[210,36],[280,90]]};
 const c=t.canvas(176);let k='two triangles',a=4,d=[],out,row;const sup=n=>[...''+n].map(x=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[x]).join(''),bin=(n,r)=>{let v=1;for(let i=0;i<r;i++)v=v*(n-i)/(i+1);return r<0?0:Math.round(v)};
 const ana=(n,E,d)=>{const A=E.map(([x,y],i)=>d[i]?[x,y]:[y,x]);let left=new Set([...Array(n)].map((_,i)=>i+1)),go=true;while(go){go=false;for(const v of [...left])if(!A.some(([x,y])=>x===v&&left.has(y))){left.delete(v);go=true}}const V=[...Array(n)].map((_,i)=>i+1);return{ok:!left.size,sink:V.filter(v=>!A.some(e=>e[0]===v)),src:V.filter(v=>!A.some(e=>e[1]===v)),asc:d.reduce((x,y)=>x+y,0)}};
 const tot=()=>{const [n,E]=G[k],R=[...Array(n)].map(()=>[]);for(let m=0;m<1<<E.length;m++){const q=E.map((_,i)=>m>>i&1),r=ana(n,E,q);if(r.ok&&r.sink.length===1){const b=bin(r.src.length-1,n-a);if(b){const z=R[r.sink[0]-1];z[r.asc]=(z[r.asc]||0)+b}}}return R.map(z=>{const o=[];for(let i=0;i<z.length;i++)if(z[i])o.push((z[i]>1||!i?z[i]:'')+(i?'q'+(i>1?sup(i):''):''));return o.join('+')||'0'})};
 const go=()=>{const [n,E]=G[k],g=c.clear(),X=P[n],r=ana(n,E,d);E.forEach(([x,y],i)=>{const u=X[(d[i]?x:y)-1],v=X[(d[i]?y:x)-1];g.arrow(...u,...v,d[i]?'teal':'purple',2.4,17);const m=[u[0]*.5+v[0]*.5,u[1]*.5+v[1]*.5];g.circle(...m,8,'white','line');g.text(...m,i+1,'muted',11)});X.forEach((p,i)=>g.node(...p,i+1,r.sink.includes(i+1)?'gold':r.src.includes(i+1)?'blue':'ink',15,'white'));
  const w=r.ok&&r.sink.length===1?bin(r.src.length-1,n-a):0;out((r.ok?'Sinks (gold): '+r.sink.join(', ')+'. Sources (blue): '+r.src.join(', ')+'. Ascents: '+r.asc+'. ':'There is a round trip. ')+(r.ok&&r.sink.length===1?'For a = '+a+' it counts '+(w?w+' times q'+sup(r.asc)+' for the point '+r.sink[0]+'.':'0.'):'It does not count.')+' All pictures together: '+tot().map((s,i)=>'point '+(i+1)+': '+s).join('; ')+'.')};
 let edges;const reset=()=>{d=G[k][1].map(()=>0);edges.replaceChildren();G[k][1].forEach((e,i)=>t.button('Turn '+(i+1),()=>{d[i]^=1;go()},edges));go()};
 const s=t.pick('Graph',Object.keys(G),v=>{k=v;reset()});s.value=k;t.slider('a',2,5,a,v=>{a=v;go()});edges=t.row();out=t.say();reset();
});
lesson({scene:'ladder',frames:[0,1,2,3],title:'One rung of the ladder',question:'What is the difference between forgetting then inserting, and inserting then forgetting?',options:['The first one can also give a rotation, and it stays at length k','There is no difference','The second one is longer'],correct:0,link:'This difference is why the traces form a ladder, with one rotation for each rung.',next:['cycle','border','arrows']});
})();
