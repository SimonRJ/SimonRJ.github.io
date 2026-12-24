// Pictures for the Stanley-23 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
// points in a 130 x 130 box, and lines
const ring=(n,r=52)=>Array.from({length:n},(_,i)=>[65+r*Math.sin(2*Math.PI*i/n),65-r*Math.cos(2*Math.PI*i/n)]);
const G={'path with 5 points':[[[8,90],[36,40],[65,90],[94,40],[122,90]],[[0,1],[1,2],[2,3],[3,4]]],'cycle with 6 points':[ring(6),[[0,1],[1,2],[2,3],[3,4],[4,5],[5,0]]],'triangle with tails':[[[65,70],[30,110],[100,110],[65,22],[8,70],[122,70]],[[0,1],[1,2],[0,2],[0,3],[1,4],[2,5]]],'claw':[[[65,65],[65,12],[15,105],[115,105]],[[0,1],[0,2],[0,3]]],'star with 5 ends':[[[65,65],...ring(5)],[[0,1],[0,2],[0,3],[0,4],[0,5]]],'the net of a cube':[[[20,20],[100,20],[100,100],[20,100],[45,45],[78,45],[78,78],[45,78]],[[0,1],[1,2],[2,3],[3,0],[4,5],[5,6],[6,7],[7,4],[0,4],[1,5],[2,6],[3,7]]]};
G['the cube']=G['the net of a cube'];delete G['the net of a cube'];
const adj=(P,E)=>{const a=P.map(()=>0);E.forEach(([x,y])=>{a[x]|=1<<y;a[y]|=1<<x});return a};
const I=(a,S,m={})=>{if(!S)return[1];if(m[S])return m[S];const v=31-Math.clz32(S),p=I(a,S&~(1<<v),m),q=[0,...I(a,S&~(1<<v)&~a[v],m)];return m[S]=Array.from({length:Math.max(p.length,q.length)},(_,i)=>(p[i]||0)+(q[i]||0))};
const sup='⁰¹²³⁴⁵⁶⁷⁸⁹',str=p=>p.map((c,i)=>i?(c===1?'':c)+'x'+(i>1?sup[i]:''):c).join(' + ');
const draw=(g,P,E,x,y,fill,s=1,lab=true)=>{E.forEach(([a,b])=>g.line(x+P[a][0]*s,y+P[a][1]*s,x+P[b][0]*s,y+P[b][1]*s,'line',2.2));P.forEach((p,i)=>{const f=fill(i);g.node(x+p[0]*s,y+p[1]*s,lab?i+1:'',f,11,f==='white'?'ink':'white',f==='white'?'line':'none')})};
const mul=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],ev=(p,z)=>p.reduceRight((s,c)=>{const t=mul(s,z);return[t[0]+c,t[1]]},[0,0]);
const roots=p=>{const n=p.length-1,q=p.map(c=>c/p[n]);let z=Array.from({length:n},(_,i)=>{const r=1+Math.max(...q.map(Math.abs))**(1/n),t=2*Math.PI*i/n+.4;return[r*Math.cos(t),r*Math.sin(t)]});for(let k=0;k<400;k++)z=z.map((a,i)=>{let d=[1,0];z.forEach((b,j)=>{if(j!==i)d=mul(d,[a[0]-b[0],a[1]-b[1]])});const v=ev(q,a),m=d[0]**2+d[1]**2||1e-30,w=mul(v,[d[0]/m,-d[1]/m]);return[a[0]-w[0],a[1]-w[1]]});return z};
widget('choose','A group without conflict',t=>{
 const c=t.canvas(176);let k='triangle with tails',S=new Set([0]),out;const row=t.row();
 const go=()=>{const g=c.clear(),[P,E]=G[k],bad=E.filter(([a,b])=>S.has(a)&&S.has(b)),p=I(adj(P,E),(1<<P.length)-1);draw(g,P,E,10,20,i=>S.has(i)?(bad.some(e=>e.includes(i))?'red':'teal'):'white');bad.forEach(([a,b])=>g.line(10+P[a][0],20+P[a][1],10+P[b][0],20+P[b][1],'red',3));const m=Math.max(...p),w=150/p.length;p.forEach((v,i)=>{g.rect(162+i*w+2,146-v/m*110,w-4,v/m*110,i===S.size&&!bad.length?'teal':'lilac','none',2);g.text(162+i*w+w/2,136-v/m*110,v,'ink',12);g.text(162+i*w+w/2,157,i,'muted',11)});g.text(237,171,'size of the group','muted',11);
  out((bad.length?'Not independent: '+bad.length+(bad.length>1?' lines join':' line joins')+' chosen points. ':'Independent, with '+S.size+(S.size===1?' point. ':' points. '))+'I = '+str(p)+'.')};
 const mk=()=>{row.innerHTML='';G[k][0].forEach((_,i)=>t.button(i+1,()=>{S.has(i)?S.delete(i):S.add(i);go()},row))};
 const s=t.pick('Graph',Object.keys(G),v=>{k=v;S=new Set([0]);mk();go()});s.value=k;out=t.say();mk();go();
});
widget('zeros','Zeros of the polynomial',t=>{
 const c=t.canvas(176);let k='claw',out;const go=()=>{const g=c.clear(),[P,E]=G[k],p=I(adj(P,E),(1<<P.length)-1),z=roots(p),m=Math.max(1.5,...z.map(a=>Math.hypot(...a)))*1.12,ox=304,u=Math.min(164/m,72/Math.max(.1,...z.map(a=>Math.abs(a[1])))),X=a=>ox+a*u;draw(g,P,E,2,22,()=>'purple',.95,false);g.line(136,88,314,88,'ink',1.5);g.line(ox,10,ox,166,'line',1.5);g.text(ox+8,98,'0','muted',11);const st=m>12?5:m>5?2:1;for(let i=st;i*u<166;i+=st){g.line(X(-i),85,X(-i),91,'ink',1.2);g.text(X(-i),101,'−'+i,'muted',10)}
  const re=z.filter(a=>Math.abs(a[1])<1e-4);z.forEach(a=>g.circle(X(a[0]),88-a[1]*u,5.5,Math.abs(a[1])<1e-4?'teal':'gold','white',1.5));out('I = '+str(p)+'. '+(re.length===z.length?'All '+z.length+' zeros are real.':re.length+' real and '+(z.length-re.length)+' non-real zeros.'))};
 const s=t.pick('Graph',Object.keys(G),v=>{k=v;go()});s.value=k;out=t.say();go();
});
const OP=[],OE=[];for(let r=0;r<3;r++)for(let q=0;q<4;q++){OP.push([20+q*54,24+r*54]);if(q)OE.push([r*4+q-1,r*4+q]);if(r)OE.push([r*4+q-4,r*4+q])}OP.push([236,24],[290,24],[290,78],[236,132]);OE.push([3,12],[12,13],[12,14],[14,15],[11,15]);
const PC=[[0,1,5,9,8],[3,7,11],[13]];
widget('overlay','Swap a piece',t=>{
 const c=t.canvas(160);let A=new Set([0,5,8,7,13]),B=new Set([1,9,3,11,13]),out,msg='Two pieces with alternating colours, and one point that is in both sets.';
 const go=()=>{const g=c.clear();OE.forEach(([a,b])=>{const same=PC.some(p=>p.includes(a)&&p.includes(b));g.line(...OP[a],...OP[b],same?'ink':'line',same?4:1.5)});OP.forEach((p,i)=>{const a=A.has(i),b=B.has(i);if(a&&b){g.circle(...p,12,'purple');g.path(`M${p[0]} ${p[1]-12}A12 12 0 0 0 ${p[0]} ${p[1]+12}Z`,'none',0,'teal')}else g.circle(...p,a||b?12:6,a?'teal':b?'purple':'mist',a||b?'none':'line')});out(msg+' Green: '+A.size+' points, purple: '+B.size+', together '+(A.size+B.size)+'.')};
 const r=t.row();['Swap the long piece','Swap the short piece'].forEach((s,k)=>t.button(s,()=>{PC[k].forEach(i=>{const a=A.has(i),b=B.has(i);a?B.add(i):B.delete(i);b?A.add(i):A.delete(i)});msg='Both sets are still independent.';go()},r));out=t.say();go();
});
const H={'path with 6 points':[[[5,95],[28,40],[52,95],[78,40],[102,95],[125,40]],[[0,1],[1,2],[2,3],[3,4],[4,5]]],'cycle with 6 points':G['cycle with 6 points'],'tree':[[[65,15],[30,60],[100,60],[10,110],[50,110],[80,110],[120,110]],[[0,1],[0,2],[1,3],[1,4],[2,5],[2,6]]],'the cube':G['the cube'],'six points with triangles':[[[14,30],[116,30],[65,20],[35,95],[95,95],[65,62]],[[0,5],[0,3],[1,5],[1,4],[5,3],[5,4],[5,2],[3,4]]]};
widget('parity','Leave out two points',t=>{
 const c=t.canvas(170);let k='path with 6 points',u=0,v=1,x=1,out;const go=()=>{const [P,E]=H[k],n=P.length,a=adj(P,E),F=(1<<n)-1,m={};if(u>=n)u=0;if(v>=n)v=1;const g=c.clear();draw(g,P,E,8,18,i=>i===u||i===v?'gold':'white');if(u===v){out('Choose two different points.');return}
  const J=S=>I(a,S,m).reduce((s,q,i)=>s+q*x**i,0),L=J(F&~(1<<u))*J(F&~(1<<v)),R=J(F)*J(F&~(1<<u)&~(1<<v)),d=L-R,M=Math.max(L,R);let D=0,S=1<<u,seen=S;while(!(S>>v&1)){let T=0;for(let i=0;i<n;i++)if(S>>i&1)T|=a[i];S=T&~seen;seen|=T;D++}
  const ok=d!==0&&(d>0)===(D%2===1);[[L,'teal','without u · without v'],[R,'purple','all · without both']].forEach(([q,col,s],i)=>{g.text(166,24+i*50,s,'muted',12,'start');g.rect(166,33+i*50,q/M*146,18,col,'none',3);g.text(172,42+i*50,+q.toFixed(2),'white',13,'start')});g.text(238,136,'difference '+(d>0?'+':'')+(+d.toFixed(2)),ok?'ink':'red',16,'middle',700);out('Distance '+D+', '+(D%2?'odd':'even')+'. The difference is '+(d>0?'positive':d<0?'negative':'0')+'.'+(ok?'':' This does not follow the rule!'))};
 const s=t.pick('Graph',Object.keys(H),q=>{k=q;go()});s.value=k;const f=(l,i,h)=>t.slider(l,1,6,i,q=>{h(q-1);go()});f('Point u',1,q=>u=q);f('Point v',2,q=>v=q);t.slider('x',.25,3,1,q=>{x=q;go()},.25);out=t.say();go();
});
steps('claw','No third neighbour',['Suppose the green point had three neighbours in a two-coloured piece.','All three are purple. Points of the same colour are never joined.','So the four points form a claw. But our graph has no claw.','So each point has at most two neighbours. The piece is a path or an even cycle.'],(i,g)=>{
 if(i<3){const C=[160,86],N=[[160,24],[92,136],[228,136]];N.forEach(p=>g.line(...C,...p,i===2?'red':'ink',i===2?5:3));g.node(...C,'','teal',14);N.forEach(p=>g.node(...p,'','purple',14));if(i===1)[[0,1],[0,2],[1,2]].forEach(([a,b])=>{const p=N[a],q=N[b],m=[(p[0]+q[0])/2,(p[1]+q[1])/2],z=[m[0]+(m[0]-160)*.35,m[1]+(m[1]-98)*.35];g.text(z[0],z[1],'no line','muted',13)});if(i===2)g.text(160,170,'claw!','red',18,'middle',700)}
 else{const P=[0,1,2,3,4].map(k=>[24+k*30,k%2?60:100]);P.forEach((p,k)=>k&&g.line(...P[k-1],...p,'ink',3));P.forEach((p,k)=>g.node(...p,'',k%2?'purple':'teal',10));const R=ring(6,40).map(([x,y])=>[x+178,y+18]);R.forEach((p,k)=>g.line(...p,...R[(k+1)%6],'ink',3));R.forEach((p,k)=>g.node(...p,'',k%2?'purple':'teal',10));g.text(84,150,'path: 3 and 2','ink',14);g.text(243,150,'cycle: 3 and 3','ink',14)}
},186);
const Tm={'path with 5 points':G['path with 5 points'],'cycle with 6 points':G['cycle with 6 points'],'triangle with tails':G['triangle with tails']};
widget('terms','Only positive terms',t=>{
 const c=t.canvas(176);let k='path with 5 points',a=-1,b=1,out;const go=()=>{const g=c.clear(),[P,E]=Tm[k],n=P.length,A=adj(P,E),F=(1<<n)-1,z=[a,b],r2=a*a+b*b,T=[];
  for(let S=1;S<=F;S++){const q=[];let N=S;for(let i=0;i<n;i++)if(S>>i&1){q.push(i);N|=A[i]}if(q.length%2===0)continue;const dg=q.map(i=>q.filter(j=>A[i]>>j&1).length),ed=dg.reduce((s,d)=>s+d,0)/2;if(Math.max(...dg)>2||ed!==q.length-1)continue;let R=1<<q[0],O=0;while(R!==O){O=R;for(let i=0;i<n;i++)if(R>>i&1)R|=A[i]&S}if(R!==S)continue;const v=ev(I(A,F&~N),z);T.push([q.length,r2**((q.length-1)/2)*(v[0]**2+v[1]**2)])}
  T.sort((x,y)=>x[0]-y[0]);const s=T.reduce((x,y)=>x+y[1],0),m=Math.max(...T.map(x=>x[1])),w=300/T.length,col={1:'teal',3:'purple',5:'gold'};T.forEach(([l,v],i)=>{const h=v/m*104;g.rect(10+i*w+1.5,140-h,w-3,h,col[l],'none',2)});g.line(8,141,312,141,'line',1.5);[[1,'single points'],[3,'paths of 3'],[5,'paths of 5']].forEach(([l,x],i)=>{if(T.some(y=>y[0]===l)){g.rect(14+i*104,156,11,11,col[l]);g.text(30+i*104,162,x,'ink',12,'start')}});g.text(160,16,'sum = '+s.toFixed(3),'teal',17,'middle',700);
  out('ξ = '+a+' + '+b+' i. All '+T.length+' terms are positive, so their sum is not 0 and ξ is not a zero.')};
 const s=t.pick('Graph',Object.keys(Tm),v=>{k=v;go()});s.value=k;t.slider('Real part of ξ',-5,1,a,v=>{a=v;go()},.25);t.slider('Imaginary part of ξ',.25,3,b,v=>{b=v;go()},.25);out=t.say();go();
});
steps('lines','The line graph',['A graph with five lines. We look for lines without common ends.','Give each line a point in its middle.','Join two of these points if the old lines share an end. This is the line graph.','A matching of two lines becomes an independent set of two points.'],(i,g)=>{
 const P=[[30,40],[120,40],[120,130],[30,130]],E=[[0,1],[1,2],[2,3],[3,0],[0,2]],M=E.map(([a,b])=>[(P[a][0]+P[b][0])/2,(P[a][1]+P[b][1])/2]),pick=i===3?[1,3]:[];
 E.forEach(([a,b],k)=>g.line(...P[a],...P[b],pick.includes(k)?'teal':'ink',pick.includes(k)?5:2.5));P.forEach(p=>g.circle(...p,7,'ink'));if(i>0)M.forEach((p,k)=>{g.circle(...p,9,pick.includes(k)?'teal':'gold');g.text(p[0],p[1],k+1,'white',12)});
 if(i>1){const Q=M.map(p=>[p[0]*1.25+130,p[1]*1.25-21]);E.forEach((e,a)=>E.forEach((f,b)=>{if(a<b&&e.some(x=>f.includes(x)))g.line(...Q[a],...Q[b],'purple',2.5)}));Q.forEach((p,k)=>g.node(p[0],p[1],k+1,pick.includes(k)?'teal':'gold',12));g.text(224,166,'line graph','muted',13)}g.text(75,166,'graph','muted',13);
},180);
lesson({scene:'claw',frames:[0,1,2,3],title:'Why only paths and cycles remain',question:'What happens to an even cycle in the sum of the proof?',options:['Its factor p − r is 0, so it disappears','It gives a negative term','It is counted twice'],correct:0,link:'Only paths with an odd number of points remain, and their terms are positive.',next:['overlay','terms','zeros']});
})();
