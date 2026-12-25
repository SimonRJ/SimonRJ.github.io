// Pictures for the Other-07 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const COL=['teal','gold','purple','blue','red','ink','muted','line'];
const clock=n=>[...Array(n)].map((_,i)=>[...Array(n)].map((_,j)=>(i+j)%n));
const SQ={'4 symbols, first':[[0,1,2,3],[1,0,3,2],[2,3,0,1],[3,2,1,0]],'4 symbols, clock':clock(4),'5 symbols':[[0,1,2,3,4],[1,0,3,4,2],[2,3,4,0,1],[3,4,1,2,0],[4,2,0,1,3]],'6 symbols':[[0,1,2,3,4,5],[1,2,0,4,5,3],[2,0,1,5,3,4],[3,5,4,0,2,1],[4,3,5,1,0,2],[5,4,3,2,1,0]],'7 symbols, clock':clock(7)};
const bestOf=L=>{const n=L.length;let ans=null;const rec=(i,c,s,skip,p)=>{if(ans)return;if(i===n){ans=p;return}const o=[...Array(n).keys()].sort(()=>Math.random()-.5);for(const j of o)if(!(c>>j&1)&&!(s>>L[i][j]&1))rec(i+1,c|1<<j,s|1<<L[i][j],skip,[...p,j]);if(skip)rec(i+1,c,s,skip-1,[...p,-1])};for(let k=0;!ans;k++)rec(0,0,0,k,[]);return ans};
widget('grid','Choose cells without repeats',t=>{
 const c=t.canvas(236);let k='4 symbols, clock',P=[],row=1,out;const LT='ABCDEFG';
 const go=()=>{const g=c.clear(),L=SQ[k],n=L.length,s=Math.min(50,218/n),x0=160-n*s/2;const on=P.map((j,i)=>[i,j]).filter(p=>p[1]>=0),bad=(p)=>on.some(q=>q!==p&&(q[1]===p[1]||L[q[0]][q[1]]===L[p[0]][p[1]]));for(let i=0;i<n;i++)for(let j=0;j<n;j++){const p=on.find(q=>q[0]===i&&q[1]===j);g.cell(x0+j*s,8+i*s,s-3,s-3,LT[L[i][j]],p?(bad(p)?'red':'teal'):i===row-1?'sand':'mist',p?'white':'ink',14)}const b=on.filter(bad).length;out(b?b+' cells share a column or a symbol.':on.length+' cells without repeats.'+(on.length===n?' Perfect!':''))};
 const reset=()=>{P=SQ[k].map(()=>-1);row=1;sr.set(1);go()};
 t.pick('Square',Object.keys(SQ),v=>{k=v;reset()}).value=k;const sr=t.slider('Row',1,7,1,v=>{row=Math.min(v,SQ[k].length);go()});t.slider('Column (0 is none)',0,7,0,v=>{P[row-1]=v>SQ[k].length?-1:v-1;go()});
 const r=t.row();t.button('Show a best choice',()=>{P=bestOf(SQ[k]);go()},r);t.button('Clear',()=>{P=SQ[k].map(()=>-1);go()},r);out=t.say();P=SQ[k].map(()=>-1);go();
});
widget('clock','Two sums that must agree',t=>{
 const c=t.canvas(170);let n=6,out;const go=()=>{const g=c.clear(),s=n*(n-1)/2;const ring=(x,v,col,l)=>{g.circle(x,78,54,'none','line',2);for(let j=0;j<n;j++){const a=-Math.PI/2+j*2*Math.PI/n;g.node(x+54*Math.cos(a),78+54*Math.sin(a),j,j===v?col:'mist',11,j===v?'white':'muted')}g.text(x,78,v,'ink',20);g.text(x,158,l,'ink',12)};ring(84,(2*s)%n,'teal','from rows and columns');ring(236,s%n,'purple','from the symbols');out('Rows and columns: '+2*s+'. Symbols: '+s+'. On a clock with '+n+' hours these are '+(2*s)%n+' and '+s%n+'. '+(s%n===0?'They agree, so a full transversal is possible.':'They differ, so a full transversal is impossible.'))};
 t.slider('Hours',2,12,6,v=>{n=v;go()});out=t.say();go();
});
widget('network','A square as a network',t=>{
 const c=t.canvas(200);const L=SQ['5 symbols'];let f=0,out;const go=()=>{const g=c.clear();for(let i=0;i<5;i++)for(let j=0;j<5;j++)g.cell(6+j*27,34+i*27,25,25,'ABCDE'[L[i][j]],L[i][j]===f?COL[f]:'mist',L[i][j]===f?'white':'ink',12);for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(L[i][j]!==f)g.line(190,30+i*36,296,30+j*36,'line',1);for(let i=0;i<5;i++)for(let j=0;j<5;j++)if(L[i][j]===f)g.line(190,30+i*36,296,30+j*36,COL[f],4);for(let i=0;i<5;i++){g.node(190,30+i*36,i+1,'ink',10,'white');g.node(296,30+i*36,i+1,'muted',10,'white')}g.text(190,9,'rows','muted',11);g.text(290,9,'columns','muted',11);out('Symbol '+'ABCDE'[f]+' has five cells. In the network they are five links, one at each dot.')};
 t.pick('Symbol',['A','B','C','D','E'],v=>{f='ABCDE'.indexOf(v);go()});out=t.say();go();
});
const MIX=[[3,4,2,0,5,7,1,6],[7,1,6,2,0,3,5,4],[5,2,0,4,3,6,7,1],[4,3,7,5,1,0,6,2],[0,6,5,7,4,1,2,3],[1,0,3,6,7,2,4,5],[6,5,1,3,2,4,0,7],[2,7,4,1,6,5,3,0]];
widget('fourth','Does the fourth link agree?',t=>{
 const c=t.canvas(210);let k='mixed square',q,out;const go=nw=>{const L=k==='mixed square'?MIX:clock(8),n=8;if(nw||!q){const s=[...Array(n).keys()].sort(()=>Math.random()-.5);q=[s.slice(0,3),Math.floor(Math.random()*n),0];q[2]=(q[1]+1+Math.floor(Math.random()*(n-1)))%n}const g=c.clear(),cs=q[0],res=[];[q[1],q[2]].forEach((x,h)=>{const y=L[x].indexOf(cs[0]),z=[...Array(n).keys()].find(i=>L[i][y]===cs[1]),w=L[z].indexOf(cs[2]),o=16+h*160,P=[[o+16,170],[o+16,50],[o+112,50],[o+112,170]];const e=L[x][w];res.push(e);[cs[0],cs[1],cs[2],e].forEach((d,i)=>{const a=P[i],b=P[(i+1)%4];g.line(...a,...b,i===3?'red':['teal','purple','gold'][i],i===3?5:4,i===3?'6 4':undefined);const mx=(a[0]+b[0])/2,my=(a[1]+b[1])/2;g.node(mx,my,'ABCDEFGH'[d],'white',11,'ink',i===3?'red':'line')});P.forEach((p,i)=>g.node(p[0],p[1],[x,y,z,w][i]+1,i%2?'muted':'ink',12,'white'))});out('Colours '+cs.map(d=>'ABCDEFGH'[d]).join(', ')+'. The closing links (red) have the colours '+'ABCDEFGH'[res[0]]+' and '+'ABCDEFGH'[res[1]]+': '+(res[0]===res[1]?'equal.':'different! We can switch between them.'))};
 t.pick('Square',['mixed square','clock table'],v=>{k=v;go(1)});t.button('Two new walks',()=>go(1));out=t.say();go(1);
});
const loop=(g,o,cs,on,lab)=>{const P=[[o,160],[o,44],[o+92,44],[o+92,160]];cs.forEach((d,i)=>{const a=P[i],b=P[(i+1)%4],h=on.includes(i);g.line(...a,...b,h?d[1]:'line',h?7:2.4);const mx=(a[0]+b[0])/2,my=(a[1]+b[1])/2;g.node(mx,my,d[0],h?d[1]:'white',12,h?'white':'ink',h?undefined:'line')});P.forEach(p=>g.circle(p[0],p[1],7,'ink'))};
steps('swapcolour','A switch for two colours',['Two walks with the colours 1, 2, 3. The closing links have the colours c and d.','Position 1: opposite links with the colours c, 2 in the left loop and 1, 3 in the right loop.','Position 2: 1, 3 in the left loop and 2, d in the right loop. Same dots, but d in place of c.'],(i,g)=>{
 const a=[['1','teal'],['2','purple'],['3','gold'],['c','red']],b=[['1','teal'],['2','purple'],['3','gold'],['d','blue']];loop(g,34,a,i===0?[0,1,2,3]:i===1?[1,3]:[0,2]);loop(g,194,b,i===0?[0,1,2,3]:i===1?[0,2]:[1,3]);
},190);
steps('swaplink','A switch for two links',['e and f have the same base colour. The colours d, d′ and c′ close two loops.','Cover the ends of e: d and d′ on the left, c′ on the right.','Cover the ends of f: c′ on the left, d and d′ on the right.'],(i,g)=>{
 const S=[['d','teal'],['c′','purple'],['d′','gold'],['e','muted']],T=[['d','teal'],['c′','purple'],['d′','gold'],['f','muted']];loop(g,34,S,i===0?[0,1,2,3]:i===1?[0,2]:[1]);loop(g,194,T,i===0?[0,1,2,3]:i===1?[1]:[0,2]);if(i===1){g.circle(194,160,11,'none','line',2);g.circle(286,160,11,'none','line',2);g.text(240,182,'not covered','muted',12)}if(i===2){g.circle(34,160,11,'none','line',2);g.circle(126,160,11,'none','line',2);g.text(80,182,'not covered','muted',12)}
},196);
widget('hub','One of five',t=>{
 const c=t.canvas(270);let k=2,out;const go=()=>{const g=c.clear(),cx=160,cy=135;const pair=(x,y,a,col,r)=>{const dx=9*Math.cos(a+Math.PI/2),dy=9*Math.sin(a+Math.PI/2);g.line(x-dx,y-dy,x+dx,y+dy,'line',2);g.circle(x-dx,y-dy,r,col);g.circle(x+dx,y+dy,r,col);return [[x-dx,y-dy],[x+dx,y+dy]]};
  for(let j=1;j<=5;j++){const a=-Math.PI/2+(j-1)*2*Math.PI/5,on=j===k,X=r=>cx+r*Math.cos(a),Y=r=>cy+r*Math.sin(a);const G=[[X(78),Y(78)],[X(112),Y(112)]];const u=9*Math.cos(a+Math.PI/2),v=9*Math.sin(a+Math.PI/2);if(on){g.line(G[0][0]-u,G[0][1]-v,G[1][0]-u,G[1][1]-v,'teal',5);g.line(G[0][0]+u,G[0][1]+v,G[1][0]+u,G[1][1]+v,'gold',5)}pair(...G[1],a,on?'red':'muted',6);pair(...G[0],a,'ink',5);
   g.line(X(20),Y(20),X(64),Y(64),on?'purple':'line',2,'4 4');if(on)g.arrow(X(52),Y(52),X(24),Y(24),'purple',5,1);else g.arrow(X(36),Y(36),X(64),Y(64),'purple',5,1);g.node(X(44),Y(44),j,on?'purple':'lilac',10,on?'white':'ink')}
  g.circle(cx,cy,17,'sand','gold',2);g.circle(cx-7,cy,5,'ink');g.circle(cx+7,cy,5,'ink');out('Link '+k+' (red) is swallowed by two coloured links. Switch '+k+' turns to the hub in the middle. The other four switches cover their own partner links.')};
 t.slider('Chosen link',1,5,2,v=>{k=v;go()});out=t.say();go();
});
const ADJ=[[3,6],[2,7],[0,2,6],[0,5],[1,3,7],[1,4]];
widget('template','Every choice can be matched',t=>{
 const c=t.canvas(200);let k='5, 6',out;const go=()=>{const g=c.clear(),q=k.split(', ').map(v=>+v-1),R=new Set([0,1,2,3,...q]),m={};const aug=(x,seen)=>{for(const y of ADJ[x])if(R.has(y)&&!seen.has(y)){seen.add(y);if(m[y]===undefined||aug(m[y],seen)){m[y]=x;return true}}return false};ADJ.forEach((_,x)=>aug(x,new Set()));const X=x=>45+x*46,Y=y=>22+y*39.5;ADJ.forEach((A,x)=>A.forEach(y=>g.line(X(x),50,Y(y),150,'line',1.6)));Object.entries(m).forEach(([y,x])=>g.line(X(x),50,Y(+y),150,'teal',5));ADJ.forEach((_,x)=>g.cell(X(x)-13,34,26,24,'ABCDEF'[x],'purple','white',13));for(let y=0;y<8;y++)g.node(Y(y),158,y+1,R.has(y)?(y<4?'ink':'gold'):'mist',13,R.has(y)?'white':'muted');g.text(160,16,'six boxes','muted',12);g.text(80,190,'fixed','muted',12);g.text(240,190,'optional','muted',12);out('Chosen: balls '+k.replace(', ',' and ')+'. '+Object.entries(m).sort((a,b)=>a[1]-b[1]).map(([y,x])=>'ABCDEF'[x]+' takes '+(+y+1)).join(', ')+'.')};
 t.pick('Two optional balls',['5, 6','5, 7','5, 8','6, 7','6, 8','7, 8'],v=>{k=v;go()});out=t.say();go();
});
scene('machine','One round of the addition machine',3,(i,g)=>{
 const dot=(x,y,c,r)=>g.circle(x,y,r||5,c||'ink'),base=(x,y,on)=>{g.line(x,y,x,y+24,on?'purple':'line',on?5:2);dot(x,y);dot(x,y+24)};
 g.text(28,9,'stock of base links','muted',12,'start');const J=[14,38,62,86,110,134,220,264];J.forEach((x,j)=>base(x,24,j>5?i===0:i<3));
 g.text(4,96,'boxes','muted',12,'start');for(let b=0;b<3;b++){const x=62+b*98,y=126,O=[...Array(8)].map((_,j)=>[x+26*Math.cos((j+.5)*Math.PI/4),y+26*Math.sin((j+.5)*Math.PI/4)]);for(let j=0;j<8;j++){const col=j%2===0,on=i<2?col:!col;g.line(...O[j],...O[(j+1)%8],on?(col?(j===0?['teal','gold','blue'][b]:'red'):'purple'):'line',on?5:1.6)}O.forEach(p=>dot(...p,'ink',4));g.text(x,y,i<2?'closed':'open','muted',11)}
 if(i>0){g.line(178,48,220,48,'teal',5);g.line(220,24,264,48,'gold',5);g.line(264,24,306,24,'blue',5);dot(220,24);dot(220,48);dot(264,24);dot(264,48)}
 if(i===3){for(let j=0;j<5;j++)g.line(J[j],48,J[j+1],24,'red',4);for(let j=0;j<6;j++){dot(J[j],24);dot(J[j],48)}dot(J[0],24,'gold',9);dot(J[5],48,'gold',9)}
 g.node(178,48,'x','gold',11);g.node(306,24,'y','gold',11);
 return ['A new row x and a new column y must be covered. All boxes are closed: they show their coloured links.','A bridge joins x and y. It takes two base links out of the stock and uses three box colours again.','The three boxes open. Now they show base links. Nine other colours (red) are missing.','A chain brings missing colours back. At its ends one row and one column stay free (gold).'][i];
},164);
widget('chain','Alternate and walk',t=>{
 const c=t.canvas(150);let k=4,out;const go=()=>{const g=c.clear(),n=2*k+2,X=j=>18+j*(284/(n-1)),Y=j=>j%2?108:44;for(let j=0;j+1<n;j++)g.line(X(j),Y(j),X(j+1),Y(j+1),j%2?'red':'purple',j%2?5:4);for(let j=0;j<n;j++)g.circle(X(j),Y(j),j===0||j===n-1?10:6,j===0||j===n-1?'gold':'ink');g.text(4,14,'rows','muted',12,'start');g.text(4,140,'columns','muted',12,'start');out(k+' new colours (red) and '+(k+1)+' base links (violet). The red links cover '+2*k+' of the '+(2*k+2)+' dots. One row and one column are left over (gold).')};
 t.slider('Missing colours',1,12,4,v=>{k=v;go()});out=t.say();go();
});
steps('assembly','Filling the network',['The dots and colours are divided into three parts.','The random step fills almost all of the big part. A few dots and colours are left.','The addition machine takes them in. It returns base links, one row, one column and one colour.','The absorber swallows the ends of the base links. n − 1 links are done.'],(i,g)=>{
 const B=[['rows',30],['columns',84],['colours',138]],xs=[[6,170],[182,62],[250,64]];B.forEach(([s,y],r)=>{g.text(6,y-8,s,'muted',12,'start');xs.forEach(([x,w],j)=>g.rect(x,y,w,24,'mist','line',4));if(i>0)g.rect(6,y,156,24,'teal',undefined,4);if(i===1)g.rect(163,y,12,24,'gold',undefined,2);if(i>1){g.rect(163,y,12,24,'purple',undefined,2);g.rect(182,y,r<2?30:56,24,'purple',undefined,4);if(r<2)g.rect(214,y,24,24,i===2?'gold':'red',undefined,2);g.rect(240,y,4,24,'ink')}if(i>2)g.rect(250,y,64,24,'red',undefined,4)});g.text(90,176,'random step','ink',12);g.text(212,176,'machine','ink',12);g.text(284,176,'absorber','ink',12);
},186);
widget('fano','Seven points, seven triples',t=>{
 const c=t.canvas(230);const P=[[160,20],[108,112],[56,204],[212,112],[264,204],[160,142],[160,204]];const L=[[0,1,2],[0,3,4],[0,5,6],[2,6,4],[2,5,3],[4,5,1],[1,3,6]];let a=1,b=2,out;const go=()=>{const g=c.clear(),dr=(l,col,w)=>{if(l===6)g.circle(160,142,60,'none',col,w);else g.line(...P[L[l][0]],...P[L[l][2]],col,w)};L.forEach((_,l)=>dr(l,'line',2.4));dr(a-1,'teal',6);dr(b-1,'purple',6);const s=L[a-1].filter(x=>L[b-1].includes(x));P.forEach((p,i)=>g.node(p[0],p[1],i+1,a!==b&&s.includes(i)?'red':'ink',12,'white'));out(a===b?'Choose two different triples.':'Triples '+a+' and '+b+' meet in point '+(s[0]+1)+'. So they are not separate.')};
 t.slider('First triple',1,7,1,v=>{a=v;go()});t.slider('Second triple',1,7,2,v=>{b=v;go()});out=t.say();go();
});
lesson({scene:'machine',frames:[0,1,2,3],title:'The addition machine',question:'What happens to a box when its first colour is needed elsewhere?',options:['It opens and shows four base links','It is thrown away','It gets a new colour'],correct:0,link:'Its eight dots stay covered. Three other colours become free, and the chain uses them again.',next:['chain','swaplink','hub']});
})();
