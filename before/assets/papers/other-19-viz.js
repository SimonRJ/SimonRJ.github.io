// Pictures for the Other-19 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
widget('walk','Your own walk',t=>{
 const c=t.canvas(210);let P=[[8,5]],out;const D={North:[0,-1],South:[0,1],West:[-1,0],East:[1,0]},has=(x,y)=>P.some(p=>p[0]===x&&p[1]===y),inside=(x,y)=>x>=0&&x<=16&&y>=0&&y<=10,X=x=>16+18*x,Y=y=>15+18*y;
 const go=m=>{const g=c.clear();for(let x=0;x<17;x++)for(let y=0;y<11;y++)g.circle(X(x),Y(y),1.6,'line');P.slice(1).forEach((p,i)=>g.line(X(P[i][0]),Y(P[i][1]),X(p[0]),Y(p[1]),'teal',4));g.circle(X(P[0][0]),Y(P[0][1]),6,'gold');const e=P[P.length-1];g.circle(X(e[0]),Y(e[1]),6,'purple');const f=Object.values(D).filter(d=>!has(e[0]+d[0],e[1]+d[1])).length;out((m||'')+(P.length-1)+' step'+(P.length===2?'':'s')+'. '+(f?f+' free direction'+(f===1?'':'s')+'.':'Stuck! No free corner is left.'))};
 const r=t.row();Object.keys(D).forEach(k=>t.button(k,()=>{const e=P[P.length-1],n=[e[0]+D[k][0],e[1]+D[k][1]];if(has(...n))go('You have been there. ');else if(!inside(...n))go('The map ends here. ');else{P.push(n);go()}},r));const q=t.row();t.button('One step back',()=>{if(P.length>1)P.pop();go()},q);t.button('Start again',()=>{P=[[8,5]];go()},q);out=t.say();go();
});
const B={1:[[0,1,4]],2:[[0,2,4],[1,1,8]],3:[[0,3,4],[1,1,8],[1,2,24]],4:[[0,4,4],[1,2,40],[1,3,32],[2,2,24]],5:[[0,5,4],[1,2,32],[1,3,64],[1,4,40],[2,2,64],[2,3,80]],6:[[0,6,4],[1,3,80],[1,4,96],[1,5,48],[2,2,112],[2,3,240],[2,4,120],[3,3,80]],7:[[0,7,4],[1,3,56],[1,4,144],[1,5,136],[1,6,56],[2,2,112],[2,3,560],[2,4,416],[2,5,168],[3,3,240],[3,4,280]],8:[[0,8,4],[1,4,144],[1,5,240],[1,6,184],[1,7,64],[2,2,40],[2,3,872],[2,4,1112],[2,5,672],[2,6,224],[3,3,736],[3,4,896],[3,5,448],[4,4,280]],9:[[0,9,4],[1,4,88],[1,5,288],[1,6,376],[1,7,240],[1,8,72],[2,3,1056],[2,4,1984],[2,5,2056],[2,6,1024],[2,7,288],[3,3,1584],[3,4,3064],[3,5,1568],[3,6,672],[4,4,896],[4,5,1008]]};
widget('boxes','Walks sorted by their box',t=>{
 const c=t.canvas(190);let n=6,out;const go=()=>{const g=c.clear(),m=Math.max(...B[n].map(b=>b[2]));g.text(166,12,'longer side L','muted',12);g.text(8,30,'W','muted',12,'start');for(let W=0;W<5;W++){g.text(12,48+W*30,W,'ink',12);for(let L=1;L<10;L++){if(!W)g.text(40+(L-1)*31,28,L,'ink',12);if(L<W)continue;const b=B[n].find(b=>b[0]===W&&b[1]===L);g.cell(26+(L-1)*31,35+W*30,29,26,b?b[2]:'',b?(b[2]>m*.5?'teal':'mint'):W+L<=n?'sand':'mist',b&&b[2]>m*.5?'white':'ink',10)}}out('Walks with '+n+' steps: '+B[n].map(b=>b[2]).join(' + ')+' = '+B[n].reduce((s,b)=>s+b[2],0)+'. Yellow boxes are small enough, but no walk of this length fits them exactly.')};
 t.slider('Steps',1,9,6,v=>{n=v;go()});out=t.say();go();
});
const V=[[1,2],[0,2],[0,1],[1,1],[1,0],[2,0],[3,0],[3,1],[2,1],[2,2],[3,2],[3,3],[2,3],[2,4],[3,4],[4,4],[4,3],[4,2],[5,2],[5,1],[4,1]],id=([x,y])=>x*5+y;
function labels(i){const E=V.slice(1).map((p,k)=>[id(V[k]),id(p)]),cx=Math.floor(i/5),cy=i%5;const f=[...Array(30).keys()],find=a=>f[a]===a?a:(f[a]=find(f[a]));E.forEach(([a,b])=>{if(a>=i&&b>=i)f[find(a)]=find(b)});
 const cut=E.filter(([a,b])=>(a<i)!==(b<i)).map(([a,b])=>{const l=Math.min(a,b),r=Math.max(a,b),v=r-l===1&&Math.floor(l/5)===Math.floor(r/5);const y=l%5;return {l,r,pos:v?y+.5:(Math.floor(l/5)===cx?y:y+(cy>0?0:0)+(Math.floor(l/5)<cx?.01:0)),c:find(r)}}).sort((a,b)=>a.pos-b.pos);
 cut.forEach(e=>{const m=cut.filter(q=>q.c===e.c);e.s=m.length<2?3:m[0]===e?1:2});return cut}
scene('sweep','A line with promises',30,(i,g)=>{
 const X=x=>40+46*x,Y=y=>164-34*y,cx=Math.floor(i/5),cy=i%5,L=labels(i);for(let x=0;x<6;x++)for(let y=0;y<5;y++)g.circle(X(x),Y(y),2,'line');
 V.slice(1).forEach((p,k)=>{const a=id(V[k]),b=id(p),q=V[k],past=a<i&&b<i,cut=(a<i)!==(b<i);g.line(X(q[0]),Y(q[1]),X(p[0]),Y(p[1]),past?'teal':cut?'gold':'line',past?4:cut?4:2.4)});
 V.forEach((p,k)=>{if(k===0||k===V.length-1)g.circle(X(p[0]),Y(p[1]),5,id(p)<i?'teal':'muted')});
 const u=X(cx-.5),v=X(cx+.5),h=Y(cy-.5);g.path(cy?'M'+v+' 184 L'+v+' '+h+' L'+u+' '+h+' L'+u+' 10':'M'+u+' 184 L'+u+' 10','red',2.4,'none','6 4');
 L.forEach(e=>{const a=[Math.floor(e.l/5),e.l%5],b=[Math.floor(e.r/5),e.r%5],m=[(X(a[0])+X(b[0]))/2,(Y(a[1])+Y(b[1]))/2];g.node(m[0],m[1],e.s,e.s===3?'purple':'red',9)});
 return i===0?'The line starts on the left. Nothing is cut yet.':i===30?'All promises are kept. One walk with 20 steps has been built.':'Labels from bottom to top: '+(L.length?L.map(e=>e.s).join(', '):'none')+'. '+(L.some(e=>e.s===3)?'A 3 will lead to an end. ':'')+(L.some(e=>e.s===1)?'Each 1 will be joined to its 2 on the right.':'');
},196);
steps('insert','Changing old promises',['Before: a pair 1, 2. Its promised connection is drawn on the right.','New bend between them: the connection is led through the new crossing. Labels 1, 2, 1, 2.','New bend below the pair: the old lower end becomes an upper end. Labels 1, 1, 2, 2.','A free street 3 above: one new street is joined to it, and the other becomes free. Labels 1, 3, 2.','Or the other way: labels 3, 1, 2.'],(i,g)=>{
 const x=130,arc=(a,b,c)=>{const r=Math.abs(a-b)/2;g.path('M'+x+' '+Math.min(a,b)+' A'+Math.min(90,r+6)+' '+r+' 0 0 1 '+x+' '+Math.max(a,b),c||'gold',3,'none',i?undefined:'6 4')},st=(y,s,n)=>{g.line(n?x-34:40,y,x,y,n?'purple':'teal',4);g.node(x,y,s,n?'purple':'teal',11)},bend=(a,b)=>{g.path('M'+(x-34)+' '+a+' L'+(x-34)+' '+b,'purple',4,'none');g.circle(x-34,(a+b)/2,5,'red')};g.line(x,8,x,180,'line',2,'5 4');
 if(i===0){arc(40,150);st(40,2);st(150,1);return}if(i===1){arc(30,72);arc(116,160);bend(72,116);st(30,2);st(160,1);st(72,1,1);st(116,2,1);return}
 if(i===2){arc(30,164);arc(74,124);bend(124,164);st(30,2);st(74,2);st(124,1,1);st(164,1,1);return}
 if(i===3){arc(40,160);bend(110,160);st(40,2);st(160,1,1);st(110,3,1);g.arrow(x+12,110,x+60,110,'purple',3);g.text(x+74,110,'end','muted',12,'start');return}
 arc(40,104);bend(104,156);st(40,2);st(104,1,1);st(156,3,1);g.arrow(x+12,156,x+60,156,'purple',3);g.text(x+74,156,'end','muted',12,'start');
},188);
widget('prune','The shortest way to finish',t=>{
 const c=t.canvas(190);let k='a pair in a pair',out;
 const Z={'one pair':'100200','side by side':'120102','a pair in a pair':'101202','three layers':'111222','two inside one':'112122'};
 const go=()=>{const g=c.clear(),s=Z[k],n=s.length,Y=i=>172-i*30,X=70,st=[];let tot=0,parts=[];for(let i=0;i<n;i++){g.line(20,Y(i),X,Y(i),s[i]==='0'?'line':'teal',s[i]==='0'?1.5:4);g.text(10,Y(i),s[i],'ink',13)}for(let i=0;i<n;i++){if(s[i]==='1')st.push([i,0]);else if(s[i]==='2'){const [a,l]=st.pop(),q=X+34*l;g.path('M'+X+' '+Y(a)+' L'+q+' '+Y(a)+' L'+q+' '+Y(i)+' L'+X+' '+Y(i),['gold','purple','red'][l],3.4,'none');tot+=i-a+2*l;parts.push((i-a)+(l?' + '+2*l:''));if(st.length)st[st.length-1][1]=Math.max(st[st.length-1][1],l+1)}}g.line(X,6,X,184,'red',2,'6 4');out('Labels from bottom to top: '+[...s].join(', ')+'. Steps needed: '+parts.join(' and ')+', together '+tot+'.')};
 t.pick('State',Object.keys(Z),v=>{k=v;go()}).value=k;out=t.say();go();
});
widget('clock','Two remainders',t=>{
 const c=t.canvas(150);let n=40,out;const go=()=>{const g=c.clear();[[7,84,'teal'],[11,236,'purple']].forEach(([m,x,col])=>{g.circle(x,74,56,'none','line',2);for(let j=0;j<m;j++){const a=-Math.PI/2+j*2*Math.PI/m;g.node(x+50*Math.cos(a),74+50*Math.sin(a),j,j===n%m?col:'mist',11,j===n%m?'white':'muted')}const a=-Math.PI/2+(n%m)*2*Math.PI/m;g.arrow(x,74,x+34*Math.cos(a),74+34*Math.sin(a),col,3)});out(n+' has the remainders '+(n%7)+' (of 7) and '+(n%11)+' (of 11). No other number from 0 to 76 has both.')};
 t.slider('Number',0,76,40,v=>{n=v;go()});out=t.say();go();
});
const C=[1,4,12,36,100,284,780,2172,5916,16268,44100,120292,324932,881500,2374444,6416596,17245332,46466676],Z=[11107224538074654820152678182884,29442884996760677051402398150644,78023796077779727644807609460228,206797849568186990141402577046860,547952781764285893561169365957068,1452142167241575828091155500636684,3847327231644550282490410907667972,10194710293557466193787900071923676];
widget('growth','Three ways to see the growth',t=>{
 const c=t.canvas(176);let k='c(n)^(1/n)',out;const D=[];C.forEach((v,n)=>D[n]=v);Z.forEach((v,j)=>D[72+j]=v);const mu=2.63815853,F={'c(n)^(1/n)':n=>D[n]**(1/n),'square root of c(n)/c(n−2)':n=>D[n-2]?Math.sqrt(D[n]/D[n-2]):NaN,'the same, corrected':n=>D[n-2]?Math.sqrt(D[n]/D[n-2])*((n-2)/n)**(11/64):NaN};const go=()=>{const g=c.clear(),X=n=>36+3.4*n,Y=v=>150-(v-2.4)*150;g.line(36,150,312,150,'ink',1.4);[2.4,2.6,2.8,3,3.2].forEach(v=>g.text(30,Y(v),v,'muted',11,'end'));g.line(36,Y(mu),312,Y(mu),'red',2,'6 4');let last;for(let n=3;n<80;n++)if(D[n]&&isFinite(F[k](n))){const v=F[k](n);if(v<3.3)g.circle(X(n),Y(v),3,n>17?'gold':'teal');last=v}g.text(174,168,'steps n','muted',11);out('At n = 79 the value is '+last.toFixed(6)+'. The red line is 2.638159. Gold dots use the numbers from the paper.')};
 t.pick('Value',Object.keys(F),v=>{k=v;go()}).value=k;out=t.say();go();
});
lesson({scene:'sweep',frames:[0,8,17,30],title:'Labels that look ahead',question:'What does a pair of labels 1 and 2 mean?',options:['These two streets will be joined on the right','These two streets were joined on the left','The walk ends here'],correct:0,link:'The labels are promises about the future. This makes it easy to see how many steps are still needed.',next:['insert','prune','boxes']});
})();
