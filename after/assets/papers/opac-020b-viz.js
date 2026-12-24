// Pictures for the OPAC-020B explanation. Blue cells are plain numbers, red cells are barred ones.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const S=34;
const show=v=>String(v>>1),red=v=>v&1;
function cells(g,row,x,y,s=S,o={}){row.forEach((v,j)=>{const e=o.edge?.(j);if(v!=null&&e&&e!=='none')g.rect(x+j*s-3,y-3,s+3,s+3,e,'none',5)});row.forEach((v,j)=>{if(v==null)return;g.cell(x+j*s,y,s-3,s-3,show(v),o.dim?.(j)?'mist':red(v)?'red':'blue',o.dim?.(j)?'muted':'white',s*.45);if(red(v))g.line(x+j*s+s*.32,y+s*.2,x+j*s+s*.6,y+s*.2,o.dim?.(j)?'muted':'white',1.6)})}
const say=v=>(red(v)?'barred ':'plain ')+show(v);
const marked=R=>{const m=R[R.length-1];if(m&1)return R.length-1;const f=R.indexOf(m);return f&&R[f-1]===m-1?f-1:f};
steps('letters','Shuffle three letters',['Six products of two letters. Squares are on the left, mixed products are on the right.','Swap x and y. Then x² and y² change places, and so do xz and yz. But z² and xy stay.','Move x to y, y to z and z to x. All products move, but squares stay among squares.','The sums do not change under any shuffle. What remains in each ring is the pattern of differences.'],(i,g)=>{
 const L=[[80,34],[36,112],[124,112]],R=[[240,34],[196,112],[284,112]],A=['x²','y²','z²'],B=['xy','yz','xz'];
 if(i===1){g.arrow(...L[0],...L[1],'gold',2.5,18);g.arrow(...L[1],...L[0],'gold',2.5,18);g.arrow(...R[1],...R[2],'gold',2.5,18);g.arrow(...R[2],...R[1],'gold',2.5,18)}
 if(i===2){for(const P of [L,R])for(let j=0;j<3;j++)g.arrow(...P[j],...P[(j+1)%3],'gold',2.5,18)}
 if(i===3)for(const P of [L,R])g.poly(P,'mint','teal',2);
 L.forEach((p,j)=>g.node(...p,A[j],'teal',16));R.forEach((p,j)=>g.node(...p,B[j],'purple',16));
 if(i===3){g.text(80,148,'x² + y² + z²','teal',13);g.text(240,148,'xy + yz + xz','purple',13)}
},162);
function* fill(mu,bars,wt){const C=[];mu.forEach((a,i)=>{for(let j=0;j<a;j++)C.push([i,j])});const T=mu.map(()=>[]);
 function* go(c,b,w){if(c===C.length){if(b===bars&&w===wt)yield T.map(r=>r.slice());return}
  const [i,j]=C[c];let v=0;if(j){const l=T[i][j-1];v=l+(l&1)}if(i){const u=T[i-1][j];v=Math.max(v,u+(u&1?0:1))}
  for(;w+(v>>1)<=wt;v++){if((v&1)&&b===bars)continue;T[i][j]=v;yield* go(c+1,b+(v&1),w+(v>>1))}T[i].length=j}
 yield* go(0,0,0)}
const rule=(mu,k,l)=>[...fill(mu,l+1,k)].filter(T=>{const R=T[T.length-1];return R[marked(R)]&1});
widget('count','List the fillings',t=>{
 const c=t.canvas(150);const shapes={'(2)':[2],'(1,1)':[1,1],'(3)':[3],'(2,1)':[2,1],'(1,1,1)':[1,1,1],'(4)':[4],'(3,1)':[3,1],'(2,2)':[2,2],'(2,1,1)':[2,1,1]};
 let name='(2,1)',k=1,l=0,at=0,out;
 const go=()=>{const g=c.clear(),L=rule(shapes[name],k,l),n=L.length;at=n?(at%n+n)%n:0;
  if(n){const T=L[at];T.forEach((r,i)=>cells(g,r,34,14+i*38,38,{edge:j=>i===T.length-1&&j===marked(r)?'gold':'none'}));g.text(250,40,(at+1)+' of '+n,'ink',17,'middle',700);g.text(250,66,'gold edge: marked','gold',11.5)}
  else{shapes[name].forEach((a,i)=>{for(let j=0;j<a;j++)g.rect(34+j*38,14+i*38,35,35,'none','line',3)});g.text(250,40,'none','ink',17,'middle',700)}
  out('Shape '+name+', hook ('+k+'|'+l+'): '+(l+1)+(l?' barred numbers':' barred number')+', weight '+k+'. Number of copies: '+n+'.')};
 t.pick('Shape',Object.keys(shapes),v=>{name=v;at=0;go()}).value=name;t.slider('Hook arm k',0,4,1,v=>{k=v;at=0;go()});t.slider('Hook leg ℓ',0,3,0,v=>{l=v;at=0;go()});
 const r=t.row();t.button('‹ Previous',()=>{at--;go()},r);t.button('Next ›',()=>{at++;go()},r);out=t.say();go();
});
widget('cycles','Characters from cycles',t=>{
 const c=t.canvas(110);let x=[2,1,0],out;
 const go=()=>{const g=c.clear(),[a,b,d]=x;let px=16;const n=a+2*b+3*d;
  const ring=(m,col)=>{const R=m===1?0:m===2?13:16,cx=px+R+9;for(let j=0;j<m;j++){const q=-Math.PI/2+j*2*Math.PI/m,Q=q+2*Math.PI/m;if(m>1)g.line(cx+R*Math.cos(q),52+R*Math.sin(q),cx+R*Math.cos(Q),52+R*Math.sin(Q),col,2)}for(let j=0;j<m;j++){const q=-Math.PI/2+j*2*Math.PI/m;g.circle(cx+R*Math.cos(q),52+R*Math.sin(q),5.5,col)}px+=2*R+22};
  for(let j=0;j<a;j++)ring(1,'teal');for(let j=0;j<b;j++)ring(2,'purple');for(let j=0;j<d;j++)ring(3,'gold');
  const C=(m,r)=>r===2?m*(m-1)/2:m;out('n = '+n+'. H₂ = '+(C(a+1,2)+b)+', E₂ = '+(C(a,2)-b)+', "differences" x₁ − 1 = '+(a-1)+'. Hook (1|1): H₂E₁ − H₃ = '+((C(a+1,2)+b)*a-((a+2)*(a+1)*a/6+a*b+d))+'.')};
 ['Fixed things','2-cycles','3-cycles'].forEach((s,j)=>t.slider(s,0,[4,3,2][j],x[j],v=>{x[j]=v;go()}));out=t.say();go();
});
const up=[0,2,3,4],lo=[1,2,4,5];
steps('tails','Swap the tails',['Two rows, each one going up. The box with a gold edge breaks the column rule: a blue 1 stands below a blue 1.','This bad box is in column 2. Cut the lower row behind it and the upper row in front of it.','Exchange the right ends. The upper row now has 3 boxes and the lower one has 5. The sign has changed.','More boxes are bad now, but the same box is still the leftmost one. A second exchange would bring back the start.'],(i,g)=>{
 const sw=i>=2,u=sw?[0,...lo.slice(2)]:up,l=sw?[1,2,...up.slice(1)]:lo,bad=j=>{const a=u[j],b=l[j];return a==null||b<a||(b===a&&!(b&1))};
 const off=i===1?12:0;const put=(row,cut,y,mark)=>{cells(g,row.slice(0,cut),40,y,S,{edge:j=>mark&&bad(j)?'gold':'none'});cells(g,row.slice(cut),40+cut*S+off,y,S,{edge:j=>mark&&bad(j+cut)?'gold':'none'})};
 put(u,1,34,false);put(l,2,34+S+4,true);
 if(i===1){g.line(40+S+4,28,40+S+4,66,'gold',2.5);g.line(40+2*S+4,68,40+2*S+4,106,'gold',2.5)}
 g.text(280,60,sw?'sign −':'sign +',sw?'red':'teal',14)
},136);
widget('toggle','The switch',t=>{
 const c=t.canvas(116);const rows={'barred 0, 1, 1':[1,2,2],'0, barred 1':[0,3],'0, 1, 2, 2':[0,2,4,4],'barred 1, barred 2':[3,5],'0, 0, barred 0, 1':[0,0,1,2]};let R=[1,2,2],out;
 const go=()=>{const g=c.clear(),m=marked(R),b=R.filter(red).length,w=R.reduce((s,v)=>s+(v>>1),0);cells(g,R,(320-R.length*48)/2,22,48,{edge:j=>j===m?'gold':'none'});g.arrow((320-R.length*48)/2+m*48+23,100,(320-R.length*48)/2+m*48+23,74,'gold',2.5);
  out('Marked cell: '+say(R[m])+'. Bars: '+b+'. Weight: '+w+'. Bars plus weight: '+(b+w)+', and this never changes.')};
 t.pick('Last row',Object.keys(rows),v=>{R=rows[v].slice();go()});t.button('Press the switch',()=>{const m=marked(R);R[m]+=red(R[m])?1:-1;go()});out=t.say();go();
});
steps('budget','Every lower box pays one coin',['The hook (2|1) gives 2 bars and 2 units of weight. That is 4 coins.','The first row is free: it can be filled with plain zeros.','Barred zeros cost one bar each. They can only go down the first column.','Plain ones cost one unit of weight each. They can only go along one row. The coins are used up, and the hook (2|1) appears.'],(i,g)=>{
 const s=32;if(i>0)cells(g,[0,0,0,0,0],24,20,s);else for(let j=0;j<5;j++)g.rect(24+j*s,20,s-3,s-3,'none','line',3);
 [[0,1],[0,2],[1,1],[2,1]].forEach(([c,r],j)=>{const on=j<2?i>1:i>2;if(on)cells(g,[j<2?1:2],24+c*s,20+r*s,s);else g.rect(24+c*s,20+r*s,s-3,s-3,'none','line',3)});
 for(let j=0;j<2;j++){g.circle(236+j*32,50,11,i>1?'mist':'red');g.circle(236+j*32,86,11,i>2?'mist':'blue')}
 g.text(252,28,'bars','red',12);g.text(252,110,'weight','blue',12)
},136);
lesson({scene:'tails',frames:[0,1,2,3],title:'Swap the tails',question:'What happens to the sign when two rows exchange their tails?',options:['It flips','It stays the same','It becomes 0'],correct:0,link:'So a filling and its partner cancel in the signed count.',next:['toggle','count','budget']});
})();
