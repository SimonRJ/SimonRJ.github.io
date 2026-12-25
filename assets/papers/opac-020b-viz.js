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
{ // ---- second pass ----
const mn=v=>String(v).replace('-','−'),sum=a=>a.reduce((x,y)=>x+y,0),sup=n=>String(n).replace(/\d/g,q=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[q]);
const six=['x²','y²','z²','xy','xz','yz'];
widget('mix','A matrix mixes, a shuffle does not',t=>{
 const c=t.canvas(150);const M={'shuffle: x → y → z → x':[[0,1,0],[0,0,1],[1,0,0]],'shuffle: x ↔ y':[[0,1,0],[1,0,0],[0,0,1]],'matrix: x → x + y':[[1,1,0],[0,1,0],[0,0,1]],'matrix: x → x + 2z, y → y − x':[[1,0,2],[-1,1,0],[0,0,1]]};const P=[[0,0],[1,1],[2,2],[0,1],[0,2],[1,2]];let m=Object.keys(M)[2],s=0,out;const go=()=>{const g=c.clear(),A=M[m],[i,j]=P[s],v=P.map(([a,b])=>a===b?A[i][a]*A[j][a]:A[i][a]*A[j][b]+A[i][b]*A[j][a]);g.rect(6,14,148,128,'mint','none',6);g.rect(166,14,148,128,'lilac','none',6);g.text(80,26,'squares','teal',12);g.text(240,26,'mixed products','purple',12);v.forEach((q,k)=>{const x=(k<3?30:190)+(k%3)*50,h=Math.abs(q)*18;g.line(x-14,104,x+14,104,'muted',1.5);if(q)g.rect(x-12,q>0?104-h:104,24,h,k<3?'teal':'purple','none',2);if(q)g.text(x,q>0?96-h:92,mn(q),'ink',12);g.text(x,130,six[k],'muted',13)});const L=v.map((q,k)=>[q,k]).filter(q=>q[0]);out(six[s]+' becomes '+L.map(([q,k],z)=>(z?(q<0?' − ':' + '):q<0?'−':'')+(Math.abs(q)===1?'':Math.abs(q))+six[k]).join('')+'. '+(m[0]==='s'?'It stays on its own side.':L.some(q=>q[1]<3)&&L.some(q=>q[1]>2)?'Both sides appear: the matrix has mixed them.':'Here only one side appears.'))};
 t.pick('Change',Object.keys(M),v=>{m=v;go()}).value=m;t.pick('Product',six,v=>{s=six.indexOf(v);go()}).value=six[0];out=t.say();go();
});
widget('differ','A constant part and differences',t=>{
 const c=t.canvas(170);let v=[4,1,-2],out;const go=()=>{const g=c.clear(),m=sum(v)/3,D=v.map(x=>x-m),f=x=>mn(+x.toFixed(2));[[v,'ink','the pattern'],[[m,m,m],'teal','constant part'],[D,'purple','differences']].forEach(([L,co,s],b)=>{const X=10+b*106;g.line(X,88,X+92,88,'line',1.5);L.forEach((q,i)=>{const h=Math.abs(q)*10;g.rect(X+4+i*30,q>=0?88-h:88,24,Math.max(h,1),co==='ink'?'gold':co,'none',2)});g.text(X+46,160,s,co,12.5);if(b)g.text(X-8,88,b===1?'=':'+','ink',16)});out('Coefficients of x², y², z²: '+v.map(f).join(', ')+'. Constant part: '+f(m)+' each. Differences: '+D.map(f).join(', ')+', with sum 0. A shuffle moves the gold and the purple bars, but never the green ones.')};const S0=[];
 ['x²','y²','z²'].forEach((n,i)=>S0[i]=t.slider(n,-5,5,v[i],q=>{v[i]=q;go()}));t.button('Shuffle',()=>{v=[v[2],v[0],v[1]];v.forEach((q,i)=>S0[i].set(q));go()},t.row());out=t.say();go();
});
widget('average','Count copies with an average',t=>{
 const c=t.canvas(170);const X={'(3) nothing changes':[1,1,1],'(2,1) differences':[2,0,-1],'(1,1,1) signs':[1,-1,1]},F={'products of degree 1':[3,1,0],'products of degree 2':[6,2,0],'products of degree 3':[10,2,1]};let a='(2,1) differences',b='products of degree 2',out;const go=()=>{const g=c.clear(),u=X[a],w=F[b],n=[1,3,2],s=u.map((q,i)=>q*w[i]);['','stay','swap two','turn all'].forEach((q,i)=>i&&g.text(60+i*68,14,q,'muted',12));[['how many',n,'mist','ink'],['atom',u,'mint','ink'],['family',w,'lilac','ink'],['product',s,'sand','ink'],['times how many',s.map((q,i)=>q*n[i]),'gold','white']].forEach(([q,L,f,tc],r)=>{g.text(88,38+r*28,q,'muted',11.5,'end');L.forEach((z,i)=>g.cell(98+i*68,26+r*28,60,24,mn(z),f,tc,14))});const T=sum(s.map((q,i)=>q*n[i]));out('Sum of the last row: '+T+'. Divided by the 6 shuffles: '+T/6+'. So the atom '+a.split(' ')[0]+' occurs '+T/6+(T/6===1?' time':' times')+' in the '+b+' in x, y, z.')};
 t.pick('Atom',Object.keys(X),v=>{a=v;go()}).value=a;t.pick('Family',Object.keys(F),v=>{b=v;go()}).value=b;out=t.say();go();
});
const nmv=v=>red(v)?show(v)+'̄':show(v);
widget('rowrule','Build a row in two colours',t=>{
 const c=t.canvas(120);let R=[0,1,2,2],out;const go=()=>{const g=c.clear();for(let v=0;v<8;v++)g.cell(20+v*36,6,32,24,show(v),red(v)?'red':'blue','white',13);g.text(160,42,'small → large','muted',11.5);const bad=j=>j&&(R[j]<R[j-1]||(R[j]===R[j-1]&&red(R[j])));cells(g,R,(320-R.length*46)/2,60,46,{edge:j=>bad(j)?'gold':'none'});const B=R.map((_,j)=>j).filter(bad),w=sum(R.map(v=>v>>1)),b=R.filter(red).length;out(B.length?'Not allowed: '+B.map(j=>say(R[j])+' after '+say(R[j-1])).join('; ')+'.':'Allowed. Weight '+w+', barred numbers '+b+'. In the master formula this row is the term t'+sup(4)+(w?' u'+(w>1?sup(w):''):'')+(b?' v'+(b>1?sup(b):''):'')+'.')};
 [0,1,2,3].forEach(j=>t.slider('Box '+(j+1),0,7,R[j],v=>{R[j]=v;go()}));out=t.say();go();
});
const shuf={'nothing moves':[0,1,2],'x ↔ y':[1,0,2],'y ↔ z':[0,2,1],'x → y → z → x':[1,2,0]};
widget('fixed','Which products stay fixed?',t=>{
 const c=t.canvas(170);let s='x ↔ y',k=3,out;const nme=e=>e.map((q,i)=>q?'xyz'[i]+(q>1?sup(q):''):'').join('')||'1';const go=()=>{const g=c.clear(),p=shuf[s],L=[];for(let a=k;a>=0;a--)for(let b=k-a;b>=0;b--)L.push([a,b,k-a-b]);const ok=e=>e.every((q,i)=>e[p[i]]===q);L.forEach(e=>{const x=160+(e[1]-e[0])*Math.min(44,126/k),y=18+(k-e[2])*0+e[2]*0+(e[0]+e[1])*Math.min(36,128/Math.max(k,1));g.rect(x-23,y-11,46,22,ok(e)?'teal':'mist','none',5);g.text(x,y,nme(e),ok(e)?'white':'muted',12)});const n=L.filter(ok).length;out('Degree '+k+': '+L.length+' products, and '+n+(n===1?' stays':' stay')+' fixed (green). Letters that change places must have the same exponent. So H'+'₀₁₂₃₄'[k]+' = '+n+' for this shuffle.')};
 t.pick('Shuffle',Object.keys(shuf),v=>{s=v;go()}).value=s;t.slider('Degree',1,4,k,v=>{k=v;go()});out=t.say();go();
});
widget('series','Multiply the choices of the cycles',t=>{
 const c=t.canvas(170);let x=[1,1,0],out;const go=()=>{const g=c.clear(),K=8,p=[1,...Array(K).fill(0)],F=[];[1,2,3].forEach((i,z)=>{for(let j=0;j<x[z];j++){F.push(i===1?'1/(1−u)':'1/(1−u'+sup(i)+')');for(let q=i;q<=K;q++)p[q]+=p[q-i]}});const M=Math.max(...p);p.forEach((v,k)=>{const h=110*v/M;g.rect(14+k*33,136-h,27,Math.max(h,1),'teal','none',3);g.text(27+k*33,128-h,v,'ink',12);g.text(27+k*33,150,k,'muted',11.5)});g.text(160,165,'degree k','muted',11);out((F.length?'Product of '+F.join(' · '):'No cycles: the series is 1')+'. The bars are the numbers H₀, H₁, H₂, … A cycle of length 2 adds 0, 2, 4, … to the degree.')};
 ['Fixed letters','2-cycles','3-cycles'].forEach((n,i)=>t.slider(n,0,3,x[i],v=>{x[i]=v;go()}));out=t.say();go();
});
widget('join','Join a row and a column',t=>{
 const c=t.canvas(190);const Q=[[[1,1,3],[2,4]],[[2,2,3],[1,3]],[[1,2,2],[1,2]],[[3,3,4],[2,3]],[[2,4,4],[3,4]]];let i=0,d=false,out;const go=()=>{const g=c.clear(),[r,k]=Q[i],s=30,F=k[0]<=r[0];if(!d){r.forEach((v,j)=>g.cell(110+j*(s+2),14,s,s,v,'teal','white',15));k.forEach((v,j)=>g.cell(40,14+j*(s+2),s,s,v,'gold','white',15));g.text(158,62,'row','teal',12);g.text(55,96,'column','gold',12)}else{const X=100,Y=14;if(F){g.cell(X,Y,s,s,k[0],'gold','white',15);r.forEach((v,j)=>g.cell(X+(j+1)*(s+2),Y,s,s,v,'teal','white',15));k.slice(1).forEach((v,j)=>g.cell(X,Y+(j+1)*(s+2),s,s,v,'gold','white',15))}else{r.forEach((v,j)=>g.cell(X+j*(s+2),Y,s,s,v,'teal','white',15));k.forEach((v,j)=>g.cell(X,Y+(j+1)*(s+2),s,s,v,'gold','white',15))}}out(d?(F?'The column starts with '+k[0]+', which is not larger than '+r[0]+'. So the corner comes from the column: hook (3|1).':'The row starts with '+r[0]+', which is smaller than '+k[0]+'. So the corner comes from the row: hook (2|2).')+' The shape tells us how to undo it.':'A row of three, which may repeat numbers, and a column of two, which may not. Compare their first numbers.')};
 const r=t.row();t.button('Join or separate',()=>{d=!d;go()},r);t.button('Another pair',()=>{i=(i+1)%Q.length;d=false;go()},r);out=t.say();go();
});
widget('altsum','Peel off one hook',t=>{
 const c=t.canvas(180);let k=1,l=2,i=0,out;const hk=(g,X,Y,a,b,co,s=13)=>{for(let j=0;j<=a;j++)g.rect(X+j*s,Y,s-2,s-2,co,'none',2);for(let j=1;j<=b;j++)g.rect(X,Y+j*s,s-2,s-2,co,'none',2)};const go=()=>{const g=c.clear();i=Math.min(i,l);for(let j=0;j<=i;j++){const Y=8+j*(170/(l+1)),b=l-j,s=Math.min(13,150/((l+1)*(l+1.6)));g.text(16,Y+10,j%2?'−':'+',j%2?'red':'teal',18);g.text(66,Y+10,'H'+'₀₁₂₃₄₅₆₇₈'[k+1+j]+(b?' E'+'₀₁₂₃₄'[b]:''),'ink',15);g.text(100,Y+10,'=','ink',14);hk(g,120,Y,k+j,b,j===0?'purple':'gold',s);if(b){g.text(206,Y+10,'+','ink',14);hk(g,222,Y,k+j+1,b-1,j===i?'red':'gold',s)}}out(i<l?'We want the purple hook ('+k+'|'+l+'). After this line the red hook ('+(k+i+1)+'|'+(l-i-1)+') is still too much. Take it away with the next line.':'All gold hooks cancel. Only the purple hook ('+k+'|'+l+') is left, after '+(l+1)+(l?' lines.':' line.'))};
 t.slider('Arm k',0,3,k,v=>{k=v;go()});t.slider('Leg ℓ',0,3,l,v=>{l=v;i=0;go()});t.button('Next line',()=>{i=i<l?i+1:0;go()},t.row());out=t.say();go();
});
widget('longrow','One formula for all lengths',t=>{
 const c=t.canvas(120);const Q={'(1)':[[1],n=>n-1,'n − 1'],'(2)':[[2],n=>n*(n-1)/2-n,'n(n − 1)/2 − n'],'(1,1)':[[1,1],n=>n*(n-1)/2-n+1,'n(n − 1)/2 − n + 1']};let m='(2)',n=7,out;const go=()=>{const g=c.clear(),[mu,f,s]=Q[m],T=sum(mu),first=n-T,ok=first>=mu[0];const L=[first,...mu];L.forEach((q,r)=>{for(let j=0;j<Math.max(q,0);j++)g.rect(16+j*26,12+r*28,23,24,r?'gold':ok?'teal':'red','none',3)});out('n = '+n+', μ = '+m+'. '+(ok?'μ[n] has the rows '+L.join(', ')+'. When nothing moves, x₁ = '+n+' and the polynomial gives '+s+' = '+f(n)+'. This is the dimension of the atom.':'The first row would have '+first+(first===1?' box':' boxes')+' and be shorter than the second. So μ[n] does not exist yet.'))};
 t.pick('μ',Object.keys(Q),v=>{m=v;go()}).value=m;t.slider('n',2,11,n,v=>{n=v;go()});out=t.say();go();
});
widget('rename','From t to w',t=>{
 const c=t.canvas(150);let a=3,b=1,d=1,out;const go=()=>{b=Math.min(b,a);d=Math.min(d,b);sb.set(b);sd.set(d);const g=c.clear(),mu=[a,b,d],co=['teal','purple','gold'];mu.forEach((n,i)=>{g.text(18,25+i*34,'t'+'₁₂₃'[i],'ink',15);for(let j=0;j<n;j++)for(let z=0;z<=i;z++)g.rect(38+j*46+z*13,14+i*34,11,22,co[z],'none',2)});[0,1,2].forEach(z=>{g.rect(38+z*92,124,11,16,co[z],'none',2);g.text(56+z*92,132,'w'+'₁₂₃'[z]+': '+sum(mu.slice(z)),co[z],13,'start')});const e=(v,q)=>q?v+(q>1?sup(q):''):'';out('t₁ = w₁, t₂ = w₁w₂, t₃ = w₁w₂w₃. Each box of row 2 brings one w₁ and one w₂. So '+mu.map((q,i)=>e('t'+'₁₂₃'[i],q)).filter(Boolean).join(' ')+' = '+[0,1,2].map(z=>e('w'+'₁₂₃'[z],sum(mu.slice(z)))).filter(Boolean).join(' ')+'.')};
 t.slider('Row 1',1,6,a,v=>{a=v;go()});const sb=t.slider('Row 2',0,6,b,v=>{b=v;go()}),sd=t.slider('Row 3',0,6,d,v=>{d=v;go()});out=t.say();go();
});
widget('telescope','A sum that collapses',t=>{
 const c=t.canvas(120);let l=2,d=false,out;const go=()=>{const g=c.clear(),w=300/(l+1);for(let j=0;j<=l;j++){const X=10+j*w,s=j%2?'−':'+';g.text(X+7,42,s,j%2?'red':'teal',18);[j,j+1].forEach((q,z)=>{const gone=d&&q>0&&q<=l,no=q===l+1;g.cell(X+16+z*Math.min(34,(w-18)/2),28,Math.min(32,(w-20)/2),28,'a'+'₀₁₂₃₄₅'[q],gone?'mist':no?'sand':['purple','teal','blue','gold','red'][q],gone||no?'muted':'white',14)})}g.text(160,92,d?'left: a₀':'',"purple",18,'middle',700);out(d?'Every a from 1 to '+l+' appears once with plus and once with minus. The last one, a'+'₀₁₂₃₄₅'[l+1]+', counts fillings with no bars but with a barred marked cell. There are none.':'Each pair is one N, split into red and blue marked cells. Press the button to cancel.')};
 t.slider('Leg ℓ',1,4,l,v=>{l=v;d=false;go()});t.button('Cancel, or show again',()=>{d=!d;go()},t.row());out=t.say();go();
});
const sh2={'(2)':[2],'(3)':[3],'(2,1)':[2,1],'(3,1)':[3,1],'(2,2)':[2,2],'(3,2)':[3,2]};
widget('partner','Every red one has a blue partner',t=>{
 const c=t.canvas(140);let m='(2,2)',b=1,w=2,i=0,out;const go=()=>{const g=c.clear(),mu=sh2[m],A=[...fill(mu,b,w)].filter(T=>{const R=T[T.length-1];return R[marked(R)]&1}),B=[...fill(mu,b-1,w+1)].filter(T=>{const R=T[T.length-1];return!(R[marked(R)]&1)});i=A.length?i%A.length:0;if(A.length){const T=A[i],U=T.map(r=>r.slice()),z=marked(U[U.length-1]);U[U.length-1][z]++;[[T,10],[U,186]].forEach(([Y,x])=>Y.forEach((r,q)=>cells(g,r,x,14+q*42,42,{edge:j=>q===Y.length-1&&j===marked(r)?'gold':'none'})));g.arrow(142,54,180,54,'gold',2.5);g.text(70,120,b+(b===1?' bar':' bars')+', weight '+w,'muted',11.5);g.text(246,120,(b-1)+(b===2?' bar':' bars')+', weight '+(w+1),'muted',11.5)}else g.text(160,60,'no filling','muted',16);out('Red marked cell, '+b+(b===1?' bar':' bars')+', weight '+w+': '+A.length+'. Blue marked cell, '+(b-1)+(b===2?' bar':' bars')+', weight '+(w+1)+': '+B.length+'. '+(A.length?'Pair '+(i+1)+' of '+A.length+'.':''))};
 t.pick('Shape',Object.keys(sh2),v=>{m=v;i=0;go()}).value=m;t.slider('Bars',1,3,b,v=>{b=v;i=0;go()});t.slider('Weight',0,4,w,v=>{w=v;i=0;go()});t.button('Next pair',()=>{i++;go()},t.row());out=t.say();go();
});
widget('wording','Two wordings, two counts',t=>{
 const c=t.canvas(170);let m='(2)',k=1,pg=0,out;const go=()=>{const g=c.clear(),mu=sh2[m],A=[...fill(mu,1,k)],s=24,per=6;pg%=Math.max(1,Math.ceil(A.length/per));let p=0,q=0;A.forEach((T,i)=>{const R=T[T.length-1],u=R[marked(R)]&1,v=R[R.length-1]&1;if(u)p++;if(v)q++;const z=i-pg*per;if(z<0||z>=per)return;const x=14+(z%3)*104,y=8+Math.floor(z/3)*84;T.forEach((r,h)=>cells(g,r,x,y+h*s,s,{}));g.text(x,y+62,'marked '+(u?'✓':'✗'),u?'teal':'red',11,'start');g.text(x+56,y+62,'last '+(v?'✓':'✗'),v?'teal':'red',11,'start')});out('Shape '+m+', hook ('+k+'|0). All '+A.length+' fillings with 1 bar and weight '+k+'. Marked cell red: '+p+', the true number. Last entry red: '+q+(p===q?', the same here.':', which is too few.'))};
 t.pick('Shape',Object.keys(sh2),v=>{m=v;pg=0;go()}).value=m;t.slider('Weight k',0,3,k,v=>{k=v;pg=0;go()});t.button('More fillings',()=>{pg++;go()},t.row());out=t.say();go();
});
widget('boxes','Put cycles into boxes',t=>{
 const c=t.canvas(170);const Q={'3, 1':[3,1],'2, 2':[2,2],'2, 1, 1':[2,1,1],'4':[4]},Y={'four single things':[1,1,1,1],'one pair, two single':[2,1,1],'two pairs':[2,2],'a ring of three, one single':[3,1],'a ring of four':[4]};let a='2, 2',y='two pairs',i=0,out;const go=()=>{const g=c.clear(),al=Q[a],cy=Y[y],R=[],rec=(j,left,A)=>{if(j===cy.length){R.push(A.slice());return}left.forEach((v,b)=>{if(v>=cy[j]){left[b]-=cy[j];A.push(b);rec(j+1,left,A);A.pop();left[b]+=cy[j]}})};rec(0,al.slice(),[]);i=R.length?i%R.length:0;const w=300/al.length,co=['teal','purple','gold','blue'],at=al.map(()=>0);al.forEach((n,b)=>{g.rect(12+b*w,40,w-8,84,'none','muted',6);g.text(8+b*w+w/2,138,'size '+n,'muted',12)});if(R.length)R[i].forEach((b,j)=>{for(let z=0;z<cy[j];z++){const n=at[b]++;g.circle(8+b*w+w/2+(al[b]>1?(n%2?16:-16):0),64+Math.floor(n/2)*34,12,co[j])}});else g.text(160,82,'impossible','red',16);out('Things of one colour form a cycle and must stay together. There '+(R.length===1?'is 1 way':'are '+R.length+' ways')+' to fill the boxes. This is M for the sizes '+a+' at this shuffle.')};
 t.pick('Box sizes',Object.keys(Q),v=>{a=v;i=0;go()}).value=a;t.pick('Cycles',Object.keys(Y),v=>{y=v;i=0;go()}).value=y;t.button('Next way',()=>{i++;go()},t.row());out=t.say();go();
});
}
lesson({scene:'tails',frames:[0,1,2,3],title:'Swap the tails',question:'What happens to the sign when two rows exchange their tails?',options:['It flips','It stays the same','It becomes 0'],correct:0,link:'So a filling and its partner cancel in the signed count.',next:['toggle','count','budget']});
})();
