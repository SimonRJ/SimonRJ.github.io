// Pictures for the Stanley-19 explanation.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const DATA={"1234":["","","","","1"],"1243":["","","","1 1",""],"1324":["","","","1 1",""],"2134":["","","","1 1",""],"1342":["","1 1 1","","0 1 0",""],"1423":["","1 1 1","","0 1 0",""],"2143":["","","1 2 1","",""],"2314":["","1 1 1","","0 1 0",""],"3124":["","1 1 1","","0 1 0",""],"1432":["","1 2 2 1","","",""],"2341":["1 1 1 1","0 1 1 0","0 1 1 0","",""],"2413":["1 1 1 1","0 1 1 0","0 1 1 0","",""],"3142":["1 1 1 1","0 1 1 0","0 1 1 0","",""],"3214":["","1 2 2 1","","",""],"4123":["1 1 1 1","0 1 1 0","0 1 1 0","",""],"2431":["1 2 2 2 1","0 1 2 1 0","","",""],"3241":["1 2 2 2 1","0 1 2 1 0","","",""],"3412":["1 2 2 2 1","0 1 2 1 0","0 1 2 1 0","",""],"4132":["1 2 2 2 1","0 1 2 1 0","","",""],"4213":["1 2 2 2 1","0 1 2 1 0","","",""],"3421":["1 3 4 4 3 1","0 0 1 1 0 0","","",""],"4231":["1 3 4 4 3 1","0 1 3 3 1 0","","",""],"4312":["1 3 4 4 3 1","0 0 1 1 0 0","","",""],"4321":["1 3 5 6 5 3 1","","","",""]};
const SH=['(4)','(3,1)','(2,2)','(2,1,1)','(1,1,1,1)'];
const sm=x=>Math.abs(x-Math.round(x))<1e-9?''+Math.round(x):x.toFixed(2);
widget('imm','A table and three sums',t=>{
 const c=t.canvas(176),P=['123','132','213','321','231','312'],F={'(3)':[0,0,0,0,3,3],'(2,1)':[0,2,2,2,-3,-3],'(1,1,1): determinant':[1,-1,-1,-1,1,1]};let a=1,b=1,k='(2,1)',good=true,out;
 const go=()=>{const A=good?[[1,a,a*b],[a,1+a*a,b+a*a*b],[a*b,b+a*a*b,1+b*b*(1+a*a)]]:[[0,a,b],[b,0,a],[a,b,0]],g=c.clear();
  A.forEach((r,i)=>r.forEach((v,j)=>g.cell(8+j*36,14+i*36,34,34,sm(v),'mist','ink',sm(v).length>4?10:13)));
  const T=P.map((p,i)=>F[k][i]*[...p].reduce((m,x,r)=>m*A[r][x-1],1)),S=T.reduce((x,y)=>x+y,0),mx=Math.max(1,...T.map(Math.abs));g.line(216,8,216,166,'line',1.2);
  T.forEach((v,i)=>{const y=12+i*26,w=Math.abs(v)/mx*70;g.text(138,y+8,P[i],'muted',13);if(v)g.rect(v>0?216:216-w,y,w,16,v>0?'teal':'red','none',3);g.text(v<0?222:210,y+8,sm(v),'ink',12,v<0?'start':'end')});g.text(62,146,'sum '+sm(S),S<-1e-9?'red':'teal',17,'middle',700);
  out(good?'This table is totally non-negative. The sum is '+sm(S)+', so it is not negative.':'This table has no negative entry, but it is not totally non-negative. The sum is '+sm(S)+(S<0?': negative!':'.'))};
 const s=t.pick('Weights',Object.keys(F),v=>{k=v;go()});s.value=k;t.pick('Table',['totally non-negative','only entries ≥ 0'],v=>{good=v[0]==='t';go()});t.slider('a',0,3,a,v=>{a=v;go()},.5);t.slider('b',0,3,b,v=>{b=v;go()},.5);out=t.say();go();
});
widget('coef','Bars for four things',t=>{
 const c=t.canvas(196);let w='3412',out;const col=['teal','purple','gold','blue','red'];
 const go=()=>{const g=c.clear();DATA[w].forEach((s,k)=>{const y=34+k*38,v=s?s.split(' ').map(Number):[];g.text(4,y-8,SH[k],col[k],13,'start',600);g.line(92,y,312,y,'line',1);v.forEach((n,i)=>{const h=n*5;g.rect(98+i*29,y-h,25,h,col[k],'none',2);if(n)g.text(110+i*29,h>14?y-7:y-h-7,n,h>14?'white':'ink',12)});if(!s)g.text(104,y-9,'0','muted',13)});
  const T=DATA[w].map(s=>s?s.split(' ').reduce((a,x)=>a+ +x,0):0);out('w = '+w+'. From left to right: the coefficients of 1, q, q², … The values at q = 1 are '+T.join(', ')+'.')};
 const s=t.pick('w',Object.keys(DATA),v=>{w=v;go()});s.value=w;out=t.say();go();
});
steps('cones','Three nested sets',['The outer set: weights that pass the test with the tables made of blocks of ones. It is easy to describe.','Inside: weights that are non-negative on all totally non-negative tables. This is what we want to know.','Inside again: weights whose Kazhdan–Lusztig numbers are all non-negative. These are certainly good.','For sizes up to ten the inner set is as large as the outer one. So all three are equal.'],(i,g)=>{
 const T=[[40,16],[280,16],[160,170]],C=[160,67],z=(f)=>T.map(p=>[C[0]+(p[0]-C[0])*f,C[1]+(p[1]-C[1])*f]);g.poly(z(1),i===3?'mint':'lilac','purple',2);if(i>0&&i<3)g.poly(z(.74),'sand','gold',2);if(i===2)g.poly(z(.46),'mint','teal',2);
 if(i<3)g.text(160,28,'blocks of ones','purple',13);if(i>0&&i<3)g.text(160,i===2?41:62,i===2?'all good tables':'all good tables','gold',12);if(i===2)g.text(160,60,'KL ≥ 0','teal',13);if(i===3){g.text(160,56,'all three are equal','teal',16,'middle',700);g.text(160,80,'for n ≤ 10','teal',14)}
},184);
const MX=[['1324',2],['1432',4],['3214',4],['3412',4],['3421',4],['4312',4],['4321',2]],BL=[0,1,1,2],W0='3412';
const tab=x=>{const T=[[0,0,0],[0,0,0],[0,0,0]];[...x].forEach((v,i)=>T[BL[i]][BL[v-1]]++);return T},cor=x=>{const T=tab(x);return[[1,1],[1,2],[2,1],[2,2]].map(([a,b])=>{let s=0;for(let i=0;i<a;i++)for(let j=b;j<3;j++)s+=T[i][j];return s})};
widget('table','Families as small tables',t=>{
 const c=t.canvas(170);let k=0,out;const cw=cor(W0);const go=()=>{const g=c.clear(),x=MX[k][0],T=tab(x),cx=cor(x),u=30;
  for(let i=0;i<4;i++)for(let j=0;j<4;j++){g.rect(16+j*u,24+i*u,u,u,'none','line',1);if(+x[i]===j+1)g.circle(16+(j+.5)*u,24+(i+.5)*u,8,'purple')}
  [0,1,3,4].forEach(p=>{g.line(16+p*u,24,16+p*u,24+4*u,'ink',2.4);g.line(16,24+p*u,16+4*u,24+p*u,'ink',2.4)});g.text(76,12,x,'purple',15,'middle',700);
  T.forEach((r,i)=>r.forEach((v,j)=>g.cell(166+j*26,30+i*26,24,24,v,v?'teal':'mist',v?'white':'muted',14)));g.text(204,14,'table T','muted',12);
  g.text(284,14,'corner sums','muted',11);cx.forEach((v,i)=>g.cell(262+(i%2)*24,30+(i>>1)*26,22,24,v,v>cw[i]?'red':'mint',v>cw[i]?'white':'ink',14));g.text(204,130,'members: '+MX[k][1],'ink',14);
  const ok=cx.every((v,i)=>v<=cw[i]);g.text(204,152,ok?'below 3412':'not below 3412',ok?'teal':'red',14,'middle',700);out('The dot in row i is in the column of the i-th entry. The corner sums of w = 3412 are '+cw.join(', ')+'. Here they are '+cx.join(', ')+'.')};
 t.pick('Family of',MX.map(x=>x[0]),v=>{k=MX.findIndex(x=>x[0]===v);go()});out=t.say();go();
});
steps('size','Pairs to store',['Each bar will show a number of pairs. One step of the scale is a factor of 1000.','All pairs v ≤ w. For n = 9 there are 10,501,351,657, for n = 10 about a trillion.','Only one member of each family: 33,850,056 pairs for n = 9 and 1,252,173,030 for n = 10.','The numbers in gold say how much is saved. For n = 10 the saving is a factor of several hundred.'],(i,g)=>{
 const R=[[4,213,30],[5,3781,242],[6,98407,2940],[9,10501351657,33850056],[10,1e12,1252173030]];for(let k=0;k<=12;k+=3){const x=44+k*22;g.line(x,10,x,164,'line',1);g.text(x,174,k?'10'+(k===3?'³':k===6?'⁶':k===9?'⁹':'¹²'):'1','muted',11)}
 R.forEach(([n,a,b],r)=>{const y=14+r*31;g.text(20,y+11,'n='+n,'ink',13);if(i>0)g.rect(44,y,Math.log10(a)*22,10,'purple','none',2);if(i>1)g.rect(44,y+12,Math.log10(b)*22,10,'teal','none',2);if(i===3)g.text(48+Math.log10(b)*22,y+18,'÷ '+Math.round(a/b),'gold',11,'start',700)});
},184);
const parts=(n,m=n)=>n?Array.from({length:Math.min(n,m)},(_,i)=>Math.min(n,m)-i).flatMap(k=>parts(n-k,k).map(r=>[k,...r])):[[]],memo={};
const K=(l,m)=>{const key=l+'|'+m;if(key in memo)return memo[key];if(!m.length)return memo[key]=+!l.length;const k=m[m.length-1],L=[...l,0];let t=0;const rec=(i,r,o)=>{if(i===l.length){if(!r)t+=K(o.filter(x=>x),m.slice(0,-1));return}for(let d=0;d<=Math.min(r,L[i]-L[i+1]);d++)rec(i+1,r-d,[...o,L[i]-d])};rec(0,k,[]);return memo[key]=t};
widget('order','Who is larger?',t=>{
 const c=t.canvas(250);let n=4,out;const go=()=>{const g=c.clear(),P=parts(n),f=P.map(p=>K(p,Array(n).fill(1))),ge=P.map((a,i)=>P.map((b,j)=>P.every(m=>K(a,m)*f[j]>=K(b,m)*f[i]))),dm=P.map(a=>P.map(b=>K(a,b)>0)),cov=M=>{const o=[];P.forEach((_,i)=>P.forEach((_,j)=>{if(i!==j&&M[i][j]&&!P.some((_,k)=>k!==i&&k!==j&&M[i][k]&&M[k][j]))o.push([i,j])}));return o};
  const h=P.map(()=>0);for(let i=P.length-1;i>=0;i--)P.forEach((_,j)=>{if(i!==j&&ge[i][j])h[i]=Math.max(h[i],h[j]+1)});const H=Math.max(...h),row={};P.forEach((_,i)=>(row[h[i]]??=[]).push(i));const X=[],Y=[];for(const l in row)row[l].forEach((i,k)=>{X[i]=160+(k-(row[l].length-1)/2)*96;Y[i]=232-l*(214/H)});
  const cg=cov(ge),cd=cov(dm);cg.forEach(([i,j])=>g.line(X[i],Y[i],X[j],Y[j],'teal',2));let miss=[];P.forEach((a,i)=>P.forEach((b,j)=>{if(i!==j&&dm[i][j]&&!ge[i][j])miss.push([i,j])}));cd.filter(([i,j])=>!ge[i][j]).forEach(([i,j])=>{const f=Y[i]===Y[j]?16:0;for(let k=0;k<10;k+=2){const u=k/10,v=(k+1.2)/10;g.line(X[i]+(X[j]-X[i])*u,Y[i]+(Y[j]-Y[i])*u+f,X[i]+(X[j]-X[i])*v,Y[i]+(Y[j]-Y[i])*v+f,'gold',2)}});
  P.forEach((p,i)=>{const s=p.join(' ');g.cell(X[i]-Math.max(22,s.length*4.2),Y[i]-9,Math.max(44,s.length*8.4),18,s,'purple','white',12)});out('n = '+n+'. '+(miss.length?'Pairs that are comparable in the dominance order but not here: '+miss.map(([i,j])=>'('+P[i]+') and ('+P[j]+')').join('; ')+'.':'This is the dominance order.'))};
 t.slider('n',2,6,n,v=>{n=v;go()});out=t.say();go();
});
widget('newton','The farthest corner wins',t=>{
 const c=t.canvas(180);let a=40,out;const P=[[0,0,'A'],[3,0,'B'],[4,2,'A and B'],[2,4,'C'],[0,3,'B and C'],[2,2,'C'],[1,1,'A']],H=[0,1,2,3,4],col={A:'teal',B:'purple',C:'gold'};const X=p=>90+p[0]*36,Y=p=>158-p[1]*35;
 const go=()=>{const g=c.clear(),r=a*Math.PI/180,d=[Math.cos(r),Math.sin(r)],v=P.map(p=>p[0]*d[0]+p[1]*d[1]),m=Math.max(...v),w=P[v.indexOf(m)];g.poly(H.map(i=>[X(P[i]),Y(P[i])]),'sky','line',1.5);const q=[X(w),Y(w)];g.line(q[0]-d[1]*60,q[1]-d[0]*60,q[0]+d[1]*60,q[1]+d[0]*60,'red',1.6);g.arrow(160,90,160+d[0]*44,90-d[1]*44,'red',2.4);P.forEach(p=>g.circle(X(p),Y(p),p===w?9:6,col[p[2]]||'ink'));
  out('An invented example with three elements A, B, C. The farthest corner in this direction belongs to '+w[2]+'. '+(w[2].length===1?'So '+w[2]+' is isolated.':'It is shared, so it isolates nobody.'))};
 t.slider('Direction in degrees',0,355,a,v=>{a=v;go()},5);out=t.say();go();
});
// ---- second pass ----
const perms=n=>{const o=[],go=(a,l)=>{if(!l.length)o.push(a);l.forEach((v,i)=>go([...a,v],l.filter((_,j)=>j!==i)))};go([],Array.from({length:n},(_,i)=>i+1));return o};
const cyc=p=>{const s={},o=[];p.forEach((_,i)=>{if(s[i])return;const c=[];for(let j=i;!s[j];j=p[j]-1){s[j]=1;c.push(j+1)}o.push(c)});return o},typ=p=>cyc(p).map(c=>c.length).sort((a,b)=>b-a).join(',');
const blocksOf=mu=>mu.flatMap((k,i)=>Array(k).fill(i)),inside=(p,mu)=>{const b=blocksOf(mu);return p.every((v,i)=>b[v-1]===b[i])};
const charMemo={};
const chars=n=>charMemo[n]??=(()=>{const P=parts(n),S=perms(n),T=P.map(p=>p.join(',')),M=P.map(mu=>{const r=Array(P.length).fill(0);let c=0;S.forEach(p=>{if(inside(p,mu)){c++;r[T.indexOf(typ(p))]++}});return r.map(x=>x/c)}),o={};
 P.forEach((l,li)=>{const A=M.map((r,i)=>[...r,i===li?1:0]),k=P.length;for(let c=0;c<k;c++){let p=c;for(let i=c;i<k;i++)if(Math.abs(A[i][c])>Math.abs(A[p][c]))p=i;[A[c],A[p]]=[A[p],A[c]];for(let i=0;i<k;i++)if(i!==c){const f=A[i][c]/A[c][c];for(let j=c;j<=k;j++)A[i][j]-=f*A[c][j]}}o[l.join(',')]=Object.fromEntries(T.map((t,i)=>[t,Math.round(A[i][k]/A[i][i])]))});return o})();
steps('rooks','Six choices, one from each row',['Row 1 takes column 1, row 2 column 2, row 3 column 3. The product is 2·3·2 = 12. Nothing is exchanged.','Rows 1 and 2 have exchanged their columns: 1·1·2 = 2.','Rows 2 and 3 have exchanged: 2·1·1 = 2.','Rows 1 and 3 have exchanged: 1·3·1 = 3.','Everything moves in a circle: 1·1·1 = 1.','The other circle: 1·1·1 = 1.','All six added: 12 + 2 + 2 + 3 + 1 + 1 = 21, the permanent. With signs: 12 − 2 − 2 − 3 + 1 + 1 = 7, the determinant.'],(i,g)=>{
 const A=[[2,1,1],[1,3,1],[1,1,2]],P=[[1,2,3],[2,1,3],[1,3,2],[3,2,1],[2,3,1],[3,1,2]],V=[12,2,2,3,1,1],s=[1,-1,-1,-1,1,1],p=P[Math.min(i,5)];A.forEach((r,a)=>r.forEach((v,b)=>{const on=i<6&&p[a]===b+1;g.cell(16+b*46,16+a*46,43,43,v,on?'purple':'mist',on?'white':'ink',20)}));V.forEach((v,k)=>{if(k<=i){g.text(196,22+k*21,P[k].join(''),'muted',14);g.text(236,22+k*21,v,k===i?'purple':'ink',15,'middle',700);if(i===6)g.text(284,22+k*21,(s[k]<0?'−':'+')+v,s[k]<0?'red':'teal',15,'middle',700)}});if(i===6){g.line(214,146,306,146,'ink',1.5);g.text(236,160,'21','ink',17,'middle',700);g.text(284,160,'7','teal',17,'middle',700)}
},176);
widget('cycles','Follow the arrows round',t=>{
 const c=t.canvas(176);let p=(t.arg||'21354').split('').map(Number),out;const go=()=>{const g=c.clear(),n=p.length,C=cyc(p),col=['teal','purple','gold','blue','red'],Z=i=>[160+66*Math.cos((i/n-.25)*2*Math.PI),88+66*Math.sin((i/n-.25)*2*Math.PI)];C.forEach((q,k)=>q.forEach((v,i)=>{if(q.length>1){const [x,y]=Z(v-1),[u,w]=Z(q[(i+1)%q.length]-1),d=q.length===2?(i?5:-5):0,L=Math.hypot(u-x,w-y),a=-(w-y)/L*d*(i?-1:1),b=(u-x)/L*d*(i?-1:1);g.arrow(x+a,y+b,u+a,w+b,col[k],2.5,17)}}));C.forEach((q,k)=>q.forEach(v=>g.node(...Z(v-1),v,q.length>1?col[k]:'muted',14)));
  out('w = '+p.join('')+': place i sends an arrow to the value that stands there. The cycles have the lengths '+C.map(q=>q.length).sort((a,b)=>b-a).join(', ')+'.')};
 const O=['21354','23145','21435','23451','21453','13254','12345'];const s=t.pick('Rearrangement',O.includes(p.join(''))?O:[p.join(''),...O],v=>{p=v.split('').map(Number);go()});s.value=p.join('');t.button('Exchange two at random',()=>{const n=p.length,a=Math.floor(Math.random()*n),b=(a+1+Math.floor(Math.random()*(n-1)))%n;[p[a],p[b]]=[p[b],p[a]];go()});out=t.say();go();
});
widget('avg','Averages over blocks',t=>{
 const c=t.canvas(190);let n=t.arg==='4'?4:3,l,m,out,sl,sm2;const go=()=>{const g=c.clear(),mu=m.split(',').map(Number),F=chars(n)[l],S=perms(n).filter(p=>inside(p,mu)),by={};S.forEach(p=>{const k=typ(p);by[k]=(by[k]||0)+1});const K=Object.keys(by),tot=K.reduce((a,k)=>a+by[k]*F[k],0);
  g.text(66,14,'cycle lengths','muted',12);g.text(150,14,'how many','muted',12);g.text(210,14,'weight','muted',12);g.text(280,14,'together','muted',12);K.forEach((k,i)=>{const y=40+i*24;g.text(66,y,k.replace(/,/g,' + '),'ink',14);g.text(150,y,by[k],'ink',15);g.text(210,y,(''+F[k]).replace('-','−'),F[k]<0?'red':'teal',16,'middle',700);g.text(280,y,(''+by[k]*F[k]).replace('-','−'),'purple',15,'middle',700)});
  const y=46+K.length*24;g.line(246,y-8,310,y-8,'ink',1.5);g.text(150,y+6,S.length,'ink',15,'middle',700);g.text(280,y+6,(''+tot).replace('-','−'),'purple',16,'middle',700);out('Average: '+(''+tot).replace('-','−')+' ÷ '+S.length+' = '+tot/S.length+'. '+(l===m?'λ and μ are equal, so the average is 1.':'λ and μ are different, so the average is 0.'))};
 const fill=()=>{const P=parts(n).map(p=>p.join(','));[sl,sm2].forEach(s=>{s.replaceChildren(...P.map(p=>new Option('('+p+')',p)))});l=sl.value=n===3?'2,1':'2,2';m=sm2.value=n===3?'3':'2,2';go()};
 const sn=t.pick('Size n',['3','4'],v=>{n=+v;fill()});sn.value=''+n;sl=t.pick('Character λ',[],v=>{l=v;go()});sm2=t.pick('Blocks μ',[],v=>{m=v;go()});out=t.say();fill();
});
widget('minors','Every small square must be good',t=>{
 const c=t.canvas(170),T={'good: 2 1 0 / 1 2 1 / 0 1 2':[[2,1,0],[1,2,1],[0,1,2]],'bad: 1 2 1 / 2 1 1 / 1 1 1':[[1,2,1],[2,1,1],[1,1,1]],'good: 1 1 1 / 1 2 4 / 1 3 9':[[1,1,1],[1,2,4],[1,3,9]]};let k=Object.keys(T)[0],i=0,out;
 const sub=a=>a.length===1?a[0][0]:a[0].reduce((s,v,j)=>s+(j%2?-1:1)*v*sub(a.slice(1).map(r=>r.filter((_,q)=>q!==j))),0),I=[[0],[1],[2],[0,1],[0,2],[1,2],[0,1,2]],M=I.flatMap(r=>I.filter(q=>q.length===r.length).map(q=>[r,q]));
 const go=()=>{const g=c.clear(),A=T[k],[r,q]=M[i],v=sub(r.map(a=>q.map(b=>A[a][b])));A.forEach((R,a)=>R.forEach((x,b)=>{const on=r.includes(a)&&q.includes(b);g.cell(16+b*46,16+a*46,43,43,x,on?(v<0?'red':'teal'):'mist',on?'white':'muted',19)}));M.forEach(([r2,q2],j)=>{const w=sub(r2.map(a=>q2.map(b=>A[a][b])));if(j<=i)g.cell(180+(j%5)*27,22+Math.floor(j/5)*27,25,25,(''+w).replace('-','−'),w<0?'rose':'mint',w<0?'red':'ink',13,j===i?'ink':'none')});
  g.text(244,150,(i+1)+' of '+M.length,'muted',13);const neg=M.some(([a,b])=>sub(a.map(x=>b.map(y=>A[x][y])))<0);out('Rows '+r.map(x=>x+1).join(', ')+' and columns '+q.map(x=>x+1).join(', ')+': determinant '+(''+v).replace('-','−')+'. '+(v<0?'Negative: this table is not totally non-negative.':i===M.length-1?(neg?'One of them was negative.':'None is negative. The table is totally non-negative.'):''))};
 t.pick('Table',Object.keys(T),v=>{k=v;i=0;go()});const r=t.row();t.button('Next square',()=>{i=(i+1)%M.length;go()},r);t.button('All squares',()=>{i=M.length-1;go()},r);out=t.say();go();
});
widget('blocks','A table of ones as a detector',t=>{
 const c=t.canvas(176);let mu=[2,2],p=[2,1,3,4],out;const go=()=>{const g=c.clear(),b=blocksOf(mu),ok=inside(p,mu),n=4,F=chars(4);for(let i=0;i<n;i++)for(let j=0;j<n;j++){const on=b[i]===b[j],ch=p[i]===j+1;g.cell(14+j*36,14+i*36,34,34,on?1:0,ch?(on?'purple':'red'):on?'mint':'mist',ch?'white':on?'ink':'muted',16)}
  g.text(238,24,'product','muted',12);g.text(238,46,ok?1:0,ok?'purple':'red',22,'middle',700);g.text(238,82,'immanants of J','muted',12);parts(4).forEach((l,i)=>{const v=l.join()===mu.join()?mu.reduce((a,k)=>a*[1,1,2,6,24][k],1):0;g.text(210,100+i*15,l.join(' '),'ink',12);g.text(280,100+i*15,v,v?'teal':'muted',13,'middle',700)});
  out('σ = '+p.join('')+(ok?' stays inside the blocks: all chosen entries are 1.':' leaves a block, so it meets a 0 and its product is 0.')+' Only the immanant with the same λ as the blocks is not 0.')};
 const s=t.pick('Blocks μ',parts(4).map(x=>x.join(',')),v=>{mu=v.split(',').map(Number);go()});s.value='2,2';t.button('Another σ',()=>{const S=perms(4);p=S[Math.floor(Math.random()*24)];go()});out=t.say();go();
});
steps('recur','One step back: from 3412 to 2413',['We want the polynomials of w = 3412. Exchanging the values 2 and 3 gives the simpler element u = 2413, for which every polynomial is 1.','Take x = 1324. The first term asks about sx = 1234. It lies below u: the answer is 1.','The second term asks about x = 1324 itself. It also lies below u: the answer is 1, multiplied by q.','No correction is needed. So the polynomial is 1 + q, the first one in the whole theory that is not 1.','Now x = 1432. Here sx = 1423 lies below u, but x itself does not. Only the first term is left: 1.'],(i,g)=>{
 const four=i===4,x=four?'1432':'1324',sx=four?'1423':'1234';g.cell(24,16,84,32,'w = 3412','purple','white',15);g.arrow(112,32,196,32,'gold',2.5);g.text(154,20,'swap 2, 3','gold',12);g.cell(200,16,84,32,'u = 2413','teal','white',15);if(i>0){g.cell(24,70,100,30,'sx = '+sx,'mint','ink',14);g.text(140,85,'below u:','muted',13,'start');g.text(210,85,'1','teal',20,'middle',700)}if(i>1){g.cell(24,108,100,30,'x = '+x,four?'rose':'mint','ink',14);g.text(140,123,four?'not below:':'below u:','muted',13,'start');g.text(four?218:214,123,four?'0':'q · 1',four?'red':'teal',20,'middle',700)}if(i>2)g.text(276,104,four?'= 1':'= 1 + q','purple',20,'middle',700)
},150);
widget('sumup','From families to one number',t=>{
 const c=t.canvas(186),L=['4','3,1','2,2','2,1,1','1,1,1,1'];let l=t.arg||'2,1,1',out;const S=perms(4);
 const go=()=>{const g=c.clear(),F=chars(4)[l];let T=0;g.text(40,12,'family of','muted',12);g.text(120,12,'sum of φ','muted',12);g.text(190,12,'× P(1)','muted',12);g.text(270,12,'gives','muted',12);MX.slice(0,4).forEach(([x],i)=>{const k=tab(x).join('|'),fam=S.filter(p=>tab(p.join('')).join('|')===k),s=fam.reduce((a,p)=>a+F[typ(p)],0),m=i?1:2,y=42+i*28;T+=s*m;g.text(40,y,x,'ink',14);g.text(120,y,(''+s).replace('-','−'),s<0?'red':'ink',15);g.text(190,y,m,m>1?'purple':'muted',15,'middle',m>1?700:400);g.text(270,y,(''+s*m).replace('-','−'),s<0?'red':'teal',15,'middle',700)});g.line(240,148,300,148,'ink',1.5);g.text(270,168,T,'teal',19,'middle',700);
  out('λ = ('+l+'), w = 3412. The families add up to '+T+'. Without the factor 2 in the first row it would be '+(''+(T-S.filter(p=>tab(p.join('')).join('|')===tab('1324').join('|')).reduce((a,p)=>a+F[typ(p)],0))).replace('-','−')+'.')};
 const s=t.pick('λ',L.map(x=>[x,'('+x+')']),v=>{l=v;go()});s.value=l;out=t.say();go();
});
widget('family','All members of one family',t=>{
 const c=t.canvas(166),S=perms(4);let k=2,i=0,out;const go=()=>{const g=c.clear(),x=MX[k][0],key=tab(x).join('|'),fam=S.filter(p=>tab(p.join('')).join('|')===key),p=fam[i%fam.length],u=30;for(let a=0;a<4;a++)for(let b=0;b<4;b++)g.rect(16+b*u,18+a*u,u,u,'none','line',1);[0,1,3,4].forEach(q=>{g.line(16+q*u,18,16+q*u,138,'ink',2.4);g.line(16,18+q*u,136,18+q*u,'ink',2.4)});p.forEach((v,a)=>g.circle(16+(v-.5)*u,18+(a+.5)*u,9,'purple'));tab(x).forEach((r,a)=>r.forEach((v,b)=>g.cell(180+b*34,30+a*34,31,31,v,v?'teal':'mist',v?'white':'muted',17)));g.text(76,152,p.join(''),'purple',16,'middle',700);g.text(231,152,'the table stays','muted',12);
  out('Member '+(i%fam.length+1)+' of '+fam.length+'. The formula: '+'2!·2! ÷ '+(tab(x).flat().some(v=>v===2)?'2! = 2':'1 = 4')+'. The dots move inside the thick lines only, so the numbers in the small table do not change.')};
 const s=t.pick('Family of',MX.map((x,j)=>[j,x[0]]),v=>{k=+v;i=0;go()});s.value=k;t.button('Next member',()=>{i++;go()});out=t.say();go();
});
widget('slope','Counting inside a block',t=>{
 const c=t.canvas(190);let j=4,out;const w=[3,1,8,6,5,2,7,4],go=()=>{const g=c.clear(),X=i=>30+i*34,Y=v=>140-v*18;const R=[0];w.forEach(v=>R.push(R[R.length-1]+(v>=j?1:0)));g.rect(X(2),12,X(6)-X(2),132,'sand','none',0);for(let v=0;v<=6;v++)g.line(X(0),Y(v),X(8),Y(v),'line',.7);R.forEach((v,i)=>{if(i){g.line(X(i-1),Y(R[i-1]),X(i),Y(v),i>2&&i<7?'purple':'line',3);g.cell(X(i-1)+4,152,26,24,w[i-1],w[i-1]>=j?'teal':'mist',w[i-1]>=j?'white':'muted',14)}});R.forEach((v,i)=>g.circle(X(i),Y(v),i===2||i===6?6:3.5,i===2||i===6?'red':'purple'));
  out('Entries at least '+j+' are green. In the shaded block the entries go down: 8, 6, 5, 2. So the count first rises by 1 at each place and then stays level. The two red corners decide everything in between.')};
 t.slider('Count entries that are at least',2,8,j,v=>{j=v;go()});out=t.say();go();
});
widget('fractions','Two shapes, fraction by fraction',t=>{
 const c=t.canvas(190);let n=4,A='3,1',B='2,2',out,sa,sb;const go=()=>{const g=c.clear(),P=parts(n),a=A.split(',').map(Number),b=B.split(',').map(Number),one=Array(n).fill(1),fa=K(a,one),fb=K(b,one),w=300/P.length;let x=0,y=0;g.line(8,140,312,140,'line',1.5);P.forEach((m,i)=>{const u=K(a,m)/fa,v=K(b,m)/fb,X=10+i*w,bw=Math.min(18,w/2-3);if(u>v+1e-9)x++;if(v>u+1e-9)y++;g.rect(X+w/2-bw-1,140-u*116,bw,Math.max(1,u*116),'teal','none',2);g.rect(X+w/2+1,140-v*116,bw,Math.max(1,v*116),'gold','none',2);g.text(X+w/2,156+(P.length>7&&i%2?14:0),m.join(''),'ink',11)});
  out('Green: ('+A+'), f = '+fa+'. Gold: ('+B+'), f = '+fb+'. '+(x&&y?'Each is larger somewhere, so the two shapes cannot be compared.':x?'Green is never smaller: N of ('+A+') is the larger one on all totally non-negative tables.':y?'Gold is never smaller: N of ('+B+') is the larger one.':'The same shape.'))};
 const fill=()=>{const P=parts(n).map(p=>p.join(','));sa.replaceChildren(...P.map(p=>new Option('('+p+')',p)));sb.replaceChildren(...P.map(p=>new Option('('+p+')',p)));A=sa.value=P[1];B=sb.value=P[2]||P[0];go()};
 const sn=t.pick('Size n',['3','4','5','6'],v=>{n=+v;fill()});sn.value='4';sa=t.pick('Green',[],v=>{A=v;go()});sb=t.pick('Gold',[],v=>{B=v;go()});out=t.say();fill();
});
widget('grow','Only the corner survives',t=>{
 const c=t.canvas(176),M=[['t₁³',3,0,'purple','B'],['t₁⁴t₂²',4,2,'purple','A, B'],['t₁²t₂⁴',2,4,'gold','C'],['t₂³',0,3,'gold','B, C'],['t₁²t₂²',2,2,'gold','C'],['t₁t₂',1,1,'teal','A'],['1',0,0,'teal','A']];let s=1,out;const go=()=>{const g=c.clear(),v=M.map(([,a,b])=>s**(a+2*b)),m=Math.max(...v);v.forEach((x,i)=>{const h=x/m*110;g.rect(14+i*43,136-h,35,Math.max(h,.8),M[i][3],'none',2);g.text(31+i*43,152,M[i][0],'ink',13);g.text(31+i*43,168,M[i][4],'muted',11);if(h>1)g.text(31+i*43,126-h,x/m>.995?'1':(x/m).toFixed(2),'ink',11)});g.line(10,136,314,136,'line',1.5);
  out('t₁ = s and t₂ = s² with s = '+s+'. Every bar is divided by the largest. '+(s>=4?'Only the corner t₁²t₂⁴ is left. It belongs to C alone.':'Let s grow and watch the others shrink.'))};
 t.slider('s',1,8,s,v=>{s=v;go()},.5);out=t.say();go();
});
widget('three','Three inequalities for size 3',t=>{
 const c=t.canvas(206);let a=1,b=1,d=1,out;const go=()=>{const g=c.clear(),mul=(X,Y)=>X.map(r=>Y[0].map((_,j)=>r.reduce((s,v,k)=>s+v*Y[k][j],0))),E=(i,j,v)=>[0,1,2].map(r=>[0,1,2].map(q=>r===q?1:r===i&&q===j?v:0)),M=[E(2,1,a),E(1,0,b),E(2,1,d),E(1,2,a),E(0,1,b),E(1,2,d)].reduce(mul),x=(i,j)=>M[i-1][j-1],V={A:x(1,2)*x(2,1)*x(3,3),B:x(1,1)*x(2,3)*x(3,2),C:x(1,3)*x(2,2)*x(3,1),D:x(1,2)*x(2,3)*x(3,1),E:x(1,3)*x(2,1)*x(3,2)},de=V.D+V.E;const R=[['A + B',['A','B']],['A + C',['A','C']],['B + C',['B','C']]],mx=Math.max(...R.map(r=>V[r[1][0]]+V[r[1][1]]),1e-9),u=200/mx,col={A:'teal',B:'purple',C:'gold',D:'red',E:'blue'};
  R.forEach(([s,k],i)=>{const y=12+i*62;g.text(30,y+11,s,'ink',14,'middle',700);let X=64;k.forEach(q=>{g.rect(X,y,Math.max(0,V[q]*u-1),22,col[q],'none',2);X+=V[q]*u});g.text(30,y+36,'D + E','ink',14);X=64;['D','E'].forEach(q=>{g.rect(X,y+26,Math.max(0,V[q]*u-1),18,col[q],'none',2);X+=V[q]*u});g.text(296,y+22,'≥','teal',20,'middle',700)});
  out('A = '+sm(V.A)+', B = '+sm(V.B)+', C = '+sm(V.C)+', D = '+sm(V.D)+', E = '+sm(V.E)+'. Every upper bar is at least as long as the lower one. Added: 2(A + B + C) = '+sm(2*(V.A+V.B+V.C))+' ≥ 3(D + E) = '+sm(3*de)+'.')};
 t.slider('t₁ = u₁',0,3,a,v=>{a=v;go()},.25);t.slider('t₂ = u₂',0,3,b,v=>{b=v;go()},.25);t.slider('t₃ = u₃',0,3,d,v=>{d=v;go()},.25);out=t.say();go();
});
lesson({scene:'size',frames:[0,1,2,3],title:'Compress first',question:'Why is it enough to store one member of each family?',options:['All members have the same polynomial','All members have the same length','The other members are not below w'],correct:0,link:'Moves inside the blocks of w do not change the polynomial. This turns a trillion pairs into 1.25 billion.',next:['table','coef','order']});
})();
