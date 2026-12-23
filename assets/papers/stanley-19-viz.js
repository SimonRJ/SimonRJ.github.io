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
lesson({scene:'size',frames:[0,1,2,3],title:'Compress first',question:'Why is it enough to store one member of each family?',options:['All members have the same polynomial','All members have the same length','The other members are not below w'],correct:0,link:'Moves inside the blocks of w do not change the polynomial. This turns a trillion pairs into 1.25 billion.',next:['table','coef','order']});
})();
