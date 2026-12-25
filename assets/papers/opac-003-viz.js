// Pictures for the OPAC-003 explanation. Crank counts are worked out here from the definition.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const parts=(n,m=n)=>n?Array.from({length:Math.min(n,m)},(_,i)=>Math.min(n,m)-i).flatMap(k=>parts(n-k,k).map(r=>[k,...r])):[[]];
const crank=l=>{const w=l.filter(x=>x===1).length;return w?l.filter(x=>x>w).length-w:l[0]};
const mod=(a,b)=>((a%b)+b)%b,neg=v=>String(v).replace('-','−');
const N=64,off=N;
// Rows of M(m,n) from the product formula.
const M=Array.from({length:N+1},()=>new Array(2*N+1).fill(0));M[0][off]=1;
for(let k=1;k<=N;k++){for(let n=N;n>=k;n--)for(let m=0;m<=2*N;m++)M[n][m]-=M[n-k][m];
 for(const s of [1,-1])for(let n=k;n<=N;n++)for(let m=1;m<2*N;m++)M[n][m+s]+=M[n-k][m]}
const row=n=>Array.from({length:2*n+1},(_,i)=>M[n][off+i-n]);
function divide(c,step,l){c=c.slice();const q=[];for(let i=0;i+step*(l-1)<c.length;i++){const a=q[i]=c[i];if(a)for(let j=0;j<l;j++)c[i+step*j]-=a}return q}
const col=['teal','purple','gold','blue','red'],pale=['mint','lilac','sand','sky','rose'];
widget('score','Work out a crank',t=>{
 const c=t.canvas(178);let list=[],at=0,out;
 const go=()=>{const g=c.clear(),l=list[at],w=l.filter(x=>x===1).length,s=Math.min(17,150/l.length);
  l.forEach((p,r)=>{for(let j=0;j<p;j++)g.cell(14+j*s,14+r*s,s-1.5,s-1.5,'',p===1?'red':w?(p>w?'teal':'line'):r?'line':'teal')});
  const X=236;g.text(X,34,'ones: '+w,'red',14);g.text(X,60,w?'parts over '+w+': '+l.filter(x=>x>w).length:'largest part: '+l[0],'teal',14);
  g.rect(X-48,84,96,44,'sand','gold',10);g.text(X,106,'crank '+neg(crank(l)),'ink',16,'middle',700);
  g.text(X,150,'remainder mod 5: '+mod(crank(l),5),'muted',12.5);
  out('Partition '+(at+1)+' of '+list.length+': '+l.join(' + ')+'. '+(w?'Parts bigger than '+w+', minus '+w+' '+(w===1?'one':'ones')+', gives '+neg(crank(l))+'.':'It has no ones, so the crank is the largest part, '+l[0]+'.'))};
 const load=n=>{list=parts(+n);at=0;out&&go()};
 t.pick('Size',[4,9],load);const r=t.row();
 t.button('Previous',()=>{at=(at+list.length-1)%list.length;go()},r);t.button('Next partition',()=>{at=(at+1)%list.length;go()},r);
 load(4);out=t.say();go();
});
const nine=parts(9);
scene('piles','Thirty partitions, five bins',5,(i,g)=>{
 const upto=i*6,bin=[0,0,0,0,0];
 for(let b=0;b<5;b++){g.rect(10+b*61,20,56,140,pale[b],'none',8);g.text(38+b*61,174,'remainder '+b,'muted',9.5)}
 nine.slice(0,upto).forEach(l=>{const b=mod(crank(l),5);g.cell(12+b*61,138-bin[b]*22,52,20,l.length>5?l[0]+'…'+l.length+' parts':l.join('+'),'white','ink',l.length>4?8.5:10.5,col[b]);bin[b]++});
 return i===0?'Each partition of 9 goes in the bin named by its crank mod 5.':i<5?upto+' partitions placed. The bins hold '+bin.join(', ')+'.':'All 30 are placed, and every bin holds 6. That is why p(9) divides by 5.';
},186);
function chart(g,c,q,n){
 const w=300/(2*n+1),x0=10,m=Math.max(...c),k=Math.max(1,...q.map(Math.abs));
 c.forEach((v,i)=>v&&g.rect(x0+i*w,82-60*v/m,Math.max(w-.8,.7),60*v/m,(i-n)%2?'purple':'teal','none',1));
 g.line(x0,83,x0+300,83,'line',1);
 q.forEach((v,i)=>v&&g.rect(x0+i*w,v>0?168-54*v/k:168,Math.max(w-.8,.7),54*Math.abs(v)/k,v>0?'gold':'red','none',1));
 g.line(x0,169,x0+300,169,'line',1);
 g.text(12,12,'crank counts (even teal, odd purple)','muted',10.5,'start');g.text(12,102,'after dividing','muted',10.5,'start');
}
widget('quot','Divide the crank polynomial',t=>{
 const c=t.canvas(182);let out;
 const go=v=>{const n=5*v+4,a=row(n),q=divide(a,2,5);chart(c.clear(),a,q,n);const sum=a.reduce((x,y)=>x+y,0);
  out('Size '+n+' has '+sum.toLocaleString('en-AU')+' partitions. The quotient has '+q.filter(Boolean).length+' terms adding to '+(sum/5).toLocaleString('en-AU')+'. Its smallest term is '+Math.min(...q.filter(Boolean))+', and no bar is negative.')};
 t.slider('n in 5n + 4',0,12,1,go);out=t.say();go(1);
});
const pt=(k,r=66)=>[160+r*Math.cos(k*Math.PI/5),92-r*Math.sin(k*Math.PI/5)];
steps('circle','Eight places where the polynomial is zero',[
 'Turning by one fifth of a circle takes each green point to the next. These are the fifth roots of 1.',
 'The arrows to all five green points add up to nothing. A balanced wheel does not pull in any direction.',
 'Take away the point 1. The other four are zeros of the factor.',
 'Their negatives, in purple, are zeros too. The factor is zero at these eight points and nowhere else.'],(i,g)=>{
 g.circle(160,92,66,'none','line',1.5);
 for(let k=0;k<10;k++){const e=k%2===0,p=pt(k);
  if(e){if(i===1)g.arrow(160,92,...p,'teal',2);g.circle(...p,8,i>=2&&k===0?'white':'teal','teal',2)}else if(i===3)g.circle(...p,8,k===5?'white':'purple','purple',2)}
 g.text(246,92,'1','ink',14);if(i===3)g.text(72,92,'−1','ink',14);g.circle(160,92,2.5,'ink');
});
const c14=row(14),a14=Array.from({length:39},(_,i)=>(c14[i]||0)-(c14[i-2]||0)),q14=divide(c14,2,5);
scene('stairs','From steps to a quotient',5,(i,g)=>{
 const w=300/29,x=m=>10+(m+14)*w,base=150;
 g.line(10,base,310,base,'line',1.5);
 if(i<2){c14.forEach((v,k)=>g.rect(x(k-14),base-v*9,w-1.2,v*9,Math.abs(k)%2?'lilac':'mint','none',1));if(i===1)c14.forEach((v,k)=>{const d=a14[k];if(k<=14&&d)g.rect(x(k-14),base-v*9,w-1.2,d*9,'teal','none',1)})}
 else if(i===2)a14.slice(0,29).forEach((d,k)=>d&&g.rect(x(k-14),d>0?base-d*16:base,w-1.2,Math.abs(d)*16,d>0?'teal':'red','none',1));
 else{const lim=i===3?14:28;for(let k=0;k<=lim&&k<21;k++){let h=0;for(let j=0;k-10*j>=0;j++){const d=a14[k-10*j];if(d){g.rect(x(k-14),d>0?base-(h+d)*22:base-h*22,w-1.2,Math.abs(d)*22,d>0?(j?'gold':'teal'):'rose','none',1);h+=d}}}
  if(i===5)q14.forEach((v,k)=>v&&(g.rect(x(k-14),base-v*22,w-1.2,v*22,'gold','none',1),g.text(x(k-14)+w/2,base-v*22-8,v,'ink',9)))}
 for(const m of [-14,-7,-4,0,7,14])g.text(x(m)+w/2,base+12,neg(m),m===-4&&i>3?'gold':'muted',10);
 return ['The crank counts for size 14. Even and odd cranks have their own shade.','On the left side every bar is at least as tall as the one two places before. The green tops are those steps.',
  'Here are all the steps by themselves. They are green on the left of the middle and mostly red on the right.','Now add every tenth step. Up to the middle only green steps are used, so nothing can go below zero.',
  'Past the middle, red steps cancel some of the height. The mirror around −4 tells us what must be left.','The quotient has 17 terms that add up to 27, and 27 × 5 = 135, the number of partitions of 14.'][i];
},172);
widget('remain','Can you reach remainder 4?',t=>{
 const c=t.canvas(150);let a=0,b=0,out;const first=[0,1,2],second=[0,1,3];
 const go=()=>{const g=c.clear();
  first.forEach((r,i)=>second.forEach((s,j)=>{const on=r===a&&s===b,hit=(r+s)%5===4;g.cell(96+j*72,34+i*38,66,33,r+' + '+s+' = '+(r+s)%5,on?(hit?'gold':'teal'):'mist',on?'white':'ink',12.5)}));
  first.forEach((r,i)=>g.text(66,50+i*38,r,'teal',15));second.forEach((s,j)=>g.text(129+j*72,20,s,'purple',15));
  out((a+b)%5===4?'1 + 3 = 4. This is the only way. But 3 forces 2j + 1 to be a multiple of 5, so its coefficient is zero.':a+' + '+b+' leaves remainder '+(a+b)%5+', so this pair does not affect sizes 4, 9, 14, ….')};
 t.pick('Pentagonal series',first,v=>{a=+v;go()});t.pick('Triangular series',second,v=>{b=+v;go()});out=t.say();go();
});
{ // ---- second pass ----
const conj=l=>l.length?Array.from({length:l[0]},(_,i)=>l.filter(x=>x>i).length):[],boxes=(g,l,x,y,s,f)=>l.forEach((p,r)=>{for(let j=0;j<p;j++)g.cell(x+j*s,y+r*s,s-1.5,s-1.5,'',f(r,j,p))}),sub=k=>[...''+k].map(d=>'₀₁₂₃₄₅₆₇₈₉'[d]).join(''),sup=k=>[...''+k].map(d=>d==='-'?'⁻':'⁰¹²³⁴⁵⁶⁷⁸⁹'[d]).join('');
widget('diagram','Partitions as rows of boxes',t=>{
 const c=t.canvas(170);let n=6,i=3,f=false,out;const go=()=>{const L=parts(n);i=(i+L.length)%L.length;const l=L[i],k=conj(l),g=c.clear(),s=Math.min(20,130/n);boxes(g,l,20,30,s,(r)=>r===0?'gold':'teal');g.text(20,16,l.join(' + '),'ink',14,'start');if(f){boxes(g,k,180,30,s,(r,j)=>j===0?'gold':'purple');g.text(180,16,k.join(' + '),'ink',14,'start');g.arrow(146,80,172,80,'ink',2.5)}out('Partition '+(i+1)+' of '+L.length+' for the number '+n+'. Largest part '+l[0]+', number of parts '+l.length+'.'+(f?' Rows and columns have changed places: now the number of parts is '+k.length+'. The gold boxes are the same ones.':''))};
 t.slider('Number n',1,9,n,v=>{n=v;i=0;go()});const r=t.row();t.button('Next partition',()=>{i++;go()},r);t.button('Flip it',()=>{f=!f;go()},r);out=t.say();go();
});
widget('versus','Rank against crank',t=>{
 const rank=l=>l[0]-l.length,Q={'size 4, five bins':[4,5],'size 9, five bins':[9,5],'size 5, seven bins':[5,7],'size 6, eleven bins':[6,11]};const c=t.canvas(176);let k='size 6, eleven bins',out;const go=()=>{const [n,p]=Q[k],L=parts(n),g=c.clear(),w=290/p;[[rank,'teal','rank',70],[crank,'purple','crank',156]].forEach(([f,co,s,y])=>{const b=Array(p).fill(0);L.forEach(l=>b[mod(f(l),p)]++);const u=50/Math.max(...b);g.text(8,y-56,s,co,13,'start',700);b.forEach((v,i)=>{g.rect(15+i*w+2,y-v*u,w-4,Math.max(1,v*u),v===L.length/p?co:'red','none',2);g.text(15+i*w+w/2,y+9,v,'ink',12)})});out(L.length+' partitions of '+n+' in '+p+' bins: '+L.length/p+' each would be fair. '+(p===11?'The rank fails here (red). The crank fills every bin equally.':'Both scores fill the bins equally.'))};
 t.pick('Case',Object.keys(Q),v=>{k=v;go()}).value=k;out=t.say();go();
});
widget('bins','Ten bins for the exponents',t=>{
 const c=t.canvas(160);let n=9,out;const go=()=>{const b=Array(10).fill(0);row(n).forEach((v,i)=>b[mod(i-n,10)]+=v);const g=c.clear(),mx=Math.max(...b);b.forEach((v,r)=>{const h=v/mx*104;g.rect(12+r*30,130-h,24,Math.max(1,h),r%2?'purple':'teal','none',2);g.text(24+r*30,122-h>8?124-h:8,v,'ink',11);g.text(24+r*30,144,r,'muted',12)});const e=[0,2,4,6,8].every(r=>b[r]===b[0]),o=[1,3,5,7,9].every(r=>b[r]===b[1]);out('Size '+n+'. Bin r holds all counts with crank ≡ r mod 10. '+(e&&o?'Even bins (green) are equal, and odd bins (purple) are equal. So the factor divides.':'The bins of one colour differ. So the factor does not divide.')+(n%5===4?' The size leaves remainder 4 on division by 5.':''))};
 t.slider('Size',4,40,n,v=>{n=v;go()});out=t.say();go();
});
steps('lower','Lower the exponents by five',['A polynomial as blocks: the number on a block says at which power of x it stands. Here 2x⁰ + x¹ + x³ + x⁴ + x⁶ + x⁷ + 2x⁸ + x⁹ + x¹².','x⁵ can be replaced by 1. So each block may move five places to the left.','The block at 12 has to move once more.','Five bins with the same amount, 2 each. So the factor divides the polynomial.'],(i,g)=>{
 const B=[0,0,1,3,4,6,7,8,8,9,12],P=B.map(b=>i===0?b:i===1&&b>4?b-5:b%5),H={};for(let k=0;k<=12;k++){g.line(12+k*23.5,142,32+k*23.5,142,k<5&&i>0?'gold':'ink',2);g.text(22+k*23.5,156,k,'muted',12)}P.forEach((p,j)=>{const h=H[p]=(H[p]||0)+1;g.cell(12+p*23.5,142-h*24,20,21,B[j],i>0&&B[j]>4?'purple':'teal','white',11.5)})
},168);
widget('arrows','Five neighbouring powers cancel',t=>{
 const c=t.canvas(178);let j=1,a=1,out;const go=()=>{const g=c.clear(),P=[[0,0]];for(let k=-j;k<=j;k++){const w=2*Math.PI*a*k/5,p=P[P.length-1];P.push([p[0]+Math.cos(w),p[1]-Math.sin(w)])}const xs=P.map(p=>p[0]),ys=P.map(p=>p[1]),x0=Math.min(...xs),x1=Math.max(...xs),y0=Math.min(...ys),y1=Math.max(...ys),s=Math.min(48,140/Math.max(x1-x0,y1-y0,.1)),X=p=>[160+(p[0]-(x0+x1)/2)*s,90+(p[1]-(y0+y1)/2)*s];const seen={};for(let k=0;k<2*j+1;k++){const u=X(P[k]),v=X(P[k+1]);g.arrow(...u,...v,LCOL[Math.floor(k/5)%4],2.6)}const S=1+2*[...Array(j)].reduce((s,_,k)=>s+Math.cos(2*Math.PI*a*(k+1)/5),0),z=Math.abs(S)<1e-9;g.circle(...X(P[0]),6,'ink');if(!z)g.line(...X(P[0]),...X(P[P.length-1]),'red',3,'5 4');out('j = '+j+': '+(2*j+1)+' arrows. '+(z?'The path returns to its start. S'+sub(j)+' = 0.':'The path ends somewhere else. S'+sub(j)+' = '+neg(S.toFixed(3))+'.')+' It closes exactly when 2j + 1 is a multiple of 5.')};const LCOL=['teal','purple','gold','blue'];
 t.slider('j',0,12,j,v=>{j=v;go()});t.pick('Turn for one step',[[1,'one fifth'],[2,'two fifths']],v=>{a=+v;go()});out=t.say();go();
});
widget('products','Multiply factor by factor',t=>{
 const Q={'(1−q)(1−q²)(1−q³)…':1,'the cube of it':3,'1 / that product':-1};const c=t.canvas(176);let k=Object.keys(Q)[0],m=3,out;const NN=22;const go=()=>{const e=Q[k];let a=Array(NN+1).fill(0);a[0]=1;for(let f=1;f<=m;f++)for(let r=0;r<Math.abs(e);r++){if(e>0)for(let n=NN;n>=f;n--)a[n]-=a[n-f];else for(let n=f;n<=NN;n++)a[n]+=a[n-f]}const g=c.clear(),up=Math.max(1,...a),dn=Math.min(0,...a),s=128/(up-dn),y0=14+up*s;a.forEach((v,n)=>{const x=12+n*13.3,done=n<=m;g.rect(x,v>=0?y0-v*s:y0,10.5,Math.max(v?2:0,Math.abs(v)*s),done?(v>=0?'teal':'red'):'mist','none',1);if(n%5===0)g.text(x+5,168,n,'muted',11)});g.line(10,y0,318,y0,'ink',1.2);out('After '+m+(m===1?' factor':' factors')+'. The coloured bars (powers up to '+m+') are final and will not change any more: '+a.slice(0,Math.min(m,12)+1).map(neg).join(', ')+'.')};
 t.pick('Product',Object.keys(Q),v=>{k=v;go()});t.slider('Factors used',1,22,m,v=>{m=v;go()});out=t.say();go();
});
widget('reverse','Which quotients are positive?',t=>{
 const c=t.canvas(182),b=[1,2,1];let out;const go=()=>{const q=[b[0],b[1],b[2],b[1],b[0]],f=Array(13).fill(0);q.forEach((v,i)=>{for(let j=0;j<5;j++)f[2*(i+j)>12?12:0]+=0});const F=Array(9).fill(0);q.forEach((v,i)=>{for(let j=0;j<5;j++)F[i+j]+=v});const g=c.clear(),mx=Math.max(1,...F.map(Math.abs)),s=54/mx,y=84;const stair=F.slice(0,5).every((v,i)=>i===0||v>=F[i-1])&&F[0]>=0;F.forEach((v,i)=>{g.rect(20+i*32,v>=0?y-v*s:y,24,Math.abs(v)*s,stair?'teal':i&&i<5&&F[i]<F[i-1]?'red':'mint','none',2);g.text(32+i*32,v>=0?y-v*s-8:y-8,neg(v),'ink',12)});g.line(14,y,306,y,'ink',1.2);g.text(8,12,'the list (every second power)','muted',11.5,'start');q.forEach((v,i)=>g.cell(84+i*32,134,26,26,neg(v),v<0?'red':v?'gold':'mist',v?'white':'muted',14));g.text(8,120,'after dividing by the five-term factor','muted',11.5,'start');out((stair?'The list climbs to the middle and falls again. ':'The list is not a staircase: at a red bar it goes down too early. ')+(q.some(v=>v<0)?'The quotient has a negative number.':'No number in the quotient is negative.')+(stair&&q.every(v=>v>=0)?' This is Lemma 7.':''))};
 ['Outer numbers','Next numbers','Middle number'].forEach((s,i)=>t.slider(s,-2,4,b[i],v=>{b[i]=+v;go()}));out=t.say();go();
});
widget('wobble','Small sizes wobble',t=>{
 const c=t.canvas(176);let n=9,st=1,out;const go=()=>{const r=row(n).slice(n),g=c.clear(),mx=Math.max(...r),show=Math.min(n,30),w=296/(show+1),bad=[];r.forEach((v,m)=>{if(m+st<=n&&r[m+st]>v&&!(st===1&&m+st===n))bad.push(m+st)});for(let m=0;m<=show;m++){const h=r[m]/mx*138;g.rect(12+m*w,152-h,w-1.5,Math.max(1,h),bad.includes(m)?'red':m%2?'purple':'teal','none',1);if(m%5===0||n<16)g.text(12+m*w+w/2,164,m,'muted',10.5)}out('Size '+n+', cranks from 0 upwards'+(n>30?' to 30':'')+'. Compared with the bar '+(st===1?'just before':'two places before')+', '+(bad.length?bad.length+(bad.length===1?' bar is':' bars are')+' taller (red).':'no bar is taller.')+(st===1&&n===43?' This is the last size with a red bar.':''))};
 t.slider('Size',4,60,n,v=>{n=v;go()});t.pick('Compare',[[1,'neighbours'],[2,'two places apart']],v=>{st=+v;go()});out=t.say();go();
});
widget('decode','Read one term of the formula',t=>{
 const c=t.canvas(176);let j=2,a=1,b=1,d=1,out;const go=()=>{const l=[...Array(d).fill(j+3),...Array(b).fill(j+1),...(j>1?Array(a).fill(j):[]),...Array(j).fill(1)],g=c.clear(),s=Math.min(18,160/l.length);boxes(g,l,16,8,s,(r,q,p)=>p===1?'red':p>j?'teal':'gold');const size=l.reduce((x,y)=>x+y,0),e=b+d-j,x=196;g.text(x,34,j+' ones: q'+sup(j)+' ζ'+sup(-j),'red',13,'start');g.text(x,60,'medium: no ζ','gold',13,'start');g.text(x,86,(b+d)+' large: ζ'+sup(b+d),'teal',13,'start');g.rect(x-4,104,120,34,'sand','gold',8);g.text(x+56,121,'ζ'+sup(e)+' q'+sup(size),'ink',18,'middle',700);out('The partition '+l.join(' + ')+' of '+size+'. It has '+(b+d)+' parts larger than '+j+' and '+j+(j===1?' one':' ones')+', so its crank is '+(b+d)+' − '+j+' = '+neg(e)+'.')};
 t.slider('Ones j',1,4,j,v=>{j=v;go()});t.slider('Parts equal to j (medium)',0,3,a,v=>{a=v;go()});t.slider('Parts j + 1 (large)',0,3,b,v=>{b=v;go()});t.slider('Parts j + 3 (large)',0,3,d,v=>{d=v;go()});out=t.say();go();
});
widget('addone','Take away those with a one',t=>{
 const c=t.canvas(186);let n=6,i=0,out;const go=()=>{const A=parts(n),B=parts(n-1);i=(i+B.length)%B.length;const T=[...B[i],1].join(),g=c.clear(),h=Math.min(15,166/A.length);g.text(8,8,'size '+(n-1),'muted',11.5,'start');g.text(150,8,'size '+n,'muted',11.5,'start');B.forEach((l,k)=>g.text(8,24+k*h,l.join('+'),k===i?'red':'ink',11.5,'start'));A.forEach((l,k)=>{const one=l.includes(1),hit=l.join()===T;g.text(150,24+k*h,l.join('+'),hit?'red':one?'line':'teal',11.5,'start',one?400:700);if(!one)g.text(256,24+k*h,'crank '+l[0],'teal',11.5,'start');if(hit)g.arrow(78,24+i*h,144,24+k*h,'red',2)});out('Adding a part 1 to '+B[i].join(' + ')+' gives '+T.split(',').join(' + ')+'. The largest part stays '+B[i][0]+'. The '+B.length+' partitions with a one are taken away, and '+(A.length-B.length)+' without ones remain (green).')};
 t.slider('Size n',3,7,n,v=>{n=v;i=0;go()});const r=t.row();t.button('Next partition',()=>{i++;go()},r);out=t.say();go();
});
widget('frob','Build a diagram around the diagonal',t=>{
 const c=t.canvas(184);let k1=5,k2=2,l1=3,l2=1,out;const go=()=>{if(k2>=k1)k2=k1-1;if(l2>=l1)l2=Math.max(0,l1-1);const two=k2>0&&l1>0,R=[k1,...(two?[k2+1]:[])],H=l1+1,rows=[];rows[0]=k1;for(let r=1;r<H;r++)rows[r]=1;if(two){rows[1]=1+k2;for(let r=2;r<=1+l2;r++)rows[r]=2}const g=c.clear(),s=22;rows.forEach((p,r)=>{for(let j=0;j<p;j++){const d=r===j,first=Math.min(r,j)===0;g.cell(20+j*s,10+r*s,s-2,s-2,'',d?'red':first?(r===0?'teal':'mint'):(j>r?'purple':'lilac'))}});const N1=k1+(two?k2:0)+l1+(two?l2:0);g.text(196,30,'k: '+k1+(two?', '+k2:''),'teal',14,'start');g.text(196,54,'l: '+l1+(two?', '+l2:''),'muted',14,'start');out('Row numbers k count from the red diagonal box to the right. Numbers l count the boxes below it. Together they give the partition '+rows.join(' + ')+' of '+N1+'. From the picture you can read the four numbers again.')};
 t.slider('k₁',2,7,k1,v=>{k1=v;go()});t.slider('k₂',1,6,k2,v=>{k2=v;go()});t.slider('l₁',1,6,l1,v=>{l1=v;go()});t.slider('l₂',0,5,l2,v=>{l2=v;go()});out=t.say();go();
});
widget('bell','The hill and its curve',t=>{
 const c=t.canvas(176);let n=40,out;const go=()=>{const r=row(n),P=r.reduce((a,b)=>a+b,0),be=Math.PI/Math.sqrt(6*n),f=m=>be/4/Math.cosh(be*m/2)**2*P,g=c.clear(),mx=Math.max(f(0),...r),R=Math.min(n,34),X=m=>160+m*146/R,Y=v=>152-v/mx*138;for(let m=-R;m<=R;m++){const v=r[m+n];g.rect(X(m)-1.7,Y(v),3.4,Math.max(.8,152-Y(v)),'teal','none',0)}let d='';for(let i=-100;i<=100;i++){const m=R*i/100;d+=(d?'L':'M')+X(m).toFixed(1)+' '+Y(f(m)).toFixed(1)}g.path(d,'gold',3,'none');[-R,0,R].forEach(m=>g.text(X(m),165,neg(m),'muted',11));out('Size '+n+' with '+P.toLocaleString('en')+' partitions. Bars: the crank counts. Gold: the formula with β = '+be.toFixed(3)+'. At the middle: '+r[n].toLocaleString('en')+' counted, '+Math.round(f(0)).toLocaleString('en')+' from the formula.')};
 t.slider('Size',8,64,n,v=>{n=v;go()});out=t.say();go();
});
}
lesson({scene:'stairs',frames:[0,1,3,5],question:'Why can the left half of the quotient never go negative?',options:['It adds up steps that all go up','The crank is never negative','Every partition has a crank'],correct:0,link:'A sum of upward steps cannot be below zero.',next:['score','quot','piles']});
})();
