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
lesson({scene:'stairs',frames:[0,1,3,5],question:'Why can the left half of the quotient never go negative?',options:['It adds up steps that all go up','The crank is never negative','Every partition has a crank'],correct:0,link:'A sum of upward steps cannot be below zero.',next:['score','quot','piles']});
})();
