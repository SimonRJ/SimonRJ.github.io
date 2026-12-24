// Pictures for the OPAC-004 explanation. Crank counts come from the product formula.
(()=>{
'use strict';
const {scene,widget,lesson}=W;
const mod=(a,b)=>((a%b)+b)%b,neg=v=>String(v).replace('-','−'),fmt=v=>v.toLocaleString('en-AU');
const N=61,off=N,M=Array.from({length:N+1},()=>new Array(2*N+1).fill(0));M[0][off]=1;
for(let k=1;k<=N;k++){for(let n=N;n>=k;n--)for(let m=0;m<=2*N;m++)M[n][m]-=M[n-k][m];
 for(const s of [1,-1])for(let n=k;n<=N;n++)for(let m=1;m<2*N;m++)M[n][m+s]+=M[n-k][m]}
const row=n=>Array.from({length:2*n+1},(_,i)=>M[n][off+i-n]),B={5:4,7:5,11:6};
const fix=(n,l)=>{const c=row(n);c[2*n]--;c[2*n-l]++;c[0]--;c[l]++;return c};
function divide(c,l){c=c.slice();const q=[];for(let i=0;i+l-1<c.length;i++){const a=q[i]=c[i];if(a)for(let j=0;j<l;j++)c[i+j]-=a}return q}
const hue=['teal','purple','gold','blue','red','teal','purple','gold','blue','red','teal'];
widget('buckets','Fill the buckets',t=>{
 const c=t.canvas(176);let l=5,n=1,extra=0,out;
 const go=()=>{const g=c.clear(),S=l*n+B[l]+extra,s=new Array(l).fill(0);row(S).forEach((v,i)=>s[mod(i-S,l)]+=v);
  const m=Math.max(...s),w=300/l,level=new Set(s).size===1;
  s.forEach((v,r)=>{g.rect(12+r*w,24,w-5,122,'mist','none',5);g.rect(12+r*w,146-112*v/m,w-5,112*v/m,level?hue[r]:'line','none',4);g.text(12+r*w+(w-5)/2,134,fmt(v),level?'white':'ink',l===11?9:12.5);g.text(12+r*w+(w-5)/2,158,r,'muted',11)});
  out('Size '+S+' with '+l+' buckets: '+(level?'every bucket holds '+fmt(s[0])+'. In total that is '+fmt(s[0]*l)+' partitions.':'not level. This size is outside Ramanujan’s pattern.'))};
 t.pick('Buckets',[5,7,11],v=>{l=+v;go()});const e=t.pick('Sizes',[[0,'in the pattern'],[1,'one more'],[2,'two more']],v=>{extra=+v;go()});e.value=0;
 t.slider('n',0,3,1,v=>{n=v;go()});out=t.say();go();
});
function chart(g,c,q,n,l,moved){
 const w=300/(2*n+1),m=Math.max(...c),k=Math.max(1,...q.map(Math.abs)),mid=q.some(v=>v<0)?140:164,h=q.some(v=>v<0)?34:52;
 c.forEach((v,i)=>v&&g.rect(10+i*w,84-62*v/m,Math.max(w-.8,.7),60*v/m,moved&&(i===l||i===2*n-l)?'purple':'teal','none',1));g.line(10,85,310,85,'line',1);
 q.forEach((v,i)=>v&&g.rect(10+i*w,v>0?mid-h*v/k:mid,Math.max(w-.8,.7),h*Math.abs(v)/k,v>0?'gold':'red','none',1));g.line(10,mid,310,mid,'line',1);
 g.text(12,10,moved?'modified crank counts':'crank counts','muted',10.5,'start');g.text(12,100,'after dividing','muted',10.5,'start');
}
widget('repair','Move two scores',t=>{
 const c=t.canvas(182);let n=9,on=false,out;
 const go=()=>{const l=n%5===4?5:n%7===5?7:11,a=on?fix(n,l):row(n),q=divide(a,l);chart(c.clear(),a,q,n,l,on);const low=Math.min(...q);
  b.textContent=on?'Undo the two moves':'Make the two moves';out('Size '+n+', '+l+' buckets. '+(on?'The purple bars gained one partition each. ':'The scores are untouched. ')+(low<0?'The quotient has '+q.filter(v=>v<0).length+' negative '+(q.filter(v=>v<0).length===1?'number':'numbers')+', in red.':'No number in the quotient is negative.'))};
 t.pick('Size',[4,9,14,5,12,6,17],v=>{n=+v;go()}).value=9;const b=t.button('Make the two moves',()=>{on=!on;go()});out=t.say();go();
});
widget('squares','Two squares that reach zero',t=>{
 const c=t.canvas(166);let l=7,out;
 const go=()=>{const g=c.clear(),A=l===7?[0,1,2,4]:[0,1,4],C=l===7?A:[0,3,2],w=l===7?58:76,h=l===7?28:36;
  A.forEach((a,i)=>g.text(50,48+i*(h+4),a,'teal',15));C.forEach((b,j)=>g.text(88+j*(w+4)+w/2-14,18,b,'purple',15));
  A.forEach((a,i)=>C.forEach((b,j)=>{const s=(a+b)%l;g.cell(74+j*(w+4),34+i*(h+4),w,h,s,s?'mist':'gold',s?'ink':'white',14)}));
  out(l===7?'Squares mod 7 are 0, 1, 2 and 4. Adding two of them gives 0 only for 0 + 0.':'Squares mod 5 are 0, 1 and 4. Tripled squares are 0, 3 and 2. Only 0 + 0 gives 0.')};
 t.pick('Work mod',[7,5],v=>{l=+v;go()});out=t.say();go();
});
const c12=fix(12,7),a12=Array.from({length:32},(_,i)=>(c12[i]||0)-(c12[i-1]||0)),q12=divide(c12,7);
scene('hill','Size 12, seven buckets',4,(i,g)=>{
 const w=300/25,x=m=>10+(m+12)*w,base=146,u=i<1?16:i===1?26:30;
 g.line(10,base,310,base,'line',1.5);
 if(i===0)c12.forEach((v,k)=>v&&g.rect(x(k-12),base-v*u,w-1.2,v*u,'mint','teal',1));
 else if(i===1)a12.slice(0,25).forEach((d,k)=>d&&g.rect(x(k-12),d>0?base-d*u:base,w-1.2,Math.abs(d)*u*(d>0?1:.7),d>0?'teal':'red','none',1));
 else if(i===2){a12.slice(0,25).forEach((d,k)=>{const pick=[9,2].includes(k);if(d)g.rect(x(k-12),d>0?base-d*u:base,w-1.2,Math.abs(d)*u*(d>0?1:.7),pick?'gold':d>0?'mint':'rose','none',1)});}
 else q12.forEach((v,k)=>{if(v&&(i===4||k<=9)){const right=k>9;g.rect(x(k-12),base-v*u,w-1.2,v*u,right?'sand':'gold','gold',1);g.text(x(k-12)+w/2,base-v*u-9,v,'ink',10)}});
 for(const m of [-12,-7,-3,0,7,12])g.text(x(m)+w/2,base+14,neg(m),m===-3&&i>2?'gold':'muted',10);
 return ['The modified crank counts for size 12. They add up to 77 and are the same on both sides.','These are the steps between neighbours. Left of the middle they mostly go up.',
  'To find the quotient at −3, add the steps at −3 and −10. The first is level and the gold one goes up by 1, so the answer is 1.','Doing this for every place up to −3 gives the left half of the quotient.','The right half is the mirror image around −3. All the numbers together make 11, and 11 × 7 = 77.'][i];
},170);
const P=[1,1,2,3,5,7,11,15,22,30,42,56,77,101],st=k=>k?P[k]-P[k-1]:1;
widget('ending','The landing step',t=>{
 const c=t.canvas(178);let l=5,on=false,out;
 const go=()=>{const g=c.clear(),K=l+2,w=292/K,top=st(l+1),u=118/top;
  for(let k=0;k<K-0;k++){const x=310-(k+1)*w,v=k===0&&on?0:st(k);if(k>l+1)continue;g.rect(x,146-v*u,w-2,Math.max(v*u,.5),k===l?'lilac':'mint','none',2);g.text(x+w/2-1,158,k===0?'N':'N−'+k,'muted',l===11?7.5:10);
   if(k===l&&on)g.rect(x,146-(v+1)*u,w-2,u-1,'purple','none',2);if(k===0&&!on)g.rect(x,146-u,w-2,u-1,'purple','none',2)}
  g.line(14,146,312,146,'line',1.5);b.textContent=on?'Put the block back':'Slide the last block in';
  out(on?'The block now sits on step N−'+l+', which has height '+(st(l)+1)+'. The next step inwards has height '+st(l+1)+', so the staircase still goes down.':'The purple block at N stands alone, because no partition has crank N−1. Step N−'+l+' has height '+st(l)+'.')};
 t.pick('Buckets',[5,7,11],v=>{l=+v;go()});const b=t.button('Slide the last block in',()=>{on=!on;go()});out=t.say();go();
});
widget('sizes','Any prime, any size',t=>{
 const c=t.canvas(182);let l=5,n=3,out;
 const go=()=>{const S=l*n+B[l],a=fix(S,l),q=divide(a,l);chart(c.clear(),a,q,S,l,true);
  out('Size '+S+' has '+fmt(a.reduce((x,y)=>x+y,0))+' partitions. Dividing by the factor for '+l+' leaves numbers that add to '+fmt(q.reduce((x,y)=>x+y,0))+'. The smallest is '+Math.min(...q)+'.')};
 t.pick('Buckets',[5,7,11],v=>{l=+v;go()});t.slider('n',0,5,3,v=>{n=v;go()});out=t.say();go();
});
lesson({scene:'hill',frames:[0,1,3,4],question:'Why move a partition by exactly ℓ places?',options:['It stays in the same bucket','It makes the list longer','It removes the partition'],correct:0,link:'The buckets stay level, so the division is still exact.',next:['buckets','repair','ending']});
})();
