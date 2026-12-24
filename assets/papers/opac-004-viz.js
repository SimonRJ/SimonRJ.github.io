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
{ // ---- second pass ----
const PP=[1];for(let n=1;n<=75;n++){let s=0;for(let k=1;;k++){const a=k*(3*k-1)/2,b=a+k;if(a>n)break;s+=(k%2?1:-1)*(PP[n-a]+(b<=n?PP[n-b]:0))}PP[n]=s}
const parts=(n,m=n)=>n?Array.from({length:Math.min(n,m)},(_,i)=>Math.min(n,m)-i).flatMap(k=>parts(n-k,k).map(r=>[k,...r])):[[]],on=(cx,cy,r,h,m)=>[cx+r*Math.sin(2*Math.PI*h/m),cy-r*Math.cos(2*Math.PI*h/m)],tr=j=>j*(j+1)/2;
widget('columns','Write the numbers in rows of five, seven or eleven',t=>{
 const c=t.canvas(186);let l=5,out;const go=()=>{const g=c.clear(),rows=Math.min(7,Math.floor(60/l)),w=308/l,h=172/rows;for(let r=0;r<rows;r++)for(let k=0;k<l;k++){const n=r*l+k,v=PP[n],hit=v%l===0;g.cell(6+k*w,6+r*h,w-2,h-2,v>999999?(v/1e6).toFixed(1)+'M':v,k===B[l]?'teal':hit?'mint':'mist',k===B[l]?'white':'ink',l===11?8.5:l===7?11:12.5)}out('The numbers p(0), p(1), p(2), … in rows of '+l+'. Every number in the dark column is a multiple of '+l+'. Pale green ones are multiples by chance. The column starts at p('+B[l]+') = '+PP[B[l]]+'.')};
 t.pick('Row length',[5,7,11],v=>{l=+v;go()});out=t.say();go();
});
widget('longdiv','Divide one step at a time',t=>{
 const c=t.canvas(182);let n=4,mv=false,i=0,out;const go=()=>{const l=n%5===4?5:7,a=mv?fix(n,l):row(n),q=[],r=[...a],L=a.length-l+1;i=Math.min(i,L);for(let k=0;k<i;k++){const v=q[k]=r[k];for(let j=0;j<l;j++)r[k+j]-=v}const g=c.clear(),w=Math.min(34,304/a.length),x=k=>160+(k-a.length/2)*w;g.text(8,10,'what is left of the list','muted',11,'start');r.forEach((v,k)=>g.cell(x(k),22,w-2,28,neg(v),v<0?'rose':v?'mint':'mist',v?'ink':'line',Math.min(14,w*.55)));if(i<L)g.rect(x(i)-1,18,l*w,36,'none','gold',5);g.text(8,96,'the quotient','muted',11,'start');q.forEach((v,k)=>g.cell(x(k),108,w-2,28,neg(v),v<0?'red':v?'gold':'mist',v?'white':'muted',Math.min(14,w*.55)));for(let k=0;k<a.length;k+=n>5?3:1)g.text(x(k)+w/2,152,neg(k-n),'muted',10);const v=r[i];out(i<L?'Look at the first place in the frame: '+neg(v)+'. This is the next number of the quotient. Take it away from all '+l+' places in the frame.':'Everything is 0: nothing is left over. '+(q.some(z=>z<0)?'But the quotient has negative numbers.':'No number in the quotient is negative.'))};
 t.pick('Size',[4,5,9],v=>{n=+v;i=0;go()});t.pick('List',[['0','crank counts'],['1','with Stanton’s two moves']],v=>{mv=v==='1';i=0;go()});const r=t.row();t.button('Next step',()=>{i++;go()},r);t.button('Start again',()=>{i=0;go()},r);out=t.say();go();
});
widget('jump','Jump by a full round',t=>{
 const c=t.canvas(176);let l=5,s=9,out;const go=()=>{const g=c.clear();for(let h=0;h<l;h++){const p=on(84,88,64,h,l);g.circle(...p,l>7?11:15,h===mod(s,l)?'gold':'mist');g.text(...p,h,h===mod(s,l)?'white':'ink',l>7?11:14)}g.arrow(84,88,...on(84,88,42,mod(s,l),l),'gold',4);g.text(240,60,'score '+neg(s),'ink',20,'middle',700);g.text(240,92,'bucket '+mod(s,l),'gold',17);out('Score '+neg(s)+' lies in bucket '+mod(s,l)+'. Move by '+l+': the hand goes once round and stops at the same bucket. Move by 1, and the bucket changes.')};
 t.pick('Buckets',[5,7,11],v=>{l=+v;b.textContent='Inwards by '+l;go()});const r=t.row();const b=t.button('Inwards by 5',()=>{s-=Math.sign(s)*l;go()},r);t.button('Down by 1',()=>{s--;go()},r);t.button('Start at 9',()=>{s=9;go()},r);t.button('Start at −9',()=>{s=-9;go()},r);out=t.say();go();
});
widget('eight','Eight triangles and one dot make a square',t=>{
 const c=t.canvas(190);let j=3,out;const go=()=>{const g=c.clear(),n=2*j+1,s=172/n,x0=74,K=['teal','purple'],own=(r,q)=>{const a=r-j,b=q-j;if(!a&&!b)return-1;let u=a,v=b,k=0;for(k=0;k<4;k++){if(u<0&&v>=0)return k*2+(v<-u?0:1);[u,v]=[-v,u]}return 0};for(let r=0;r<n;r++)for(let q=0;q<n;q++){const o=own(r,q);g.rect(x0+q*s,8+r*s,s-1.5,s-1.5,o<0?'gold':['teal','mint','purple','lilac','teal','mint','purple','lilac'][o],'none',2)}out('j = '+j+': the triangular number '+tr(j)+'. Eight such triangles and the gold square fill a square of side '+n+': 8 · '+tr(j)+' + 1 = '+(8*tr(j)+1)+' = '+n+'².')};
 t.slider('j',1,8,j,v=>{j=v;go()});out=t.say();go();
});
widget('table7','Add two triangular numbers',t=>{
 const c=t.canvas(206);let l=7,i=3,j=3,out;const go=()=>{const g=c.clear(),K=8,s=22;for(let a=0;a<K;a++){g.text(52,34+a*s,tr(a),'teal',11.5,'end');g.text(70+a*s,12,tr(a),'purple',11.5);for(let b=0;b<K;b++){const v=(tr(a)+tr(b))%l,hit=v===(l===7?5:-1);g.cell(59+b*s,23+a*s,s-2,s-2,v,hit?'gold':'mist',hit?'white':'muted',11.5)}}g.rect(58+j*s,22+i*s,s,s,'none','red',2);const e=tr(i)+tr(j);g.text(280,60,(2*i+1)+'² + '+(2*j+1)+'²','ink',13);g.text(280,82,'= '+((2*i+1)**2+(2*j+1)**2),'ink',13);out(tr(i)+' + '+tr(j)+' = '+e+', remainder '+e%7+' by 7. '+(e%7===5?'Both '+(2*i+1)+' and '+(2*j+1)+' are multiples of 7, so this term is 0.':'The gold cells are the only places with remainder 5. They are rows and columns where 2i + 1 and 2j + 1 are multiples of 7.'))};
 t.slider('i',0,7,i,v=>{i=v;go()});t.slider('j',0,7,j,v=>{j=v;go()});out=t.say();go();
});
widget('complete','Complete the set of roots',t=>{
 const c=t.canvas(180);let l=7,k=0,out;const go=()=>{const g=c.clear(),M=(l-1)/2;k=Math.min(k,M);g.circle(110,90,70,'none','line',1.5);for(let r=0;r<l;r++){const d=Math.min(r,l-r),was=d===1,add=d===0?k>=1:d>1&&k>=d;const p=[110+70*Math.cos(2*Math.PI*r/l),90-70*Math.sin(2*Math.PI*r/l)];g.circle(...p,12,was?'teal':add?'gold':'white',was?'teal':add?'gold':'line',2);g.text(...p,d===0?'1':'ζ'+(r===1?'':['','','²','³','⁴','⁵','⁶','⁷','⁸','⁹','¹⁰'][r]),was||add?'white':'muted',11)}const n=k?1+2*(k-1):0;g.text(258,70,'from the crank: 2','teal',12.5);g.text(258,94,'added: '+n,'gold',12.5);out(k===M?'All '+l+' roots are there. Now the '+l+' factors multiply to 1 − q to the power '+l+'k, and only multiples of '+l+' appear as exponents.':'The crank product has two of the '+l+' roots below the line. '+(k?n+' more have been added. ':'')+'The set is not complete yet.')};
 t.pick('Roots',[5,7,11],v=>{l=+v;k=0;go()}).value=7;const r=t.row();t.button('Add factors',()=>{k++;go()},r);t.button('Start again',()=>{k=0;go()},r);out=t.say();go();
});
widget('needhill','Must the list be a hill?',t=>{
 const c=t.canvas(186),b=[1,1,2,1];let out;const go=()=>{const q=[b[0],b[1],b[2],b[3],b[2],b[1],b[0]],F=Array(11).fill(0),l=5;q.forEach((v,i)=>{for(let j=0;j<l;j++)F[i+j]+=v});const hill=F.slice(1,6).every((v,i)=>v>=F[i])&&F[0]>=0,pos=q.every(v=>v>=0),g=c.clear(),mx=Math.max(1,...F.map(Math.abs)),s=60/mx;F.forEach((v,i)=>{g.rect(10+i*27.5,v>=0?92-v*s:92,23,Math.abs(v)*s,i&&i<6&&v<F[i-1]?'red':'teal','none',2);g.text(21.5+i*27.5,(v>=0?92-v*s:92)-9,neg(v),'ink',12)});g.line(12,92,308,92,'ink',1.2);q.forEach((v,i)=>g.cell(62+i*28,140,24,27,neg(v),v<0?'red':v?'gold':'mist',v?'white':'muted',14));g.text(8,126,'quotient','muted',11.5,'start');out((hill?'One hill. ':'Not a hill. ')+(pos?'The quotient has no negative number.':'The quotient has a negative number.')+(hill?' A hill always gives this.':' Then nothing is promised.'))};
 ['Outer','Second','Third','Middle'].forEach((s,i)=>t.slider(s,-2,4,b[i],v=>{b[i]=+v;go()}));out=t.say();go();
});
widget('topend','Who lives near the top?',t=>{
 const c=t.canvas(196);let k=6,out;const go=()=>{const A=parts(k),g=c.clear(),h=Math.min(17,176/A.length);A.forEach((l,i)=>{const one=l.includes(1);g.text(12,14+i*h,l.join(' + '),one?'line':'teal',12.5,'start',one?400:700);if(!one)g.text(140,14+i*h,'(N − '+k+') + '+l.join(' + '),'purple',12.5,'start')});out('All '+A.length+' partitions of '+k+'. Grey: those with a 1. They match the '+PP[k-1]+' partitions of '+(k-1)+'. Green: the other '+(PP[k]-PP[k-1])+'. Each gives one partition of N with largest part N − '+k+' and crank N − '+k+'.')};
 t.slider('Distance k from the top',2,7,k,v=>{k=v;go()});out=t.say();go();
});
widget('toobig','Ones need too much room',t=>{
 const c=t.canvas(150);let n=20,k=6,w=1,out;const go=()=>{k=Math.min(k,Math.floor(n/2));const need=(n-k+w)*(w+1)+w,m=290/Math.max(need,n),g=c.clear();g.text(12,14,'room: N = '+n,'teal',12.5,'start');g.rect(12,24,n*m,26,'teal','none',3);g.text(12,76,'needed: at least '+need,'red',12.5,'start');for(let i=0;i<n-k+w;i++)g.rect(12+i*(w+1)*m,86,(w+1)*m-1,26,'purple','none',1);g.rect(12+(n-k+w)*(w+1)*m,86,w*m,26,'gold','none',1);out('For crank '+(n-k)+' with '+w+(w===1?' one':' ones')+' you need '+(n-k+w)+' parts of size '+(w+1)+' or more (purple) and the ones (gold). That is '+need+', more than '+n+'. So it can’t happen.')};
 t.slider('Size N',8,40,n,v=>{n=v;go()});t.slider('Distance k',1,20,k,v=>{k=v;go()});t.slider('Ones w',1,4,w,v=>{w=v;go()});out=t.say();go();
});
widget('paint','Partitions in colours',t=>{
 const c=t.canvas(176);let k=7,l=5,out;const go=()=>{const a=Array(35).fill(0);a[0]=1;for(let r=0;r<k;r++)for(let f=1;f<35;f++)for(let n=f;n<35;n++)a[n]+=a[n-f];const g=c.clear(),w=308/l,R=Math.floor(35/l),h=166/R;const good=[];for(let q=0;q<l;q++)if(Array.from({length:R},(_,r)=>a[r*l+q]%l).every(z=>z===0))good.push(q);for(let r=0;r<R;r++)for(let q=0;q<l;q++){const v=a[r*l+q];g.cell(6+q*w,4+r*h,w-2,h-2,v>1e6?v.toExponential(1).replace('e+','·10^'):v,good.includes(q)?'teal':'mist',good.includes(q)?'white':'ink',l===5?11:8)}out(k+(k===1?' colour':' colours')+', rows of '+l+'. '+(good.length?'Columns with only multiples of '+l+': '+good.map(q=>'sizes '+l+'n + '+q).join(', ')+' (as far as shown).':'No column contains only multiples of '+l+'.'))};
 t.slider('Colours k',1,10,k,v=>{k=v;go()});t.pick('Row length',[5,7],v=>{l=+v;go()});out=t.say();go();
});
widget('minusone','Is minus one a square?',t=>{
 const c=t.canvas(180);let p=11,out;const go=()=>{const g=c.clear(),s=156/p;let z=0;for(let a=0;a<p;a++)for(let b=0;b<p;b++){const v=(a*a+b*b)%p;if(!v)z++;g.cell(82+a*s,10+b*s,s-1.2,s-1.2,p>11?'':v,v?'mist':'gold',v?'muted':'white',Math.min(12,s*.6))}const S=new Set(Array.from({length:p},(_,i)=>i*i%p)),y=S.has(p-1);out('Remainders of x² + y² by '+p+'. Gold: remainder 0, '+(z===1?'only at 0 and 0. ':z+' places. ')+(y?'−1 has remainder '+(p-1)+', and this is a square here. So two squares can cancel.':'−1 has remainder '+(p-1)+', and no square has it. So two squares can never cancel.'))};
 t.pick('Prime',[5,7,11,13,17,19],v=>{p=+v;go()}).value=11;out=t.say();go();
});
const NR=(m,n)=>{let s=0;const f=x=>x<0?0:PP[x];for(let k=1;k*(3*k-1)/2+m*k<=n;k++){const e=k*(3*k-1)/2+m*k;s+=(k%2?1:-1)*(f(n-e)-f(n-e-k))}return s};
widget('rankhill','The staircase of the rank',t=>{
 const c=t.canvas(176);let n=20,out;const go=()=>{const r=Array.from({length:n},(_,m)=>NR(m,n)),g=c.clear(),mx=Math.max(...r),R=Math.min(n-1,32),w=298/(R+1),bad=[];for(let m=0;m<=n-3;m++)if(r[m+1]>r[m])bad.push(m+1);for(let m=0;m<=R;m++){const h=r[m]/mx*138;g.rect(11+m*w,152-h,w-1.3,Math.max(r[m]?1:0,h),bad.includes(m)?'red':'teal','none',1);if(m%5===0)g.text(11+m*w+w/2,164,m,'muted',10.5)}out('Size '+n+', counted by rank from 0 upwards. '+(bad.length?bad.length+(bad.length===1?' bar is':' bars are')+' taller than the one before (red).':'No bar is taller than the one before.')+(n>=39?' From 39 on this has been proved.':''))};
 t.slider('Size',5,60,n,v=>{n=v;go()});out=t.say();go();
});
widget('pascal','Powers and remainders',t=>{
 const c=t.canvas(176);let p=5,out;const go=()=>{const g=c.clear(),R=11,s=Math.min(26,300/R);let r=[1];for(let n=0;n<R;n++){r.forEach((v,k)=>{const z=v%p;g.cell(160+(k-(n+1)/2)*s,4+n*15.4,s-2,14,z||'',z?(n===p?'gold':'mint'):'white',n===p?'white':'ink',10.5)});r=[1,...r.slice(1).map((v,k)=>v+r[k]),1]}out('Pascal’s triangle with remainders by '+p+'. Zeros are left blank. In row '+p+' (gold) only the two ends are left. So (1 − y) to the power '+p+' leaves the same remainders as 1 − y to the power '+p+'.')};
 t.pick('Prime',[3,5,7],v=>{p=+v;go()}).value=5;out=t.say();go();
});
}
lesson({scene:'hill',frames:[0,1,3,4],question:'Why move a partition by exactly ℓ places?',options:['It stays in the same bucket','It makes the list longer','It removes the partition'],correct:0,link:'The buckets stay level, so the division is still exact.',next:['buckets','repair','ending']});
})();
