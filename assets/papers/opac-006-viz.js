// Pictures for the OPAC-006 explanation. Every game is really played here.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const neg=v=>String(v).replace('-','−'),row=n=>Array.from({length:n},(_,i)=>i+1);
const dice=seed=>()=>{seed=(seed*1103515245+12345)%2147483648;return seed/2147483648};
const some=(rnd,a,n)=>{a=a.slice();const out=[];while(out.length<n)out.push(a.splice(Math.floor(rnd()*a.length),1)[0]);return out};
function fire(p,k,ch){ch=ch.slice().sort((a,b)=>a-b);p[k]=p[k].filter(c=>c!==ch[0]&&c!==ch[2]);(p[k-1]||=[]).push(ch[0]);(p[k+1]||=[]).push(ch[2]);return ch}
const ready=p=>Object.keys(p).map(Number).filter(k=>p[k].length>2);
const hue=(c,n)=>c<(n+1)/2?'teal':c>(n+1)/2?'gold':'purple';
function street(g,p,lo,hi,w,o={}){const y=o.y||150,s=o.s||21,r=o.r||9.5;g.line(160+lo*w-w/2,y+2,160+hi*w+w/2,y+2,'line',2);
 for(let k=lo;k<=hi;k++){const X=160+k*w;if(o.hot===k)g.rect(X-w/2+1,y-6-(p[k]||[]).length*s,w-2,(p[k]||[]).length*s+7,'lilac','none',5);
  g.text(X,y+14,neg(k),o.hot===k?'purple':'muted',11,'middle',o.hot===k?700:400);
  (p[k]||[]).slice().sort((a,b)=>a-b).forEach((c,j)=>g.node(X,y-r-2-j*s,o.blank?'':c,(o.colour||(()=>'teal'))(c),r))}}
widget('play','The three-chip game',t=>{
 const c=t.canvas(186);let n=7,p,pick,site,moves,out;const rnd=dice(9);
 const show=()=>{const g=c.clear(),y=160,w=58,s=21;g.line(14,y+2,306,y+2,'line',2);
  for(let k=-2;k<=2;k++){g.text(160+k*w,y+15,neg(k),'muted',12);(p[k]||[]).slice().sort((a,b)=>a-b).forEach((v,j)=>{const on=pick.includes(v),Y=y-11-j*s;
   const a=g.circle(160+k*w,Y,on?11:9.5,hue(v,n),on?'ink':'none',2.5),b=g.text(160+k*w,Y+.5,v,'white',11.5);for(const q of [a,b]){q.style.cursor='pointer';q.addEventListener('click',()=>tap(k,v))}})}
  const list=[-2,-1,0,1,2].map(k=>(p[k]||[]).slice().sort((a,b)=>a-b)).filter(a=>a.length),ok=list.every((a,i)=>!i||Math.max(...list[i-1])<Math.min(...a));
  out(!ready(p).length?'Finished after '+moves+' moves: '+list.map(a=>a.join(',')).join(' | ')+(ok?'. In order.':'. Not in order this time. Size '+n+' can go wrong.'):pick.length?'Chosen: '+pick.slice().sort((a,b)=>a-b).join(', ')+'. Pick '+(3-pick.length)+' more at the same site.':'Tap three chips at one site.')};
 const tap=(k,v)=>{if(p[k].length<3){out('That site has fewer than three chips, so it cannot fire.');return}if(site!==k){pick=[];site=k}pick=pick.includes(v)?pick.filter(x=>x!==v):[...pick,v];if(pick.length===3){fire(p,k,pick);moves++;pick=[]}show()};
 const step=()=>{const s=ready(p);if(!s.length)return false;const k=s[Math.floor(rnd()*s.length)];fire(p,k,some(rnd,p[k],3));moves++;pick=[];return true};
 const fresh=()=>{p={0:row(n)};pick=[];site=null;moves=0;out&&show()};fresh();
 t.pick('Chips',[3,5,6,7],v=>{n=+v;fresh()}).value=7;const r=t.row();
 t.button('Random move',()=>{step();show()},r);t.button('Finish at random',()=>{while(step());show()},r);t.button('Start again',fresh,r);out=t.say();show();
});
const D=4,plan=[];for(let s=0;s<D;s++)for(let k=s;k>s-D;k--)plan.push([s,k]);
scene('sweeps','The broom at work',16,(i,g)=>{
 const q={};for(let k=-D+1;k<D;k++)q[k]=k?2:3;q[-D]=q[D]=0;for(const [,k] of plan.slice(0,i)){q[k]-=2;q[k-1]++;q[k+1]++}
 for(let k=-D;k<=D;k++){const x=160+k*33,hot=plan[i]&&plan[i][1]===k;if(hot)g.rect(x-15,50,30,92,'lilac','none',5);for(let j=0;j<q[k];j++)g.circle(x,130-j*24,10,q[k]===3?'purple':'teal');g.text(x,160,neg(k),hot?'purple':'muted',11.5,'middle',hot?700:400)}
 g.line(12,143,308,143,'line',2);
 if(i<16)g.text(160,22,'sweep '+plan[i][0],'ink',14,'middle',700);
 return i<16?(plan[i][1]===plan[i][0]?'Sweep '+plan[i][0]+' starts at site '+plan[i][0]+', the only site with three chips.':'The three has moved on to site '+neg(plan[i][1])+'.'):'Four sweeps of four moves are over. Site 0 has 1 chip, the two ends gained 1 each, and the rest have 2.';
},172);
const f=(m,k)=>(m-Math.abs(k))**2;
function game(n,seed){const m=(n+1)/4,rnd=dice(seed),p={0:row(n)},seen={},log=[];let s;
 while((s=ready(p)).length){const k=s[Math.floor(rnd()*s.length)];seen[k]=(seen[k]||0)+1;const j=f(m,k)-seen[k],size=p[k].length;log.push({k,j,size,in:j<m-Math.abs(k),ch:fire(p,k,some(rnd,p[k],3))})}return {log,p}}
function waiting(n,seed){const {log}=game(n,seed),p={0:row(n)};for(const e of log)if(!e.in)fire(p,e.k,e.ch);return p}
widget('late','Three chips, every time',t=>{
 const c=t.canvas(190);let seed=21,out;
 const go=()=>{const m=4,{log}=game(15,seed++),g=c.clear();
  for(const e of log){const x=e.k>=0?e.j+e.k:e.j,y=e.k>=0?e.j:e.j-e.k,Y=164-(x+y)*13;if(Y<8)continue;g.cell(160+e.k*42-15,Y-9,30,18,e.size,e.in?'teal':'sand',e.in?'white':'ink',11.5)}
  for(let k=-3;k<=3;k++)g.text(160+k*42,182,neg(k),'muted',11);
  out('The game took '+log.length+' moves. All 16 diamond moves found exactly 3 chips. The other moves found between '+Math.min(...log.filter(e=>!e.in).map(e=>e.size))+' and '+Math.max(...log.filter(e=>!e.in).map(e=>e.size))+'.')};
 t.button('Play another random game',go);out=t.say();go();
});
widget('crowd','The waiting picture',t=>{
 const c=t.canvas(186);let a=3,seed=4,out;
 const go=()=>{const m=4,p=waiting(15,seed),g=c.clear(),w=42,small=v=>v<=2*a-1;
  g.rect(160-3.5*w,20,(a-1)*w,130,'mint','none',6);street(g,p,-3,3,w,{y:138,s:27,r:11,colour:v=>small(v)?'teal':'line'});
  if(a>1)g.text(160-3.5*w+(a-1)*w/2,32,'home','teal',12);
  const cnt=l=>Object.entries(p).filter(([k])=>+k>l).flatMap(q=>q[1]).filter(small).length,home=Object.entries(p).filter(([k])=>+k<a-m).flatMap(q=>q[1]).filter(small).length;
  const bits=[];for(let l=0;l<a;l++)bits.push(cnt(l)+' right of '+l+' (limit '+(a-l-1)+')');
  out('Small chips: 1 to '+(2*a-1)+'. '+bits.join(', ')+'. Already home: '+home+' (at least '+(a-1)+').')};
 t.slider('a',1,4,3,v=>{a=v;go()});t.button('Another random game',()=>{seed++;go()});out=t.say();go();
});
widget('score','The home score',t=>{
 const c=t.canvas(190);const m=4,moves=[];for(let s=0;s<m;s++)for(let k=s;k>s-m;k--)moves.push([s,k]);let a=3,seed=4,i=0,out;
 const go=()=>{const p=waiting(15,seed);moves.slice(0,i).forEach(([,k])=>fire(p,k,p[k]));const g=c.clear(),w=35,small=v=>v<=2*a-1;
  g.rect(160-4.5*w,18,a*w,136,'mint','none',6);g.text(160-4.5*w+a*w/2,29,'home','teal',12);
  street(g,p,-4,4,w,{y:142,s:27,r:11,hot:i<16?moves[i][1]:undefined,colour:v=>small(v)?'teal':'line'});
  const home=Object.entries(p).filter(([k])=>+k<a-m).flatMap(q=>q[1]).filter(small).length,done=Math.floor(i/m),s=done-1;
  const want=Math.min(2*a-1,a+s);g.text(160,176,'score '+home+' of '+(2*a-1),'ink',13,'middle',700);
  out((i===16?'All sweeps are over. ':i%m===0?(done?'After sweep '+s+': ':'Before the first sweep: '):'During sweep '+done+': ')+(i%m===0?'the score is '+home+', and the lemma promises at least '+want+'.':'the score is '+home+'.'))};
 t.slider('a',1,4,3,v=>{a=v;go()});const r=t.row();
 t.button('Next move',()=>{i=Math.min(16,i+1);go()},r);t.button('Next sweep',()=>{i=Math.min(16,(Math.floor(i/m)+1)*m);go()},r);t.button('New game',()=>{seed++;i=0;go()},r);out=t.say();go();
});
{ // ---- second pass ----
const allEnds=n=>{const seen=new Set(),ends=new Map(),st=p=>Object.keys(p).map(Number).filter(k=>p[k].length).sort((a,b)=>a-b).map(k=>k+':'+p[k].slice().sort((a,b)=>a-b).join('.')).join('|'),go=p=>{const s=st(p);if(seen.has(s))return;seen.add(s);const R=ready(p);if(!R.length){ends.set(s,p);return}for(const k of R){const a=p[k];for(let i=0;i<a.length;i++)for(let j=i+1;j<a.length;j++)for(let l=j+1;l<a.length;l++){const q={};for(const z in p)q[z]=p[z].slice();fire(q,k,[a[i],a[j],a[l]]);go(q)}}};go({0:row(n)});return[...ends.values()]},store={};
const isSorted=p=>{const L=Object.keys(p).map(Number).sort((a,b)=>a-b).map(k=>p[k]).filter(a=>a.length);return L.every((a,i)=>!i||Math.max(...L[i-1])<Math.min(...a))};
widget('endings','Every possible ending',t=>{
 const c=t.canvas(140);let n=5,i=0,out;const go=()=>{const E=store[n]??=allEnds(n).sort((a,b)=>isSorted(b)-isSorted(a));i=(i+E.length)%E.length;const p=E[i],g=c.clear();street(g,p,-2,2,58,{y:108,s:27,r:11,colour:v=>hue(v,n)});g.text(160,14,isSorted(p)?'in order':'not in order',isSorted(p)?'teal':'red',15,'middle',700);out('Ending '+(i+1)+' of '+E.length+' for '+n+' chips. The computer tried every move in every game. '+(E.length===1?'All games end like this.':E.filter(isSorted).length+' of them is in order.'))};
 t.slider('Chips',3,7,n,v=>{n=v;i=0;go()});t.button('Next ending',()=>{i++;go()},t.row());out=t.say();go();
});
const settle=n=>{const q={0:0},k0={};let tot=0;for(let c=0;c<n;c++){q[0]++;for(;;){const k=Object.keys(q).map(Number).find(z=>q[z]>2);if(k===undefined)break;q[k]-=2;q[k-1]=(q[k-1]||0)+1;q[k+1]=(q[k+1]||0)+1;k0[k]=(k0[k]||0)+1;tot++}}return[q,k0,tot]};
widget('drop','Drop blank chips one by one',t=>{
 const c=t.canvas(170);let n=7,out;const go=()=>{const[q,,tot]=settle(n),[,,was]=settle(n-1),g=c.clear(),B=Math.max(...Object.keys(q).map(Number)),w=Math.min(44,300/(2*B+1));g.line(8,138,312,138,'line',2);for(let k=-B;k<=B;k++){const x=160+k*w,v=q[k]||0;for(let j=0;j<v;j++)g.circle(x,124-j*30,Math.min(12,w*.4),v===1?'gold':'teal');g.text(x,152,neg(k),'muted',11)}out(n+' chips: '+Object.keys(q).map(Number).sort((a,b)=>a-b).map(k=>q[k]).join(', ')+'. The last chip '+(tot-was?'started '+(tot-was)+(tot-was===1?' move.':' moves of the broom.'):'did nothing.')+' Pattern: '+['single ends','a single in the middle','twos everywhere','three singles'][n%4]+'.')};let sl;
 t.button('One more chip',()=>{n=Math.min(30,n+1);sl.set(n);go()},t.row());sl=t.slider('Chips',1,30,n,v=>{n=v;go()});out=t.say();go();
});
widget('odd','Odd numbers build a square',t=>{
 const c=t.canvas(186);let m=4,k=0,out;const go=()=>{k=Math.min(k,m);const g=c.clear(),r=m-k,s=Math.min(30,150/m);for(let a=0;a<r;a++)for(let b=0;b<r;b++)g.rect(16+a*s,166-(b+1)*s,s-2,s-2,['teal','mint','purple','lilac','gold','sand'][Math.max(a,b)%6],'none',2);for(let j=0;j<=m;j++){const h=(m-j)**2;g.rect(200+j*Math.min(20,110/(m+1)),150-h*120/(m*m),Math.min(17,100/(m+1)),Math.max(1,h*120/(m*m)),j===k?'gold':'mist','none',1);g.text(200+j*Math.min(20,110/(m+1))+8,162,j,j===k?'gold':'muted',11)}g.text(255,176,'site k','muted',11);out('m = '+m+', site '+k+': '+(r?Array.from({length:r},(_,i)=>2*i+1).join(' + ')+' = '+r*r:'0')+' moves. Each site nearer to 0 adds the next odd number, one more corner strip.')};
 t.slider('m',2,6,m,v=>{m=v;go()});t.slider('Site k',0,6,k,v=>{k=v;go()});out=t.say();go();
});
widget('address','An address for each late move',t=>{
 const c=t.canvas(196);let m=4,x=1,y=1,out;const go=()=>{x=Math.min(x,m-1);y=Math.min(y,m-1);const g=c.clear(),P=(a,b)=>[160+(a-b)*Math.min(36,130/m),170-(a+b)*Math.min(24,150/(2*m-1))];for(let a=0;a<m;a++)for(let b=0;b<m;b++)[[a+1,b],[a,b+1]].forEach(([u,v])=>{if(u<m&&v<m)g.line(...P(a,b),...P(u,v),'line',1.5)});for(let a=0;a<m;a++)for(let b=0;b<m;b++){const me=a===x&&b===y,bef=a>=x&&b>=y,aft=a<=x&&b<=y;g.circle(...P(a,b),me?12:9,me?'gold':bef?'purple':aft?'teal':'mist',me?'none':'line',1);if(me)g.text(...P(a,b),x-y>0?x-y:neg(x-y),'white',12)}out('Move ('+x+', '+y+') is at site '+neg(x-y)+', and '+Math.min(x,y)+(Math.min(x,y)===1?' more move follows':' more moves follow')+' there. Purple moves must come before it, green ones after it. Grey ones may come before or after.')};
 t.slider('m',2,6,m,v=>{m=v;go()});t.slider('x',0,5,x,v=>{x=v;go()});t.slider('y',0,5,y,v=>{y=v;go()});out=t.say();go();
});
steps('back','Count backwards at one site',['The end of the game. Site 0 keeps one chip.','Go back before its last move: two chips more, one from the left and one from the right.','That makes three, just enough. If a neighbour were still to move, its chip would be missing now.','Then only two chips would be here, and the site could not fire. So the last move of site 0 comes after all moves of its neighbours.'],(i,g)=>{
 g.line(30,140,290,140,'line',2);[-1,0,1].forEach(k=>g.text(160+k*90,156,neg(k),'muted',13));const n=[1,3,3,2][i];for(let j=0;j<n;j++)g.circle(160,124-j*32,13,j===0?'teal':'gold');if(i===1||i===2){g.arrow(90,92,140,92,'gold',2.5);g.arrow(230,60,180,60,'gold',2.5)}if(i===3){g.circle(160,60,13,'white','red',2);g.text(160,60,'?','red',14);g.text(160,24,'only 2: no move','red',14,'middle',700)}if(i===2)g.text(160,24,'exactly 3','teal',14,'middle',700)
},170);
widget('shadow','The shadow game',t=>{
 const c=t.canvas(190);let a=3,n=11,p,S,seed=5,rnd,last,out;const small=v=>v<=2*a-1,list=()=>Object.keys(p).map(Number).sort((x,y)=>y-x).flatMap(k=>p[k].filter(small).map(()=>k));const fresh=()=>{p={0:row(n)};S=Array(2*a-1).fill(0);rnd=dice(seed);last='All chips are at 0. Both lists agree.'};const step=()=>{const R=ready(p);if(!R.length){last='The game is over.';return}const k=R[Math.floor(rnd()*R.length)],ch=some(rnd,p[k],3),n3=ch.filter(small).length,L=list(),u=L.indexOf(k);fire(p,k,ch);if(n3===3&&S[u]===k){const e=S.lastIndexOf(k);S[u]=k+1;S[e]=k-1;S.sort((x,y)=>y-x);last='Three small chips fired at site '+neg(k)+'. The shadow fired there too.'}else last=n3===3?'Three small chips fired at site '+neg(k)+'. The shadow was already ahead.':'A large chip took part at site '+neg(k)+'. The shadow rests.'};const go=()=>{const g=c.clear(),L=list(),w=Math.min(38,300/L.length);const X=j=>160+(j-(L.length-1)/2)*w,Y=v=>92-v*26;g.line(8,92,312,92,'line',1.5);g.text(306,82,'0','muted',11);L.forEach((v,j)=>{g.rect(X(j)-w*.4,Y(S[j]),w*.8,3,'purple','none',0);g.line(X(j),Y(S[j]),X(j),Y(v),'lilac',2);g.circle(X(j),Y(v),6,'teal')});g.text(10,12,'purple: shadow, green: small chips','muted',11.5,'start');out(last+' Lists from right to left. Real: '+L.map(neg).join(', ')+'. Shadow: '+S.map(neg).join(', ')+(L.every((v,j)=>v<=S[j])?'. The shadow is ahead in every place.':'. !'))};
 t.slider('a (small chips: 2a − 1)',1,3,a,v=>{a=v;fresh();go()});const r=t.row();t.button('Random move',()=>{step();go()},r);t.button('5 moves',()=>{for(let i=0;i<5;i++)step();go()},r);t.button('New game',()=>{seed+=3;fresh();go()},r);out=t.say();fresh();go();
});
widget('home','Home has just enough room',t=>{
 const c=t.canvas(170);let m=4,a=2,out;const go=()=>{a=Math.min(a,m);const g=c.clear(),w=Math.min(40,300/(2*m+1));g.rect(160-(m+.5)*w,26,a*w,100,'mint','none',6);g.text(160-(m+.5)*w+a*w/2,38,'home','teal',12);let v=1;for(let k=-m;k<=m;k++){const x=160+k*w,q=Math.abs(k)===m||k===0?1:2;for(let j=0;j<q;j++){const s=v<=2*a-1;g.node(x,112-j*30,v,s?'teal':'line',Math.min(12,w*.42));v++}g.text(x,142,neg(k),'muted',11)}g.line(8,128,312,128,'line',2);out('m = '+m+', a = '+a+'. The small chips are 1 to '+(2*a-1)+'. The first '+a+(a===1?' site has room':' sites have room')+' for 1'+(a>1?' + 2 · '+(a-1):'')+' = '+(2*a-1)+' chips. If they are all home for every a, each chip is in its place.')};
 t.slider('m',2,5,m,v=>{m=v;go()});t.slider('a',1,5,a,v=>{a=v;go()});out=t.say();go();
});
widget('bundle','Fire in bundles',t=>{
 const c=t.canvas(176);let r=2,d=false,out;const go=()=>{const g=c.clear(),s=Math.min(24,130/(3*r)),y=156;g.line(20,y+3,300,y+3,'line',2);for(let i=0;i<3*r;i++){const b=Math.floor(i/r),x=d?160+(b-1)*90:160,h=d?i%r:i;g.node(x,y-s/2-h*s,i+1,['teal','purple','gold'][b],s*.46)}[-1,0,1].forEach(k=>g.text(160+k*90,y+14,neg(k),'muted',12));out(3*r+' chips fire together: the '+r+' smallest go left, the '+r+' largest go right, and '+r+(r===1?' stays':' stay')+'. With r = '+r+' every game with '+r+'(4m − 1) chips sorts: '+[1,2,3].map(m=>r*(4*m-1)).join(', ')+', …')};
 t.slider('Bundle size r',1,4,r,v=>{r=v;go()});t.button('Fire, or undo',()=>{d=!d;go()},t.row());out=t.say();go();
});
steps('eleven','Three moves that break a side remark',['Eleven chips with double numbers, all at site 0.','Fire −3, −2 and 0. Chip −3 goes left and 0 goes right.','Fire 1, 2 and 3. Chip 1 goes left and 3 goes right.','Fire 1, 2 and 2. Now both chips with the number 1 are on site −1.'],(i,g)=>{
 const p={'-1':[],0:[-3,-2,-2,-1,-1,0,1,1,2,2,3],1:[]},mv=(l,r)=>{for(const[v,k]of[[l,-1],[r,1]]){p[0].splice(p[0].indexOf(v),1);p[k].push(v)}};if(i>0)mv(-3,0);if(i>1)mv(1,3);if(i>2)mv(1,2);g.line(20,166,300,166,'line',2);[-1,0,1].forEach(k=>{p[k].forEach((v,j)=>{const col=k===0?Math.floor(j/6):0;g.node(160+k*96+(k===0?(col*30-15):0),152-(k===0?j%6:j)*25,neg(v),i===3&&k===-1&&v===1?'red':'teal',11)});g.text(160+k*96,178,neg(k),'muted',12)})
},188);
widget('twogames','Two players, the same result',t=>{
 const c=t.canvas(186);let n=11,s=3,out;const play=sd=>{const rnd=dice(sd),q={0:n},T={},O=[];for(;;){const R=Object.keys(q).map(Number).filter(k=>q[k]>2);if(!R.length)break;const k=R[Math.floor(rnd()*R.length)];q[k]-=2;q[k-1]=(q[k-1]||0)+1;q[k+1]=(q[k+1]||0)+1;T[k]=(T[k]||0)+1;O.push(k)}return[q,T,O]};const go=()=>{const A=play(s),B=play(s+77),g=c.clear();[[A,'teal',12],[B,'purple',96]].forEach(([[q,T,O],co,y],i)=>{g.text(8,y,'player '+(i+1),co,12,'start',700);const w=Math.min(15,300/O.length);O.forEach((k,j)=>g.cell(8+j*w,y+10,w-1,20,w>9?neg(k):'',k===0?'gold':k<0?'mint':'lilac','ink',Math.min(10,w*.75)));const ks=Object.keys(T).map(Number).sort((a,b)=>a-b);ks.forEach((k,j)=>{const x=160+(j-(ks.length-1)/2)*44;g.text(x,y+46,'site '+neg(k),'muted',10.5);g.text(x,y+62,T[k]+'×',co,14)})});out(n+' blank chips. The strips show at which site each move was made: the order differs. But both players made '+A[2].length+' moves, and each site fired equally often.')};
 t.slider('Chips',4,15,n,v=>{n=v;go()});t.button('Two new players',()=>{s+=5;go()},t.row());out=t.say();go();
});
widget('energy','A meter that only goes up',t=>{
 const c=t.canvas(186);let n=7,q,mv,rnd=dice(8),out;const fresh=()=>{q={0:n};mv=0};const go=()=>{const g=c.clear(),E=Object.entries(q).reduce((s,[k,v])=>s+k*k*v,0),m=(n+1)/4,mx=2*m*(2*m*m+1)/3;for(let k=-3;k<=3;k++){for(let j=0;j<(q[k]||0);j++)g.circle(130+k*32,136-j*19,8.5,(q[k]||0)>2?'purple':'teal');g.text(130+k*32,158,neg(k),'muted',11)}g.line(16,146,244,146,'line',2);g.rect(272,20,24,126,'mist','none',4);g.rect(272,146-126*E/mx,24,126*E/mx,'gold','none',4);g.text(284,158,E,'gold',14,'middle',700);out('Sum of the squares of all positions: '+E+'. After '+mv+(mv===1?' move: 2':' moves: 2')+' · '+mv+' = '+2*mv+'. '+(Object.values(q).some(v=>v>2)?'It can rise to '+mx+', and then the game is over.':'The game is over. No game with '+n+' chips has more or fewer moves.'))};
 t.pick('Chips',[3,7,11],v=>{n=+v;fresh();go()}).value=7;const r=t.row();t.button('Random move',()=>{const R=Object.keys(q).map(Number).filter(k=>q[k]>2);if(R.length){const k=R[Math.floor(rnd()*R.length)];q[k]-=2;q[k-1]=(q[k-1]||0)+1;q[k+1]=(q[k+1]||0)+1;mv++}go()},r);t.button('Start again',()=>{fresh();go()},r);out=t.say();fresh();go();
});
widget('cut','Find a mistake with a cut',t=>{
 const Q={'sorted':[[1],[2,3],[4],[5,6],[7]],'3 and 4 exchanged':[[1],[2,4],[3],[5,6],[7]],'1 and 2 exchanged':[[2],[1,3],[4],[5,6],[7]],'6 and 7 exchanged':[[1],[2,3],[4],[5,7],[6]]};const c=t.canvas(140);let k='3 and 4 exchanged',b=2,out;const go=()=>{const g=c.clear(),P=Q[k];P.forEach((a,i)=>{a.forEach((v,j)=>{const s=v<=b;g.node(50+i*55,104-j*32,s?'0':'1',s?'teal':'gold',13);g.text(50+i*55+18,104-j*32,v,'muted',10.5)});g.text(50+i*55,130,neg(i-2),'muted',11)});g.line(14,118,306,118,'line',2);let bad=false;P.forEach((a,i)=>P.slice(i+1).flat().forEach(v=>a.forEach(u=>{if(u>b&&v<=b)bad=true})));out('Cut after '+b+': numbers up to '+b+' become 0, the others 1. '+(bad?'A 1 stands left of a 0. This cut shows the mistake.':'All zeros are left of the ones or share a site with them. This cut shows no mistake.'))};
 t.pick('Picture',Object.keys(Q),v=>{k=v;go()}).value=k;t.slider('Cut c',1,6,b,v=>{b=v;go()});out=t.say();go();
});
}
lesson({scene:'sweeps',frames:[0,2,4,16],question:'In each move, which chip does the broom carry on to the left?',options:['The smallest of the three','The middle one','The one that arrived last'],correct:0,link:'So small chips travel to the left end.',next:['play','crowd','score']});
})();
