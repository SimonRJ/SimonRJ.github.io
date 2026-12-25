// Pictures for the OPAC-007 explanation. Every game is really played here.
(()=>{
'use strict';
const {scene,steps,widget,lesson}=W;
const R=2,neg=v=>String(v).replace('-','−');
const hue=c=>c<=2?'teal':c<=4?'blue':c<=6?'gold':'red';
const X=(k,w=46)=>160+k*w;
function street(g,pos,o={}){const lo=o.lo??-2,hi=o.hi??2,w=o.w||58,y=o.y||150,s=o.s||24;
 g.line(X(lo,w)-26,y+2,X(hi,w)+26,y+2,'line',2);
 for(let k=lo;k<=hi;k++){g.text(X(k,w),y+15,neg(k),k===o.hot?'purple':'muted',12,'middle',k===o.hot?700:400);const p=pos[k]||[];
  if(k===o.hot)g.rect(X(k,w)-w/2+2,y-4-Math.max(1,p.length)*(s*.72),w-4,Math.max(1,p.length)*(s*.72)+4,'lilac','none',6);
  p.slice().sort((a,b)=>a-b).forEach((c,j)=>g.node(X(k,w),y-s*.4-j*Math.min(s*.72,(y-48)/p.length),o.plain?'':c,o.colour?o.colour(c):hue(c),s*.34+1))}}
const clone=p=>Object.fromEntries(Object.entries(p).map(([k,v])=>[k,v.slice()]));
function fire(p,k,ch){ch=ch.slice().sort((a,b)=>a-b);const r=ch.length/2;p[k]=p[k].filter(c=>!ch.includes(c));
 (p[k-1]||=[]).push(...ch.slice(0,r));(p[k+1]||=[]).push(...ch.slice(r))}
const ready=(p,t=2*R)=>Object.keys(p).map(Number).filter(k=>p[k].length>=t);
// A small repeatable random source.
const dice=seed=>()=>{seed=(seed*1103515245+12345)%2147483648;return seed/2147483648};
const some=(rnd,a,n)=>{a=a.slice();const out=[];while(out.length<n)out.push(a.splice(Math.floor(rnd()*a.length),1)[0]);return out};
const row=n=>Array.from({length:n},(_,i)=>i+1);
widget('play','The four-chip game',t=>{
 const c=t.canvas(190);let p,pick,site,out,moves,rnd=dice(5);
 const show=()=>{const g=c.clear(),y=164,w=58;g.line(18,y+2,302,y+2,'line',2);
  for(let k=-2;k<=2;k++){g.text(X(k,w),y+15,neg(k),'muted',12);(p[k]||[]).slice().sort((a,b)=>a-b).forEach((v,j)=>{const on=pick.includes(v);g.circle(X(k,w),y-10-j*19,on?11:9,hue(v),on?'ink':'none',2.5);const n=g.text(X(k,w),y-9.5-j*19,v,'white',11);
   for(const q of [c.svg.children[c.svg.children.length-2],n]){q.style.cursor='pointer';q.addEventListener('click',()=>tap(k,v))}})}
  const left=ready(p).length;const all=[-2,-1,1,2].map(k=>(p[k]||[]).slice().sort((a,b)=>a-b).join(','));
  out(!left?'Finished after '+moves+' moves: '+all.join(' | ')+'. Sorted, as the theorem says.':pick.length?'Chosen: '+pick.slice().sort((a,b)=>a-b).join(', ')+'. Pick '+(4-pick.length)+' more at the same site.':'Tap four chips at one site. The two smallest go left and the two largest go right.')};
 const tap=(k,v)=>{if((p[k]||[]).length<4){out('That site has fewer than four chips, so it cannot fire.');return}
  if(site!==k){pick=[];site=k}pick=pick.includes(v)?pick.filter(x=>x!==v):[...pick,v];if(pick.length===4){fire(p,k,pick);moves++;pick=[]}show()};
 const step=()=>{const s=ready(p);if(!s.length)return false;const k=s[Math.floor(rnd()*s.length)];fire(p,k,some(rnd,p[k],4));moves++;pick=[];return true};
 const fresh=()=>{p={0:row(8)};pick=[];site=null;moves=0;out&&show()};fresh();
 const r=t.row();t.button('Random move',()=>{step();show()},r);t.button('Finish at random',()=>{while(step());show()},r);t.button('Start again',fresh,r);out=t.say();show();
});
// The diamond: (x,y) sits in column x-y. Rows are played from the top.
const m5=5,cellAt=(x,y)=>[160+(x-y)*31,146-(x+y)*16];
scene('diamond','A map of the last moves',9,(i,g)=>{
 for(let x=0;x<m5;x++)for(let y=0;y<m5;y++)for(const [a,b] of [[x+1,y],[x,y+1]])if(a<m5&&b<m5)g.line(...cellAt(x,y),...cellAt(a,b),'line',1.5);
 for(let x=0;x<m5;x++)for(let y=0;y<m5;y++){const done=8-(x+y)<i,now=8-(x+y)===i-1;g.circle(...cellAt(x,y),now?8:6.5,now?'gold':done?'teal':'mist',done?'none':'line')}
 for(let k=-4;k<=4;k++)g.text(160+k*31,168,neg(k),'muted',11);
 return i===0?'Each dot is a move. Its column is the site where it happens. The bottom dot is the last move at site 0.':
  i===1?'The top move at site 0 goes first. It needs nothing above it.':i<9?'Next come the '+[0,0,2,3,4,5,4,3,2][i]+' moves in this row. Each has the moves just above it already behind it.':'The last move of the game is at site 0. In all, 25 moves were played with no choice at any point.';
},180);
widget('count','How many chips are there when it fires?',t=>{
 const c=t.canvas(176);let seed=11,out;const m=4,f=k=>{const a=m-Math.abs(k);return a*(a+1)/2};
 const go=()=>{const rnd=dice(seed++),p={0:row(4*m)},seen={},log=[];let s;
  while((s=ready(p)).length){const k=s[Math.floor(rnd()*s.length)];seen[k]=(seen[k]||0)+1;log.push([k,f(k)-seen[k],p[k].length]);fire(p,k,some(rnd,p[k],4))}
  const g=c.clear();
  for(const [k,j,n] of log){const x=k>=0?j+k:j,y=k>=0?j:j-k,inside=x<m&&y<m,X0=160+k*42,Y0=150-(x+y)*11.5;if(Y0<8)continue;g.cell(X0-15,Y0-9,30,18,n,inside?'teal':'sand',inside?'white':'ink',11.5)}
  for(let k=-3;k<=3;k++)g.text(160+k*42,168,neg(k),'muted',11);
  const mess=log.filter(([k,j])=>j>=m-Math.abs(k)),big=Math.max(...mess.map(q=>q[2]));
  out('A random game with 16 chips and '+log.length+' moves. Green diamond moves all found exactly 4 chips. Sand-coloured earlier moves found up to '+big+'.')};
 t.button('Play another random game',go);out=t.say();go();
});
widget('fence','Two groups and their fences',t=>{
 const c=t.canvas(182);let rnd=dice(3),p,far,moves,out;
 const show=()=>{const g=c.clear(),w=42,col=v=>v<=2?'teal':v<=4?'purple':'line';
  street(g,p,{lo:-3,hi:3,w,s:20,colour:col,y:152});g.line(X(0,w)+21,30,X(0,w)+21,156,'teal',2,true);g.line(X(1,w)+21,30,X(1,w)+21,156,'purple',2,true);
  g.text(X(0,w)+19,18,'chips 1, 2','teal',10.5,'end');g.text(X(1,w)+25,18,'chips 3, 4','purple',10.5,'start');
  out((ready(p).length?moves+' moves so far. ':'Finished after '+moves+' moves. ')+'Furthest right so far: chips 1 and 2 reached '+neg(far[0])+', chips 3 and 4 reached '+neg(far[1])+'.')};
 const step=()=>{const s=ready(p);if(!s.length)return false;const k=s[Math.floor(rnd()*s.length)];fire(p,k,some(rnd,p[k],4));moves++;
  for(const [k,v] of Object.entries(p))for(const x of v)if(x<=4){const i=x<=2?0:1;far[i]=Math.max(far[i],+k)}return true};
 const fresh=()=>{p={0:row(12)};far=[0,0];moves=0;out&&show()};fresh();const r=t.row();
 t.button('Next move',()=>{step();show()},r);t.button('Finish',()=>{while(step());show()},r);t.button('New game',fresh,r);out=t.say();show();
});
const W0={'-1':[2,5],0:[1,3,4,7],1:[6,8]},plan=[0,-1,1,0];
scene('sweep','Two sweeps for eight chips',6,(i,g)=>{
 const p=clone(W0),n=i<3?i:i===3?2:i-1;for(let j=0;j<Math.min(n,4);j++)fire(p,plan[j],p[plan[j]]);
 const hot=[0,-1,null,1,0,null,null][i];
 street(g,p,{hot:hot??undefined,w:58});
 return ['The waiting picture: four chips at 0 and two at each neighbour. Sweep 0 starts at site 0, where 1 and 3 will go left.','At site −1 the broom meets 2 and 5. The smallest two of 1, 2, 3, 5 go on.','Sweep 0 is over. Chips 1 and 2 have reached site −2 for good.',
  'Sweep 1 starts at site 1. Its two smallest chips will go left.','At site 0 the smallest two go left again.','Sweep 1 has put 3 and 4 on site −1. The left half is sorted.','The right half has sorted itself as well: 5 and 6 at site 1, 7 and 8 at site 2.'][i];
});
{ // ---- second pass ----
const key=p=>Object.keys(p).map(Number).filter(k=>p[k].length).sort((a,b)=>a-b).map(k=>k+':'+p[k].slice().sort((a,b)=>a-b).join('.')).join('|');
const allEnds=n=>{const seen=new Set(),ends=[],go=p=>{const s=key(p);if(seen.has(s))return;seen.add(s);const L=ready(p);if(!L.length){ends.push(p);return}for(const k of L){const a=p[k],N=a.length;for(let i=0;i<N;i++)for(let j=i+1;j<N;j++)for(let l=j+1;l<N;l++)for(let h=l+1;h<N;h++){const q=clone(p);fire(q,k,[a[i],a[j],a[l],a[h]]);go(q)}}};go({0:row(n)});return ends},store={};
const isSorted=p=>{const L=Object.keys(p).map(Number).sort((a,b)=>a-b).map(k=>p[k]).filter(a=>a.length);return L.every((a,i)=>!i||Math.max(...L[i-1])<Math.min(...a))};
widget('endings','Every possible ending',t=>{
 const c=t.canvas(140);let n=6,i=0,out;const go=()=>{const E=store[n]??=allEnds(n).sort((a,b)=>isSorted(b)-isSorted(a));i=(i+E.length)%E.length;const p=E[i],g=c.clear();g.line(14,112,306,112,'line',2);for(let k=-2;k<=2;k++){(p[k]||[]).slice().sort((a,b)=>a-b).forEach((v,j)=>g.node(160+k*58,99-j*24,v,hue(v),11));g.text(160+k*58,126,neg(k),'muted',12)}g.text(160,14,isSorted(p)?'in order':'not in order',isSorted(p)?'teal':'red',15,'middle',700);const o=E.filter(isSorted).length;out('Ending '+(i+1)+' of '+E.length+' for '+n+' chips. The computer tried every move in every game. '+(E.length===1?'All games end like this.':'Of these endings, '+o+(o===1?' is':' are')+' in order.'))};
 t.slider('Chips',4,8,n,v=>{n=v;i=0;go()});t.button('Next ending',()=>{i++;go()},t.row());out=t.say();go();
});
widget('wave','Two more bundles start a wave',t=>{
 const c=t.canvas(160);let m=2,q,i=0,out;const fresh=()=>{q={0:2};for(let k=1;k<=m;k++)q[k]=q[-k]=1;i=0};const go=()=>{const g=c.clear(),B=m+1,w=Math.min(42,300/(2*B+1));g.line(8,126,312,126,'line',2);let hot=0;for(let k=-B;k<=B;k++){const v=q[k]||0;if(v>1)hot++;for(let j=0;j<v;j++)g.rect(160+k*w-w*.34,112-j*26,w*.68,20,v>1?'purple':'teal','none',4);g.text(160+k*w,142,neg(k),'muted',12)}out(hot?(i?'After '+i+(i===1?' round. ':' rounds. '):'Two new bundles lie at 0. ')+'The purple sites hold two bundles and fire next.':'Quiet after '+i+' rounds. One bundle on every site from −'+B+' to '+B+', but none at 0. The picture has grown by one site on each side.')};
 t.slider('m',1,5,m,v=>{m=v;fresh();go()});const r=t.row();t.button('Fire all purple sites',()=>{const L=Object.keys(q).map(Number).filter(k=>q[k]>1);if(L.length){L.forEach(k=>{q[k]-=2;q[k-1]=(q[k-1]||0)+1;q[k+1]=(q[k+1]||0)+1});i++}go()},r);t.button('Start again',()=>{fresh();go()},r);out=t.say();fresh();go();
});
widget('stairs','Moves at one site make a staircase',t=>{
 const c=t.canvas(186);let m=4,k=0,out;const go=()=>{k=Math.min(k,m);const g=c.clear(),r=m-k,s=Math.min(26,150/m);for(let a=1;a<=r;a++)for(let b=0;b<a;b++)g.rect(14+b*s,166-(r-a+1)*s,s-2,s-2,['teal','mint','purple','lilac','gold','sand'][a-1],'none',2);const T=j=>(m-j)*(m-j+1)/2,w=Math.min(26,130/(m+1));for(let j=0;j<=m;j++){const h=Math.max(1,T(j)*110/T(0));g.rect(176+j*w,150-h,w-3,h,j===k?'gold':'mist','none',1);g.text(176+j*w+w/2-1,162,j,j===k?'gold':'muted',11)}g.text(176+(m+1)*w/2,178,'site k','muted',11);out('m = '+m+', site '+k+': '+(r?Array.from({length:r},(_,i)=>i+1).join(' + ')+' = '+T(k):'0')+(T(k)===1?' move.':' moves.')+' All sites together: '+Array.from({length:m},(_,i)=>(i+1)**2).join(' + ')+' = '+m*(m+1)*(2*m+1)/6+'.')};
 t.slider('m',2,6,m,v=>{m=v;go()});t.slider('Site k',0,6,k,v=>{k=v;go()});out=t.say();go();
});
widget('address','An address for each late move',t=>{
 const c=t.canvas(196);let m=4,x=1,y=1,out;const go=()=>{x=Math.min(x,m-1);y=Math.min(y,m-1);const g=c.clear(),P=(a,b)=>[160+(a-b)*Math.min(36,130/m),170-(a+b)*Math.min(24,150/(2*m-1))];for(let a=0;a<m;a++)for(let b=0;b<m;b++)[[a+1,b],[a,b+1]].forEach(([u,v])=>{if(u<m&&v<m)g.line(...P(a,b),...P(u,v),'line',1.5)});for(let a=0;a<m;a++)for(let b=0;b<m;b++){const me=a===x&&b===y,bef=a>=x&&b>=y,aft=a<=x&&b<=y;g.circle(...P(a,b),me?12:9,me?'gold':bef?'purple':aft?'teal':'mist',me?'none':'line',1);if(me)g.text(...P(a,b),neg(x-y),'white',12)}const l=Math.min(x,y);out('Move ('+x+', '+y+') is at site '+neg(x-y)+', and '+l+(l===1?' more move follows':' more moves follow')+' there. Purple moves must come before it, green ones after it. Grey ones may come before or after.')};
 t.slider('m',2,6,m,v=>{m=v;go()});t.slider('x',0,5,x,v=>{x=v;go()});t.slider('y',0,5,y,v=>{y=v;go()});out=t.say();go();
});
steps('back','Count backwards at site 0',['The end of the game. Site 0 is empty.','Go back before its last move: this move sent two bundles away, so two were here.','Two is just enough for a move.','If a neighbour were still to move, its bundle would be missing now. One bundle cannot fire. So the last move at site 0 comes after all moves of its neighbours.'],(i,g)=>{
 g.line(30,130,290,130,'line',2);[-1,0,1].forEach(k=>g.text(160+k*90,146,neg(k),'muted',13));const n=[0,2,2,1][i];for(let j=0;j<n;j++)g.rect(138,102-j*32,44,26,'teal','none',5);if(i===1){g.arrow(134,115,84,115,'gold',2.5);g.arrow(186,83,236,83,'gold',2.5)}if(i===2)g.text(160,44,'exactly 2','teal',14,'middle',700);if(i===3){g.rect(138,70,44,26,'white','red',5);g.text(160,83,'?','red',14);g.text(160,44,'only 1: no move','red',14,'middle',700)}
},160);
widget('tidy','Tidy up a whole game',t=>{
 const c=t.canvas(170);const m=4,f=k=>{const a=m-Math.abs(k);return a*(a+1)/2};let sd=7,L,sw,out;const fresh=()=>{const rnd=dice(sd),q={0:2*m},s={};L=[];sw=0;for(;;){const A=Object.keys(q).map(Number).filter(k=>q[k]>1);if(!A.length)break;const k=A[Math.floor(rnd()*A.length)];q[k]-=2;q[k-1]=(q[k-1]||0)+1;q[k+1]=(q[k+1]||0)+1;s[k]=(s[k]||0)+1;L.push({k,late:f(k)-s[k]<m-Math.abs(k)})}};const mixed=()=>L.some((e,j)=>e.late&&L[j+1]&&!L[j+1].late);const next=()=>{const i=L.findIndex((e,j)=>e.late&&L[j+1]&&!L[j+1].late);if(i<0)return false;[L[i],L[i+1]]=[L[i+1],L[i]];sw++;return true};const go=()=>{const g=c.clear(),w=286/L.length,i=L.findIndex((e,j)=>e.late&&L[j+1]&&!L[j+1].late);L.forEach((e,j)=>{g.rect(24+j*w,86-e.k*18-8,w-1.5,16,e.late?'teal':'sand',j===i||j===i+1?'gold':'none',2);});for(let k=-3;k<=3;k++)g.text(12,86-k*18,neg(k),'muted',11);g.text(24,160,'time →','muted',11.5,'start');g.text(24,12,'green: the 16 diamond moves','teal',11.5,'start');out(i<0?'Tidy after '+sw+(sw===1?' exchange':' exchanges')+'. The first '+(L.length-m*m)+' moves are ordinary, then comes the diamond.':'The two framed moves are at the sites '+neg(L[i].k)+' and '+neg(L[i+1].k)+'. These are not neighbours, so we may exchange them.')};
 const r=t.row();t.button('Exchange',()=>{next();go()},r);t.button('Tidy up',()=>{while(next());go()},r);t.button('Another game',()=>{do{sd+=3;fresh()}while(!mixed()&&sd<9e4);go()},r);out=t.say();fresh();while(!mixed()&&sd<9e4){sd+=3;fresh()}go();
});
widget('smaller','Who can cross the fence?',t=>{
 const c=t.canvas(150);let r=2,g0=2,out;const go=()=>{const g=c.clear(),need=r,n=4*r,s=Math.min(26,290/n);for(let v=1;v<=n;v++){const G=Math.ceil(v/r),x=160+(v-(n+1)/2)*s;g.rect(x-s/2+1,40,s-2,26,G===g0?'purple':G<g0?'mist':'sand','none',3);g.text(x,53,v,G===g0?'white':'ink',Math.min(12,s*.6))}g.text(160,22,'group '+g0,'purple',14,'middle',700);g.text(160,88,'grey: already kept further left','muted',12);g.text(160,112,'smaller companions here: at most '+(r-1),'ink',13);g.text(160,134,'needed to step right: '+need,'red',13);out('r = '+r+'. Group '+g0+' is '+((g0-1)*r+1)+(r>1?' to '+g0*r:'')+'. At site '+(g0-1)+' only its own group can be smaller: at most '+(r-1)+(r===2?' chip':' chips')+'. A step right needs '+r+'. So nobody from this group crosses.')};
 t.slider('r',1,4,r,v=>{r=v;go()});t.slider('Group',1,4,g0,v=>{g0=v;go()});out=t.say();go();
});
widget('whole','Sweep a whole diamond',t=>{
 const c=t.canvas(176);let m=3,sd=4,i=0,plan,start,out;const pal=['teal','purple','gold','blue'];const fresh=()=>{plan=[];for(let s=0;s<m;s++)for(let k=s;k>s-m;k--)plan.push([s,k]);const f=k=>{const a=m-Math.abs(k);return a*(a+1)/2},rnd=dice(sd),p={0:row(4*m)},seen={},M=[];let A;while((A=ready(p)).length){const k=A[Math.floor(rnd()*A.length)];const ch=some(rnd,p[k],4);seen[k]=(seen[k]||0)+1;if(f(k)-seen[k]>=m-Math.abs(k))M.push([k,ch]);fire(p,k,ch)}start={0:row(4*m)};M.forEach(([k,ch])=>fire(start,k,ch));i=0};const go=()=>{const p=clone(start);plan.slice(0,i).forEach(([,k])=>fire(p,k,p[k]));const g=c.clear(),w=300/(2*m+1),h=plan[i];g.line(8,138,312,138,'line',2);for(let k=-m;k<=m;k++){if(h&&h[1]===k)g.rect(160+k*w-w/2+1,38,w-2,98,'lilac','none',5);(p[k]||[]).slice().sort((a,b)=>a-b).forEach((v,j)=>{const G=Math.ceil(v/2);g.node(160+k*w,125-j*24,v,G<=m?pal[G-1]:'line',Math.min(11,w*.42))});g.text(160+k*w,152,neg(k),'muted',12)}g.text(160,18,h?'sweep '+h[0]:'finished','ink',14,'middle',700);const d=Math.floor(i/m);out(!h?'All '+2*m+' groups are in order after '+m*m+' diamond moves.':i%m?'Sweep '+h[0]+' has reached site '+neg(h[1])+'.':d?'Sweep '+(d-1)+' has put group '+d+' (chips '+(2*d-1)+' and '+2*d+') on site −'+(m-d+1)+'.':'The waiting picture of a random game: four chips at 0, two on each site beside it.')};
 t.slider('m',2,4,m,v=>{m=v;fresh();go()});const r=t.row();t.button('Next move',()=>{i=Math.min(m*m,i+1);go()},r);t.button('Next sweep',()=>{i=Math.min(m*m,(Math.floor(i/m)+1)*m);go()},r);t.button('New game',()=>{sd+=3;fresh();go()},r);out=t.say();fresh();go();
});
const gen=(p,need,left,right,rnd)=>{const L=Object.keys(p).map(Number).filter(k=>need(k)&&p[k].length>=need(k));if(!L.length)return null;const k=L[Math.floor(rnd()*L.length)],ch=some(rnd,p[k],need(k)).sort((a,b)=>a-b),a=ch.slice(0,left(k)),b=ch.slice(ch.length-right(k));p[k]=p[k].filter(v=>!a.includes(v)&&!b.includes(v));(p[k-1]||=[]).push(...a);(p[k+1]||=[]).push(...b);return k};
widget('waiting','A waiting room at site 0',t=>{
 const c=t.canvas(186);let s=2,n=6,p,mv,rnd=dice(6),out;const fresh=()=>{p={0:row(n)};mv=0};const step=()=>{const k=gen(p,k=>k?2:s+2,()=>1,()=>1,rnd);if(k===null)return false;mv++;return true};const go=()=>{const g=c.clear();g.rect(160-22,166-s*19-3,44,s*19+4,'sand','none',5);g.line(8,168,312,168,'line',2);for(let k=-4;k<=4;k++){(p[k]||[]).slice().sort((a,b)=>a-b).forEach((v,j)=>g.node(160+k*34,157-j*19,v,'teal',9));g.text(160+k*34,180,neg(k),'muted',11)}const done=!Object.keys(p).some(k=>p[k].length>=(+k?2:s+2)),par=(n-s)%2===0&&n>=s;out('s = '+s+': site 0 fires with '+(s+2)+' chips and keeps '+s+'. '+(done?'Finished after '+mv+' moves: '+(isSorted(p)?'in order.':'not in order.'):mv+' moves so far.')+' '+(par?n+' and '+s+' are both '+(n%2?'odd':'even')+', so it must sort.':n<s?'Too few chips to start.':'One is odd and one is even, so it can go wrong.'))};
 t.slider('Kept chips s',1,4,s,v=>{s=v;fresh();go()});t.slider('Chips',3,8,n,v=>{n=v;fresh();go()});const r=t.row();t.button('Random move',()=>{step();go()},r);t.button('Finish',()=>{if(!step())fresh();while(step());go()},r);t.button('Start again',()=>{fresh();go()},r);out=t.say();fresh();go();
});
widget('roads','Roads of different width',t=>{
 const c=t.canvas(186);let T=2,p,mv,rnd=dice(5),out;const W2=k=>k>T?0:2**(T-k),L=k=>Math.abs(k)>T?0:k>0?W2(k-1):W2(-k),Rr=k=>Math.abs(k)>T?0:k>=0?W2(k):W2(-k-1),need=k=>L(k)+Rr(k);const fresh=()=>{p={0:row(2**(T+2))};mv=0};const step=()=>{const k=gen(p,need,L,Rr,rnd);if(k===null)return false;mv++;return true};const go=()=>{const g=c.clear(),B=T+1,w=290/(2*B),n=2**(T+2);for(let k=0;k<=T;k++)for(const s of [-1,1])for(let j=0;j<W2(k);j++)g.line(160+s*k*w,160+(j-(W2(k)-1)/2)*3,160+s*(k+1)*w,160+(j-(W2(k)-1)/2)*3,'line',1.4);for(let k=-B;k<=B;k++){(p[k]||[]).slice().sort((a,b)=>a-b).forEach((v,j)=>{const col=Math.floor(j/8),cols=Math.ceil(p[k].length/8);g.node(160+k*w+(col-(cols-1)/2)*15,136-(j%8)*17,v,v<=n/2?'teal':'gold',7.5)});g.circle(160+k*w,160,8,'white','muted',1);g.text(160+k*w,160.5,neg(k),'ink',10)}const more=Object.keys(p).some(k=>need(+k)&&p[k].length>=need(+k));out('t = '+T+', '+n+' chips. '+(mv?mv+(mv===1?' move. ':' moves. '):'')+(more?'A firing site sends one chip along every road. Site 0 needs '+need(0)+', site 1 needs '+need(1)+'.':'The game is over, and the chips are '+(isSorted(p)?'in order.':'not in order.')))};
 t.slider('t',1,3,T,v=>{T=v;fresh();go()});const r=t.row();t.button('Random move',()=>{step();go()},r);t.button('Finish',()=>{while(step());go()},r);t.button('Start again',()=>{fresh();go()},r);out=t.say();fresh();go();
});
widget('balance','A sum that never changes',t=>{
 const c=t.canvas(160);let n=2,p,mv,rnd=dice(3),out;const fresh=()=>{p={'-1':Array.from({length:n},(_,i)=>i-n),0:row(n+1)};mv=0};const step=()=>{const k=gen(p,()=>2,()=>1,()=>1,rnd);if(k===null)return false;mv++;return true};const go=()=>{const g=c.clear(),w=300/(2*n+3);g.line(8,130,312,130,'line',2);for(let k=-n-1;k<=n+1;k++){const x=160+k*w;(p[k]||[]).slice().sort((a,b)=>a-b).forEach((v,j)=>g.node(x,118-j*23,neg(v),v<0?'teal':'gold',Math.min(11,w*.45)));g.text(x,145,neg(k),'muted',11)}const S=Object.entries(p).reduce((s,[k,a])=>s+k*a.length,0),more=Object.values(p).some(a=>a.length>1);out('Sum of all positions: '+neg(S)+' after '+mv+(mv===1?' move':' moves')+'. '+(more?'It stays at −'+n+'.':'Finished: chip '+(n+1)+' is at site '+n+', chip 1 at site 0, chip −1 at site −2. Every chip k is at site k − 1.'))};
 t.slider('n',1,4,n,v=>{n=v;fresh();go()});const r=t.row();t.button('Random move',()=>{step();go()},r);t.button('Finish',()=>{while(step());go()},r);t.button('Start again',()=>{fresh();go()},r);out=t.say();fresh();go();
});
widget('strip','A mirror line and a strip',t=>{
 const c=t.canvas(210);let k=0,d=0,out;const ok=()=>k===0?d===0:d>=-k&&d<k;const go=()=>{const g=c.clear(),s=17,P=(a,b)=>[160+a*s,105-b*s];if(k){const q=[[-5,-5-k],[5,5-k],[5,5+k-1],[-5,-5+k-1]];g.poly(q.map(z=>P(...z)),'none',1,'mint')}for(let a=-5;a<=5;a++)for(let b=-5;b<=5;b++)g.circle(...P(a,b),1.3,'line');g.line(...P(-5.5,-5.5),...P(5.5,5.5),'purple',2);const pts=[];const s0=k?-k:0;for(let e=k%2?-1:0;;e+=2){pts.push(e);if(e===d)break}pts.forEach((e,i)=>{const z=[-e/2,e/2];if(i)g.arrow(...P(-pts[i-1]/2,pts[i-1]/2),...P(...z),'gold',2);g.circle(...P(...z),i===pts.length-1?6:3,'teal')});g.text(300,12,'x₁ = x₂','purple',12,'end');g.text(312,118,'x₁','muted',12,'end');g.text(152,8,'x₂','muted',12,'end');g.line(160,2,160,202,'line',1);g.line(54,105,306,105,'line',1);out('Two chips, difference x₂ − x₁ = '+neg(d)+'. '+(k?'Strip: −'+k+' ≤ x₂ − x₁ < '+k+'. ':'Only points on the mirror line may move. ')+(ok()?'The point may take one step (−1, +1).':'The point has left, and the game is over.'))};
 t.slider('Width k (0: our game)',0,5,k,v=>{k=v;d=k%2?-1:0;go()});const r=t.row();t.button('Step',()=>{if(ok())d+=2;go()},r);t.button('Start again',()=>{d=k%2?-1:0;go()},r);out=t.say();go();
});
}
lesson({scene:'sweep',frames:[0,1,2,5],question:'What does one sweep leave at the far left?',options:['The smallest chips that it met','The chips it met first','Two random chips'],correct:0,link:'At every stop it keeps only the smallest two.',next:['play','diamond','fence']});
})();
