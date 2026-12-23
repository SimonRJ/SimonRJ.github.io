// Pictures for the OPAC-007 explanation. Every game is really played here.
(()=>{
'use strict';
const {scene,widget,lesson}=W;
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
lesson({scene:'sweep',frames:[0,1,2,5],question:'What does one sweep leave at the far left?',options:['The smallest chips that it met','The chips it met first','Two random chips'],correct:0,link:'At every stop it keeps only the smallest two.',next:['play','diamond','fence']});
})();
