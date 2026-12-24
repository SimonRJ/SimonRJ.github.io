// Pictures for the OPAC-006 explanation. Every game is really played here.
(()=>{
'use strict';
const {scene,widget,lesson}=W;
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
lesson({scene:'sweeps',frames:[0,2,4,16],question:'In each move, which chip does the broom carry on to the left?',options:['The smallest of the three','The middle one','The one that arrived last'],correct:0,link:'So small chips travel to the left end.',next:['play','crowd','score']});
})();
