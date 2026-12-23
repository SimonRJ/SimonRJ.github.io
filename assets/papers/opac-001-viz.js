// Pictures for the OPAC-001 explanation. The circles and roads are output of the Lean functions
// OPAC.Port.Direct.turn5, turn7 and OPAC.Port.labelledMatch.
(()=>{
'use strict';
const {steps,widget,lesson}=W;
const N9='9>711 81>6111 72>81 711>4311 63>51111 621>3222 6111>32211 54>63 531>411111 522>9 5211>531 51111>222111 441>321111 432>522 4311>432 4221>3111111 42111>72 411111>21111111 333>441 3321>4221 33111>3321 3222>333 32211>42111 321111>621 3111111>111111111 22221>54 222111>22221 2211111>5211 21111111>2211111 111111111>33111';
const N4='4>211 31>1111 22>31 211>22 1111>4',N5='5>2111 41>11111 32>41 311>32 221>311 2111>221 11111>5';
const read=s=>Object.fromEntries(s.split(' ').map(x=>x.split('>')));
const MAP={9:[5,read(N9)],4:[5,read(N4)],5:[7,read(N5)]};
const rows=s=>[...s].map(Number),plus=s=>[...s].join(' + '),rank=s=>+s[0]-s.length,mod=(a,p)=>(a%p+p)%p,neg=v=>String(v).replace('-','−');
const HOUR=['gold','teal','blue','purple','red','teal','blue'];
function boxes(g,cx,cy,s,size,fill='mint',edge='teal'){const r=rows(s),x=cx-r[0]*size/2,y=cy-r.length*size/2;r.forEach((n,i)=>{for(let c=0;c<n;c++)g.rect(x+c*size,y+i*size,size-.8,size-.8,fill,edge,1)})}
function place(cx,cy,R,k,p,s,size){const a=k*2*Math.PI/p,w=+s[0]*size/2,h=s.length*size/2,d=R+13+Math.abs(Math.sin(a))*w+Math.abs(Math.cos(a))*h;return [cx+d*Math.sin(a),cy-d*Math.cos(a)]}
const on=(cx,cy,R,k,p)=>[cx+R*Math.sin(k*2*Math.PI/p),cy-R*Math.cos(k*2*Math.PI/p)];
function arc(g,cx,cy,R,k,p,c,w=2.5,back){const n=14,pts=[];for(let i=0;i<=n;i++)pts.push(on(cx,cy,R,k+.12+.72*i/n,p));if(back)pts.reverse();g.path('M'+pts.map(q=>q.map(v=>v.toFixed(1)).join(' ')).join('L'),c,w);const [u,v]=[pts[n-1],pts[n]],a=Math.atan2(v[1]-u[1],v[0]-u[0]);for(const b of [a+.5,a-.5])g.line(...v,v[0]-7*Math.cos(b),v[1]-7*Math.sin(b),c,w)}
function ring(g,cx,cy,R,cyc,size,o={}){const p=cyc.length;g.circle(cx,cy,R,'none','line',1.5);cyc.forEach((s,k)=>{if(o.show&&!o.show(k))return;const [x,y]=place(cx,cy,R,k,p,s,size);boxes(g,x,y,s,size,o.fill?.(k)||'mint',o.edge?.(k)||'teal');const q=on(cx,cy,R-15,k,p);g.text(...q,k,'muted',11);g.circle(...on(cx,cy,R,k,p),3,'ink')});(o.arcs||[...cyc.keys()].map(k=>[k,'gold'])).forEach(([k,c,b])=>arc(g,cx,cy,R,k,p,c,2.5,b))}
widget('clock','Find the circle of a partition',t=>{
 const c=t.canvas(250);let n='9',s='72',sel,say;
 const go=()=>{const g=c.clear(),[p,m]=MAP[n],cyc=[];let x=s;do{cyc.push(x);x=m[x]}while(x!==s);const by=[];cyc.forEach(y=>by[mod(rank(y),p)]=y);
  ring(g,160,125,56,by,n==='9'?6.4:9,{fill:k=>by[k]===s?'sand':'mint',edge:k=>by[k]===s?'gold':'teal'});g.text(160,118,p+' hours','muted',12);g.text(160,134,cyc.length+' steps','muted',12);
  say(cyc.concat(s).map(plus).join(' → ')+'. The ranks are '+cyc.map(y=>neg(rank(y))).join(', ')+'.')};
 const fill=()=>{sel.replaceChildren();Object.keys(MAP[n][1]).forEach(k=>sel.add(new Option(plus(k),k)));sel.value=s};
 t.pick('Number',[['9','9 (five hours)'],['4','4 (five hours)'],['5','5 (seven hours)']],v=>{n=v;s={9:'72',4:'4',5:'5'}[v];fill();go()}).value=n;
 sel=t.pick('Start at',Object.keys(MAP[9][1]).map(k=>[k,plus(k)]),v=>{s=v;go()});sel.value=s;
 const r=t.row();t.button('One step',()=>{s=MAP[n][1][s];sel.value=s;go()},r);t.button('Mirror image',()=>{const q=rows(s);s=Array.from({length:q[0]},(_,i)=>q.filter(v=>v>i).length).join('');sel.value=s;go()},r);
 say=t.say();go();
});
const P=[[30,60],[82,60],[134,60],[186,60],[238,60],[290,60]];
steps('walk','Walk until you are back',['Two objects in gold belong to E. The four in grey are helpers. Each has a plus or a minus sign.','Start on the left. The first match (solid) leads from plus to minus. This is a helper, so we go on.','The second match (dashed) only joins helpers. It leads to a plus.','Solid, dashed, solid: at last we are in E again. Stop. Plus on the left is now matched with minus on the right.','The other way round, the same walk leads back. So the match works in both directions.'],(i,g)=>{
 const n=i===0?0:i===1?1:i===2?2:5;for(let j=0;j<5;j++){const a=P[j],b=P[j+1],hot=j<n;if(i===4)g.arrow(...b,...a,j%2?'blue':'red',2.5,15);else if(hot)g.path('M'+(a[0]+14)+' 60L'+(b[0]-14)+' 60',j%2?'blue':'red',3,'none',j%2);else g.line(a[0]+14,60,b[0]-14,60,'mist',2)}
 P.forEach((q,j)=>g.node(...q,j%2?'−':'+',j%5?'mist':'gold',13,j%5?'ink':'white',j%5?'line':'none'));g.text(30,92,'in E','gold',12);g.text(290,92,'in E','gold',12);g.text(160,92,'helpers','muted',12);g.text(160,24,i<3?['','step 1','step 2'][i]:i===3?'5 steps: an odd number':'and back','ink',13);
},112);
const A=['72','51111','4311','4221','333','2211111'],B=['81','5211','432','441','222111','3111111'];
const WIRE=[[[0,2],[1,3],[0,0],[2,2],[1,1]],[[4,0],[5,3],[1,0],[0,4],[1,2]],[[2,1],[3,2],[2,0],[3,4],[3,1]],[[5,1],[4,3],[4,1],[4,2],[4,4]],[[2,3],[0,3],[3,0],[1,4],[2,4]],[[5,2],[3,3],[5,4],[0,1],[5,0]]];
const PAIR={0:0,1:4,2:2,3:5},ry=r=>30+35*r,tk=(side,r,i)=>[side?226:94,ry(r)+(i-2)*5.6];
const road=(g,a,b,c,w)=>{const m=(a[0]+b[0])/2;g.path('M'+a+'C'+[m,a[1],m,b[1],...b].join(' '),c,w)};
function sides(g,dimL,dimR){g.text(48,8,'hour 0','muted',11);g.text(272,8,'hour 1','muted',11);A.forEach((s,r)=>{boxes(g,48,ry(r),s,4.4,dimL?.(r)?'none':'mint',dimL?.(r)?'line':'teal');boxes(g,272,ry(r),B[r],4.4,dimR?.(r)?'none':'mint',dimR?.(r)?'line':'teal');for(let i=0;i<5;i++){g.circle(...tk(0,r,i),2,i?'ink':'gold');g.circle(...tk(1,r,i),2,'ink')}})}
widget('wires','The 30 ticket roads',t=>{
 const c=t.canvas(236);let r=0,i=0,say;const go=()=>{const g=c.clear();WIRE.forEach((w,a)=>w.forEach((b,j)=>{if(a!==r)road(g,tk(0,a,j),tk(1,...b),'mist',1.2)}));WIRE[r].forEach((b,j)=>road(g,tk(0,r,j),tk(1,...b),j===i?'gold':'teal',j===i?3:1.6));sides(g);const b=WIRE[r][i];say('Ticket '+i+' of '+plus(A[r])+' leads to ticket '+b[1]+' of '+plus(B[b[0]])+'.')};
 t.pick('Partition',A.map((s,k)=>[k,plus(s)]),v=>{r=+v;go()});t.slider('Ticket',0,4,0,v=>{i=v;go()});say=t.say();go();
});
steps('rounds','Offers in two rounds',['Round 1. Ticket 0 of each partition on the left makes an offer.','4 + 3 + 2 has two offers, on tickets 1 and 3. It accepts ticket 1. The last one on the right also has two. Four pairs are formed and two offers are refused.','Round 2 for 3 + 3 + 3. Its road ends at 4 + 3 + 2 on ticket 3. Jump to ticket 3 of the partner 4 + 3 + 1 + 1. From there the road leads to 4 + 4 + 1, which is still free.','For 2 + 2 + 1 + 1 + 1 + 1 + 1 a longer walk with four bridges ends at 5 + 2 + 1 + 1. Now everyone has a partner.'],(i,g)=>{
 const left=r=>i>1&&r in PAIR&&!(i===2&&r===2),right=r=>i>1&&Object.values(PAIR).includes(r)&&!(i===2&&r===2);
 if(i<2)WIRE.forEach((w,r)=>{const ok=PAIR[r]===w[0][0];road(g,tk(0,r,0),tk(1,...w[0]),i?ok?'teal':'red':'gold',3)});
 if(i===2){road(g,tk(0,4,0),tk(1,2,3),'gold',3);road(g,tk(1,2,3),tk(0,2,3),'purple',3);road(g,tk(0,2,3),tk(1,3,4),'gold',3)}
 if(i===3)Object.entries({...PAIR,4:3,5:1}).forEach(([a,b])=>road(g,[94,ry(+a)],[226,ry(b)],+a>3?'gold':'teal',3));
 sides(g,left,right);
},236);
const C=['72','81','6111','32211','42111'];
steps('mirror','Build one circle',['Start with the seed 7 + 2 at hour 0. The partner rules g₀ and g₁ lead to hours 1 and 2.','The mirror image of the seed is 2 + 2 + 1 + 1 + 1 + 1 + 1, also at hour 0. From there g₀ and g₁ lead on in the same way. Flip these results: they belong to hours 4 and 3.','Together we have one partition for every hour. Now f simply goes round.'],(i,g)=>{
 ring(g,160,122,58,C,7,{show:k=>i>0||k<3,fill:k=>k>2?'sand':'mint',edge:k=>k>2?'gold':'teal',arcs:i===2?[0,1,2,3,4].map(k=>[k,'purple']):i===1?[[0,'teal'],[1,'teal'],[4,'gold',1],[3,'gold',1]]:[[0,'teal'],[1,'teal']]});
 if(i===1)g.line(160,58,160,236,'muted',1.5,true);
},244);
widget('strip','Move strips round the corner',t=>{
 const c=t.canvas(196);let p=5,s=8,a=4,A1,say;
 const block=(a,b)=>{const L=a+b+1,side=Math.floor(L/(2*p))*p;if(a<side)return Math.floor(a/p)*p;if(b<side)return L-(Math.floor(b/p)+1)*p;if(L%2&&L-2*side>=p&&Math.abs(a-b)<p)return (L-p)/2;return null};
 const hook=(g,x,a,b,n,far)=>{const z=Math.min(9.4,148/(s+1));g.rect(x,22,z-1,z-1,'ink','none',1);for(let k=1;k<=a;k++)g.rect(x+k*z,22,z-1,z-1,k>far?'gold':'mint',k>far?'gold':'teal',1);for(let k=1;k<=b;k++)g.rect(x,22+k*z,z-1,z-1,k>n?'gold':'mint',k>n?'gold':'teal',1)};
 const go=()=>{const g=c.clear(),b=s-a,m=block(a,b);if(m===null){hook(g,90,a,b,99,99);say('The arm has '+a+' and the leg '+b+' boxes. No block of '+p+' fits here in a way that the mirror respects. This partition uses the ticket walk.');return}
  const a2=m+(a-m+(p+1)/2)%p,b2=s-a2,k=Math.abs(a2-a);hook(g,8,a,b,a2>a?b2:99,a2<a?a2:99);hook(g,176,a2,b2,a2<a?b:99,a2>a?a:99);g.arrow(128,110,164,110,'ink',2);say('Block '+m+' to '+(m+p-1)+'. The arm goes from '+a+' to '+a2+' and the leg from '+b+' to '+b2+', so '+k+' boxes move. The rank goes from '+neg(a-b)+' to '+neg(a2-b2)+': on the clock, from hour '+mod(a-b,p)+' to hour '+mod(a2-b2,p)+'.')};
 const sums={5:[3,8,13],7:[4,11,18]};let ns;
 const sizes=()=>{ns.replaceChildren();sums[p].forEach(v=>ns.add(new Option(v+1,v)));ns.value=s;A1.max=s;A1.set(a)};
 t.pick('Clock',[[5,'5 hours'],[7,'7 hours']],v=>{p=+v;s=sums[p][p===7?2:1];a=p===7?3:s>>1;sizes();go()});
 ns=t.pick('Boxes in the hook',[],v=>{s=+v;a=s>>1;sizes();go()});
 A1=t.slider('Arm',0,s,a,v=>{a=v;go()});say=t.say();sizes();go();
});
steps('compare','Three rules at a glance',['The ticket walk works for every size and proves that the piles are equal. A single answer can need a long walk.','The rim rule is fast even in bad cases. It uses that the piles are equal.','The strip move shifts only a few strips. It covers almost all large partitions, and the ticket walk does the rest.'],(i,g)=>{
 const R=[['ticket walk',1,1,0],['rim rule',1,0,1],['strip move',0,1,1]];['for all','no counts','quick'].forEach((s,j)=>g.text(146+66*j,16,s,'muted',11));
 R.forEach(([n,...v],r)=>{const y=34+r*32;g.rect(6,y,308,27,r===i?'sand':'none',r===i?'gold':'line');g.text(14,y+14,n,'ink',12.5,'start',r===i?700:400);v.forEach((q,j)=>g.text(146+66*j,y+14,q?'✓':'–',q?'teal':'red',15))});
},136);
lesson({scene:'mirror',frames:[0,1,1,2],steps:['Rank = biggest part minus number of parts. Put it on a clock with five hours. The partition 7 + 2 has rank 5, so it stands at hour 0.','The partner rules lead forward to hours 1 and 2.','Flipping the picture changes the sign of the rank. This gives hours 4 and 3.','One partition for each hour: a complete circle.'],title:'One circle, half of it in the mirror',question:'What does the mirror do to hour 2 on a five-hour clock?',options:['It becomes hour 3','It becomes hour 4','It stays hour 2'],correct:0,link:'The rank changes sign, and −2 is the same hour as 3.',next:['clock','wires','strip']});
})();
