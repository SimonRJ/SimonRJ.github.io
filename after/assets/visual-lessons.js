// A worked example before the paper. Every state also has a plain-text description.
window.visualLessons = (() => {
'use strict';
const ink='#152e48',sea='#007565',blue='#3748c3',red='#b33742',gold='#ffce70',mint='#c4efe1',ice='#e1e7f6',line='#adc0d0',white='#fff';
const lessons={};
let out;
const path=(d,c=ink,w=2,f='none',dash='')=>out+='<path d="'+d+'" fill="'+f+'" stroke="'+c+'" stroke-width="'+w+'" stroke-linejoin="round" stroke-linecap="round" stroke-dasharray="'+dash+'"/>';
const L=(x,y,u,v,c=line,w=2,dash)=>path('M'+x+' '+y+'L'+u+' '+v,c,w,'none',dash);
const dot=(x,y,r,c,edge='none')=>out+='<circle cx="'+x+'" cy="'+y+'" r="'+r+'" fill="'+c+'" stroke="'+edge+'" stroke-width="2"/>';
const rect=(x,y,w,h,c,r=7)=>out+='<rect x="'+x+'" y="'+y+'" width="'+w+'" height="'+h+'" rx="'+r+'" fill="'+c+'"/>';
const T=(x,y,t,c=ink,size=15)=>out+='<text x="'+x+'" y="'+y+'" text-anchor="middle" fill="'+c+'" font-size="'+size+'" font-weight="600">'+t+'</text>';
function tag(x,y,w,t,c=ink){rect(x-w/2,y-15,w,30,c,15);T(x,y+5,t,white,14)}
function node(x,y,t,c=ink,r=16){dot(x,y,r,c);T(x,y+5,t,[ink,sea,blue,red].includes(c)?white:ink)}
function arrow(x,y,u,v,c=sea){
 const a=Math.atan2(v-y,u-x);L(x,y,u,v,c,3);
 for(const b of [a-.6,a+.6])L(u,v,u-8*Math.cos(b),v-8*Math.sin(b),c,3)
}
function ring(n,r=81,x=180,y=108){return Array.from({length:n},(_,i)=>[x+r*Math.sin(2*Math.PI*i/n),y-r*Math.cos(2*Math.PI*i/n)])}
function group(id,x,y,draw){
 out+='<g data-piece="'+id+'" transform="translate('+x+' '+y+')">';draw();out+='</g>';
}
function lesson(id,title,steps,question,options,correct,link,next,draw){
 lessons[id]={title,steps,question,options,correct,link,next,art(i){out='';draw(i);return out}};
}
function chips(frames,labels){
 return i=>{
  L(23,177,337,177,ink);
  for(let k=-2;k<=2;k++){
   const x=180+k*68;L(x,171,x,183,ink);T(x,204,k);
   const stack=frames[i][k+2];
   [...stack].forEach((v,j)=>{
    const split=stack.length>=5;
    group(v,x+(split?(j%2?15:-15):0),151-(split?Math.floor(j/2):j)*30,()=>node(0,0,v,k<0?blue:k>0?sea:ink,14))
   });
  }
  T(180,23,labels[i])
 }
}
lesson('opac-006','Which chip stays behind?',[
 'Seven chips start at zero. Choose 1, 4 and 7. The smallest goes left, the largest goes right and the middle one stays.',
 'The first move leaves five chips at zero. Next choose 2, 4 and 6, then 3, 4 and 5.',
 'Each side now has three chips. Fire both sides. The centre will have three chips again. Imagine its last move.',
 'Fire 3, 4 and 5 together. Chip 4 stays at zero. Read the piles from left to right. No larger label sits to the left of a smaller one.'
],'Which chip finishes at zero?',['3','4','5'],1,'The theorem says every legal sequence sorts 4k + 3 chips. This is one route for k = 1.',['chips3','stage38','thm313'],
chips([['','','1234567','',''],['','1','23456','7',''],['','123','4','567',''],['1','23','4','56','7']],['Choose three','After one move','After three moves','No pile can fire']))
lesson('opac-007','How can eight chips sort themselves?',[
 'Choose four chips at a time. Send the two smaller labels one step left and the two larger ones one step right.',
 'Choose 1, 3, 6 and 8 first. The middle pile still has four, so it can fire again.',
 'Now fire both outside piles. The four middle labels meet again at zero. Which four will they be?',
 'Chips 3 and 4 come back from the left. Chips 5 and 6 come back from the right. One last move sorts them into pairs.'
],'Which chips return to zero?',['1, 2, 7, 8','3, 4, 5, 6'],1,'This example has five moves. The paper explains why changing the choices preserves the sorted ending.',['sandbox4','redges','endings'],
chips([['','','12345678','',''],['','13','2457','68',''],['','1234','','5678',''],['12','34','','56','78']],['Eight chips','Split one group of four','Two piles ready to fire','The final four pairs']))
lesson('opac-018','How big must the shadow be?',[
 'Imagine a crystal and its shadow. Compare that shadow with a slice through the crystal. The diamond shows a flat view of the slice in the paper’s example.',
 'The red dot is a projected corner. It lands outside the original diamond. From the centre, travel 1 unit left and half a unit down.',
 'The diamond includes points whose two travel distances add up to at most its scale. A scale of 1.25 still falls short.',
 'At 1.5 the edge reaches the dot exactly. The boundary counts. The full proof finds a scale below 2 that works for all projected corners together.'
],'Which scale first reaches the dot?',['1.25','1.5','2'],1,'In this view x = y. The horizontal distance combines the two half-steps in x and y. The vertical distance comes from z.',['gauge','orbit','angle'],i=>{
 const k=[1,1,1.25,1.5][i],r=62*k;
 path('M180 '+(109-r)+'l'+r+' '+r+' -'+r+' '+r+' -'+r+' -'+r+'Z',sea,2.5,mint);
 L(34,109,326,109);L(180,9,180,210);dot(180,109,4,ink);
 if(i){L(180,109,118,109,ink,2,'4 4');L(118,109,118,140,ink,2,'4 4');T(149,100,'1');T(139,135,'½');dot(118,140,7,red,white);T(83,165,'shadow',red)}
 tag(286,26,115,'Scale '+k)
})
lesson('opac-038','What counts as a negative entry?',[
 'With three objects there are three types of shuffle. Leave them alone, swap two or cycle all three. Each type gets one column.',
 'The sign row has one negative entry. A swap is odd. A three-cycle can be made with two swaps, so its sign is positive.',
 'A second row has a zero in the middle. Its only negative entry is on the right. First keep all three columns.',
 'Both rows score 1 out of 3. If we omit zeros, the second row scores 1 out of 2. The denominator changes even though the negative count stays fixed.'
],'Counting all columns, which row wins?',['Sign','Second','They tie'],2,'This tiny table illustrates the two scoring rules. The paper constructs much larger examples that beat the sign row under both rules.',['ctable','signrow','race'],i=>{
 ['Still','Swap','Cycle'].forEach((s,j)=>{
 const x=115+91*j;T(x,24,s);const p=ring(3,19,x,58);
 function send(a,b,off){
 const [u,v]=p[a],[r,t]=p[b],len=Math.hypot(r-u,t-v),dx=(r-u)/len,dy=(t-v)/len;
 arrow(u+dx*8-off*dy,v+dy*8+off*dx,r-dx*8-off*dy,t-dy*8+off*dx,ink)
 }
 if(j===1){send(0,1,5);send(1,0,5)}
 if(j===2){send(0,1,0);send(1,2,0);send(2,0,0)}
 p.forEach(([u,v],k)=>dot(u,v,6,[blue,sea,red][k]))
 });
 const data=[[1,-1,1],[2,0,-1]];
 data.slice(0,i).forEach((row,k)=>{T(38,110+k*46,k?'Second':'Sign',ink,14);row.forEach((v,j)=>{rect(77+j*91,85+k*46,76,39,v<0?red:v?ice:'#eaecec');T(115+j*91,110+k*46,v<0?'−1':v,v<0?white:ink,19)})});
 if(i===3)T(180,204,'All columns     1/3  =  1/3',sea,17)
})
function tiles(rows,cols,values,marked,i){
 const w=59,h=40,s=11;
 for(let y=0;y<rows;y++)for(let x=0;x<cols;x++){
 const k=y*cols+x,u=180+(x-cols/2)*w+(y-rows/2)*s,v=38+y*h;
 const c=marked.includes(k)?(i===3?mint:gold):ice;
 path('M'+u+' '+v+'h'+w+'l'+s+' '+h+'h-'+w+'Z',white,2,c);
 T(u+(w+s)/2,v+26,values[k],ink,19)
 }
}
lesson('other-01','How far apart are two folds?',[
 'Each tile carries a height. Neighbours that share an edge differ by exactly one. We want to raise both highlighted corners from 0 to 2.',
 'Flip the first corner. Its two neighbours still have height 1, so the new height 2 is allowed.',
 'Only the opposite corner remains. It also touches two tiles of height 1. A flip can change just one tile.',
 'Two flips reach the target. One flip cannot change both corners, so this route is as short as possible.'
],'How many flips does the whole trip need?',['1','2','4'],1,'The paper asks for the longest of these shortest trips over all pairs of folds on a rectangle.',['flipgraph','race','formula'],i=>{
 tiles(2,2,[i?2:0,1,1,i===3?2:0],i===0||i===3?[0,3]:i===1?[0]:[3],i);
 T(180,151,'Target heights',ink,14);T(153,177,'2',sea,19);T(207,177,'1',sea,19);T(153,201,'1',sea,19);T(207,201,'2',sea,19)
})
lesson('other-02','Can every tile flip?',[
 'A tile can flip if it is higher than all its neighbours or lower than all of them. Only shared edges count.',
 'Every 0 is a dip. Every 1 is a peak. That makes eight possible moves. Now flip the top left tile up to 2.',
 'The two highlighted neighbours each see both a 2 and a 0. Neither is a peak or a dip any more.',
 'Six tiles can still flip, including the new 2. Counting these available moves gives the degree of this fold.'
],'How many tiles can flip now?',['5','6','7'],1,'The paper counts patterns with exactly eight choices as the rectangle grows. A single move can change that count.',['extrema','transfer','diffs'],i=>{
 tiles(2,4,[i>1?2:0,1,0,1,1,0,1,0],[[0],[0,1,2,3,4,5,6,7],[1,4],[0,2,3,5,6,7]][i],i);
 tag(180,167,218,['Follow the top left tile','8 possible flips','Two blocked tiles','6 possible flips'][i],i===3?sea:ink)
})
lesson('other-05','Where can C join the queue?',[
 'A must stand before B. C can go anywhere. Each legal queue is equally likely. In how many does C stand before A?',
 'There are three gaps. Try C at the front first. This is the only queue where C comes before A.',
 'Move C between A and B, then behind B. All three queues still obey the original rule.',
 'Only the top row starts with C. Comparing C with A splits the possibilities into one versus two. Even the less likely answer happens one third of the time.'
],'What is the chance of C before A?',['1 in 2','1 in 3','2 in 3'],1,'The conjecture asks whether every finite order with some freedom has a pair this balanced or better. The manuscript proposes a proof.',['example','slots','starts'],i=>{
 if(!i){node(127,100,'A');node(233,100,'B');[73,180,287].forEach(x=>{dot(x,100,18,white,sea);T(x,105,'?',sea)});tag(180,163,156,'3 places for C');return}
 ;['CAB','ACB','ABC'].slice(0,i===1?1:3).forEach((s,j)=>{
  const y=49+60*j;L(69,y,207,y);[...s].forEach((v,k)=>node(69+k*69,y,v,v==='C'?sea:ink,19));if(i===3)tag(282,y,95,j?'A first':'C first',j?ink:sea)
 })
})
lesson('other-06','Can spreading a fixed total help?',[
 'Put a total of 2 in four cells. Every row and column adds to 1. Multiply the two row totals and the two column totals. Together those products give 2.',
 'Subtract the two diagonal products. Here the penalty is 1 × 1 plus 0 × 0, so the score is 1.',
 'Slide a quarter of each filled cell to its neighbour. All line totals stay at 1. The penalty falls to 0.75² + 0.25².',
 'Spread the mass evenly. Each diagonal contributes 0.25, so the score rises to 2 − 0.5 = 1.5.'
],'What score does an even split give?',['1','1.25','1.5'],2,'Larger grids have many more ways to select one cell per row and column. Those products replace the two diagonals.',['example','pairings','zeros'],i=>{
 const a=[1,1,.75,.5][i];[a,1-a,1-a,a].forEach((v,j)=>{
 const x=22+j%2*78,y=30+Math.floor(j/2)*78;
 rect(x,y,72,72,ice);if(v)rect(x,y+72*(1-v),72,72*v,mint);T(x+36,y+42,v,ink,18)
 });
 T(260,49,'Line products');T(260,77,'1 + 1',blue,21);
 if(i){T(260,116,'Penalty');T(260,144,a*a+(1-a)**2,red,21);tag(260,181,130,'Score '+(2-a*a-(1-a)**2),sea)}
})
lesson('other-07','Three picks, three different symbols',[
 'This is a Latin square. Each symbol appears once per row and once per column. Try to choose three cells with different rows, columns and symbols.',
 'Start at A in the upper left. No more picks in the first row or first column.',
 'Choose C in the centre. One row and one column remain. We still need a B.',
 'The bottom right cell is B. These three picks form a transversal. In larger squares it can be hard even to get within one pick of a full set.'
],'Can the last pick complete the set?',['Yes','No'],0,'The paper guarantees at least n − 1 compatible picks for sufficiently large squares. This small example happens to give all n.',['latin','switcher','repair'],i=>{
 for(let y=0;y<3;y++)for(let x=0;x<3;x++){
 const pick=x===y&&x<i,u=30+x*59,v=23+y*59;rect(u,v,55,55,pick?sea:x<i||y<i?'#ededef':ice);
 T(u+28,v+35,'ABC'[(x+y)%3],pick?white:ink,21)
 }
 T(278,44,'Collected');[...'ACB'].forEach((v,k)=>node(278,76+45*k,k<i?v:'?',k<i?sea:ice))
})
lesson('other-08','When does a runner get some space?',[
 'Watch two runners from a third runner’s point of view. The observer stays at the top. Relative to that runner, A and B run one and two laps per minute.',
 'After 10 seconds A is only one sixth of a lap away. The highlighted arc marks positions at least a third of a lap from the observer.',
 'After 15 seconds B is opposite the observer, but A is only a quarter lap away. Both must be far enough at the same instant.',
 'After 20 seconds A and B reach opposite ends of the highlighted arc. Each is a third of a lap from the observer along the shorter route.'
],'When do both first reach the safe arc?',['20 seconds','30 seconds'],0,'For n runners the target distance is 1/n of a lap. The paper studies the far harder cases of 14 and 15 runners.',['track','example','tight'],i=>{
 const sec=[0,10,15,20][i],p=a=>[131+79*Math.sin(a),109-79*Math.cos(a)];
 dot(131,109,79,white,line);path('M'+p(2*Math.PI/3)+'A79 79 0 0 1 '+p(4*Math.PI/3),sea,10);
 for(let j=0;j<12;j++)dot(...p(j*Math.PI/6),2,ink);
 node(...p(0),'O',ink,14);
 for(let k=1;k<=2;k++){
 const [x,y]=p(k*sec*Math.PI/30);
 group(k,i?x:x+(k===1?-34:34),y,()=>node(0,0,k===1?'A':'B',k===1?blue:red,14))
 }
 T(131,115,sec+' s',ink,25);T(280,74,'O observes');T(280,106,'A · 1 lap/min',blue,14);T(280,133,'B · 2 laps/min',red,14);T(280,171,'Safe arc',sea)
})
lesson('other-09','Can two words share their letters?',[
 'ABC and BCA are different orders of the same letters. Joining them end to end costs six letters.',
 'Slide BCA left until its B and C line up with the end of ABC. The highlighted letters agree.',
 'Read straight across. ABCA contains ABC in the first three places and BCA in the last three.',
 'Four letters suffice. Both words use the same B and C. Saving letters this way turns the search into a route through overlapping words.'
],'How many letters did we save?',['1','2','3'],1,'For six symbols there are 720 orders to visit. The paper finds a route one digit shorter than the conjectured minimum.',['prices','windows','certificate'],i=>{
 const start=i?107:58;
 ;['ABC','BCA'].forEach((s,j)=>[...s].forEach((v,k)=>{
 const n=k+(j?(i?1:3):0);
 group(j+'-'+k,start+49*n,53+j*54,()=>{rect(-22,-22,44,44,i&&[1,2].includes(n)?mint:ice);T(0,7,v,ink,21)})
 }));
 if(i>1)[...'ABCA'].forEach((v,k)=>node(start+k*49,167,v,k===1||k===2?sea:ink,20))
 else T(180,174,i?'Two matching letters':'Six letters',ink,17);
 if(i===3)T(180,209,'6 − 4 = 2 saved',sea)
})
lesson('other-10','Which stack would tear the paper?',[
 'Four stamps are joined in order. In a folded stack, the joins from 1 to 2 and from 3 to 4 bend around the same side.',
 'Try stacking them in order 1, 3, 2, 4. Trace the two curves. They cross, so the paper would have to pass through itself.',
 'Exchange the middle two stamps. Now each of those joins sits beside the other. The join from 2 to 3 bends the opposite way.',
 'The second stack can fold. The first cannot. Among all 24 orders of four stamps, 16 pass this test.'
],'Which order is possible?',['1, 3, 2, 4','1, 2, 3, 4'],1,'Curves can also nest. The next diagram shows how to recognise nesting without mistaking it for a crossing.',['crossing','example','river'],i=>{
 const order=i===1?'1324':'1234',x=n=>54+84*order.indexOf(n);
 for(let j=1;j<=4;j++)group(j,x(j),119,()=>{rect(-29,-18,58,36,ice);T(0,6,j,ink,18)});
 if(i){
 for(const k of [1,3]){
 const a=x(k),b=x(k+1),h=i===1?1:31;
 path('M'+a+' 98C'+a+' '+h+' '+b+' '+h+' '+b+' 98',k===1?blue:red,4)
 }
 path('M'+x(2)+' 140C'+x(2)+' 190 '+x(3)+' 190 '+x(3)+' 140',sea,3)
 }else{L(83,119,109,119);L(167,119,193,119);L(251,119,277,119)}
 T(180,i?206:174,['Original strip','Crossing joins','Separate joins','A possible stack'][i],i===1?red:ink)
})
lesson('other-11','Can you spot the hidden line?',[
 'Choose two points on a grid. A forbidden line can be tilted, even when no row or column holds three dots.',
 'From A to B, move two squares right and one square up. Repeat the same step from B.',
 'C is the next stop. Three dots now lie on one straight line, so this choice breaks the rule.',
 'Move C up by one. The two steps now have different slopes, and these three dots are safe.'
],'Which repair breaks the straight line?',['Move C up one','Keep C where it is'],0,'On an n by n grid every row holds at most two points. Reaching 2n requires keeping every tilted line safe too.',['slope','det','allChecks'],i=>{
 for(let x=0;x<5;x++)for(let y=0;y<5;y++)dot(72+54*x,32+39*y,3,line);
 if(i){L(72,188,180,188,sea,2,'4 4');L(180,188,180,149,sea,2,'4 4');L(72,188,288,110,i===2?red:blue,3,'6 5')}
 node(72,188,'A');node(180,149,'B');if(i>1)group('C',288,i===3?71:110,()=>node(0,0,'C',i===3?sea:red));
 tag(120,33,155,'2 right, 1 up',blue)
})
lesson('other-12','How often do squares turn up?',[
 'Start at 1 and add 8 each time. This steady spacing makes an arithmetic progression.',
 'The first two terms are perfect squares. One tile makes a 1 by 1 square and nine tiles make a 3 by 3 square.',
 'The next term is 17, which sits between 4² and 5². Add another 8 to get 25.',
 'Three of the first four terms are squares. This short run shows why a handful of terms cannot settle a question about very long lists.'
],'How many of these four terms are squares?',['2','3','4'],1,'The paper uses the abc conjecture as a hypothesis to bound how many squares can occur as a progression grows.',['progression','residues','pairings'],i=>{
 [1,9,17,25].forEach((v,j)=>{
 const x=56+j*82;if(j){arrow(x-58,40,x-24,40);T(x-41,26,'+8',sea,13)}
 node(x,40,v,j<=i&&v!==17?sea:ink,19);
 if(j<=i){
 const n=v===17?4:Math.ceil(Math.sqrt(v));
 for(let m=0;m<v;m++)rect(x+(m%n-n/2)*13,(v===17?120:132)+(Math.floor(m/n)-n/2)*13,11,11,v===17?gold:mint,2);
 T(x,192,v===17?'4² + 1':n+' × '+n)
 }
 })
})
lesson('other-13','What makes a family a sunflower?',[
 'Think of a set as a bag of letters. These three bags all contain A. Compare two bags at a time.',
 'The first two share A and nothing else. The second and third also share just A.',
 'Compare the first and third. They both contain D as well as A. Our three bags do not yet form a sunflower.',
 'Replace the last D with G. Every pair now shares exactly A. That is the core. The other letters form three separate petals.'
],'Which change makes a sunflower?',['Last D to G','Last D to B'],0,'The question is how many equal-sized sets you can collect before a sunflower becomes unavoidable.',['core','blocks','rainbow'],i=>{
 const bags=['ABD','ACE',i===3?'AFG':'AFD'];
 if(i<3)bags.forEach((s,k)=>{
 rect(42,22+k*61,276,53,ice,24);T(82,54+k*61,'Set '+(k+1),ink,14);
 [...s].forEach((v,j)=>node(148+j*65,48+k*61,v,i&&v==='A'?sea:i===2&&v==='D'?red:ink,18))
 });
 else{
 for(let j=0;j<3;j++){
 out+='<ellipse cx="180" cy="70" rx="37" ry="60" fill="'+[mint,ice,'#ffebbf'][j]+'" transform="rotate('+j*120+' 180 117)"/>';
 }
 ;[[180,35],[180,75],[230,142],[259,162],[130,142],[101,162]].forEach(([x,y],j)=>T(x,y+5,'BDCEFG'[j]));
 node(180,117,'A',sea,22)
 }
})
lesson('other-14','What happens when two bags merge?',[
 'A family is union-closed if combining any two bags always produces a bag already in the family. Begin with an empty bag, a bag with A and a bag with B.',
 'Combine the last two. We need a bag containing both A and B. Add it to the family.',
 'Now every union is present. Count the bags that contain A, including the one that contains both letters.',
 'A appears in two of the four bags. B does too. This example meets the conjectured half-way mark exactly.'
],'How often does A occur?',['1 in 4','2 in 4','3 in 4'],1,'The general conjecture asks for some element in at least half the sets whenever the family contains a nonempty set. This paper improves a lower bound.',['union','entropy','gap'],i=>{
 const p=[[180,30],[82,108],[278,108],[180,186]];
 L(...p[0],...p[1]);L(...p[0],...p[2]);if(i){L(...p[1],...p[3],sea,3);L(...p[2],...p[3],sea,3)}
 ;['Empty','A','B','A and B'].slice(0,i?4:3).forEach((v,j)=>tag(...p[j],98,v,i>=2&&j%2?sea:ink))
 if(i===3)T(180,114,'2 / 4',sea,22)
})
lesson('other-15','Can every group have both colours?',[
 'Three groups share a single centre. Each group is a line of three dots. A group fails if all three dots have the same colour.',
 'The two ends of the horizontal group are red. Its centre must be blue. We mark colours with letters too.',
 'The two ends of a diagonal group are blue. That group needs a red centre. The demands conflict.',
 'Neither choice works with these ends fixed. Change one blue end to red. Now a blue centre makes every group contain both colours.'
],'Can the centre alone fix both groups?',['Yes','No'],1,'A failed partial colouring can still have a repair. Property B asks whether any colouring of the whole family works.',['greedy','critical','cover'],i=>{
 const p=ring(6,104,180,110).map(([x,y])=>[180+(y-110)*1.12,110+(x-180)*.91]);
 for(let k=0;k<3;k++)L(...p[k],...p[k+3],k===0&&i?red:k===1&&i>1?blue:line,4);
 p.forEach(([x,y],k)=>{const v=[['','','','','',''],['R','','','R','',''],['R','B','R','R','B','B'],['R','R','R','R','B','B']][i][k];node(x,y,v||'·',v==='R'?red:v?blue:ice,18)});
 node(180,110,i===3?'B':'?',i===3?blue:ink,21)
})
lesson('other-16','How many switch rules are possible?',[
 'A rule looks at two switches and says ON or OFF. Turning on more switches may never turn an ON answer into OFF. Green means ON. Read the arrows upwards.',
 'If both switches are required, only the top input gives ON. If neither is required, all four inputs can give ON.',
 'There are two more rules that follow one switch alone. The picture shows the rule that follows A. Swapping A and B gives its partner.',
 'The six rules are always OFF, both, A, B, either and always ON. Here the “either” rule lights up three inputs.'
],'Include both constant rules. How many in all?',['4','5','6'],2,'The paper counts the possibilities for nine switches. Its diagrams often use the opposite convention, with selected inputs closed downwards.',['lattice','orbit','modulus'],i=>{
 const p=[[180,170],[72,107],[288,107],[180,44]];
 for(const [a,b] of [[0,1],[0,2],[1,3],[2,3]]){const [x,y]=p[a],[u,v]=p[b];arrow(x+(u-x)*.29,y-18,u+(x-u)*.29,v+18)}
 ;['Neither','A only','B only','Both'].forEach((v,j)=>tag(...p[j],99,v,[[0,0,0,0],[0,0,0,1],[0,1,0,1],[0,1,1,1]][i][j]?sea:ink));
 T(180,210,['0 inputs ON','1 input ON','2 inputs ON','3 inputs ON'][i],sea,14)
})
lesson('other-17','Can five friends avoid a triangle?',[
 'Draw every possible connection among five people. Each pair gets either a solid red line or a dashed blue one. Look for a triangle with three matching sides.',
 'Colour the outside pentagon red. It has no shortcut between corners, so there is no red triangle.',
 'Colour the remaining five connections blue. They make a star. The places where lines cross are not people.',
 'There is no blue triangle either. Follow the star from dot to dot and it makes another five-step loop.'
],'Does the blue star contain a blue triangle?',['Yes','No'],1,'The paper asks for five mutually connected dots of one colour. It proves that 46 dots suffice, however the edges are coloured.',['example','neighbours','triples'],i=>{
 const p=ring(5,93,180,116);
 for(let a=0;a<5;a++){L(...p[a],...p[(a+1)%5],i?red:line,i?4:2);L(...p[a],...p[(a+2)%5],i>1?blue:line,i>1?3:2,'6 5')}
 p.forEach(([x,y],j)=>node(x,y,i===3?[1,4,2,5,3][j]:'ABCDE'[j],ink,15))
})
lesson('other-19','Which way can the walk continue?',[
 'A walk can move one grid step at a time. It can never revisit a dot. Begin at the dark dot and take two steps to the right.',
 'Turn up, then left. The gold dot is the current end. Look at the four adjacent dots.',
 'Going down revisits the first step. Going right retraces the last step. Both moves are forbidden.',
 'Two choices remain. Either climb one step or go left. A count of longer walks must include both branches.'
],'How many legal next steps are there?',['1','2','3'],1,'The paper remembers how pieces of a path must reconnect. That helps it count longer walks without storing every route separately.',['walk','cuts','splice'],i=>{
 const p=[[84,171],[148,171],[212,171],[212,107],[148,107]];
 for(let x=0;x<4;x++)for(let y=0;y<3;y++)dot(84+64*x,43+64*y,4,line);
 for(let j=1;j<=(i?4:2);j++)L(...p[j-1],...p[j],blue,5);
 dot(...p[0],10,ink);dot(...p[i?4:2],11,gold,ink);
 if(i>1)for(const [x,y] of [p[1],p[3]]){dot(x,y,12,white);L(x-6,y-6,x+6,y+6,red,3);L(x+6,y-6,x-6,y+6,red,3)}
 if(i===3){arrow(133,107,88,107);arrow(148,92,148,47)}
 T(84,201,'Start')
})
lesson('stanley-20','Where does the order dip?',[
 'Mix two ordered lists. The numbers 1 and 2 must stay in this order, and so must 3 and 4.',
 'Here is a legal shuffle. The first list is blue and the second is green. Read left to right.',
 'A descent is a step down to a smaller number. Compare each pair of neighbours in turn.',
 'The drops are 3 to 1 and 4 to 2. This shuffle contributes one count to the two-descent group.'
],'How many descents are there?',['1','2','3'],1,'Group all legal orders by their number of descents. The group sizes become coefficients of a polynomial. The paper studies where that polynomial is zero.',['shuffles22','descent','lower'],i=>{
 const order=i?[3,1,4,2]:[1,2,3,4];
 order.forEach((v,j)=>{
 const x=66+76*j,y=i<2?105:164-24*v;
 if(i>1&&j){const prev=order[j-1];L(x-76,164-24*prev,x,y,i===3&&prev>v?red:line,4)}
 });
 order.forEach((v,j)=>group('item'+v,66+76*j,i<2?105:164-24*v,()=>node(0,0,v,v<3?blue:sea,21)));
 T(180,33,['Two lists','One shuffle','Height shows value','Two steps down'][i],ink,18);
 if(i===3){T(104,188,'3 → 1',red);T(256,188,'4 → 2',red)}
})
lesson('stanley-22','When is a claw really a claw?',[
 'A claw is a centre with three neighbours. The three outer dots must have no connections to each other.',
 'Add one connection between the outer dots. The centre still has three neighbours, but those four dots no longer form a claw.',
 'Try a wheel with five outer dots. Any potential claw needs three mutually unconnected neighbours of the same centre.',
 'Pick two nonadjacent outer dots. Every other outer dot is next to at least one of them. A rim dot cannot serve as a centre either, because its neighbours include the hub.'
],'Can the hub be the centre of a claw?',['Yes','No'],1,'The counterexample in the paper has twelve vertices. The wheel here only illustrates the claw-free condition.',['claw','buildH','fullexp'],i=>{
 const p=ring(i<2?3:5,91,180,116);
 p.forEach(q=>L(180,116,...q,ink,3));
 if(i===1)L(...p[1],...p[2],red,4);
 if(i>=2)p.forEach((q,j)=>L(...q,...p[(j+1)%5],blue,3));
 p.forEach(([x,y],j)=>node(x,y,'ABCDE'[j],i===3&&[0,2].includes(j)?gold:blue,15));node(180,116,'H',ink,18)
})
// Curated paths into the paper, in order of increasing abstraction.
const paths={
 'opac-006':['Choose your own three chips','Trace a chain of moves','See why every run sorts'],
 'opac-007':['Play the four-chip game','Vary how many chips move','Compare the final piles'],
 'opac-018':['Grow the diamond','Average two reflected points','Measure how the angle changes the bound'],
 'opac-038':['Explore a real character table','Count the sign row’s negatives','Compare the competing rows'],
 'other-01':['Connect folds one move apart','Measure the spread of two patterns','Check a rectangle against the formula'],
 'other-02':['Find the peaks and dips','Build a fold one column at a time','Look for a pattern in the differences'],
 'other-05':['Try different comparison rules','Slide an item into a legal slot','Compare the three possible starts'],
 'other-06':['Move a tenth between cells','Pair three rows with three columns','Draw a network from empty cells'],
 'other-07':['Turn cells into triples','Try a local swap','Pick four from a longer list'],
 'other-08':['Follow a runner around the track','Find a safe time for four runners','Examine the tightest times'],
 'other-09':['Slide two words together','Find six orders in one word','Check the 872-digit example'],
 'other-10':['Compare three kinds of joins','Test the 24 stacks','Follow a river across bridges'],
 'other-11':['Build a sloping line','Move a point off the line','Verify eleven grids'],
 'other-12':['Spot squares in a longer list','Find remainders after division by 24','Pair points on a circle'],
 'other-13':['Separate petals from the core','Build sets by picking symbols','Colour a set three ways'],
 'other-14':['Combine two random sets','Measure surprise with a coin','Inspect the bound on the graph'],
 'other-15':['Colour the dots in order','Find the turning point','Count pairs that share a dot'],
 'other-16':['Compare the six rules','Swap the names of the inputs','Check the giant count one digit at a time'],
 'other-17':['Recolour the five-dot network','Look out from a single dot','Compare three-dot patterns'],
 'other-19':['Try a walk with a forbidden return','Read a cut through a walk','Add two crossings to a cut'],
 'stanley-20':['Shuffle two short lists','Mark each descent','Watch a graph lose two crossings'],
 'stanley-22':['Search for a claw','Build the twelve-vertex example','Find the negative coefficient']
};
for(const [id,labels] of Object.entries(paths))lessons[id].labels=labels;
return lessons;
})();
