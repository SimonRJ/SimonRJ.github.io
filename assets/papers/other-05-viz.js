/* Other-05. Reconstruct examples from constraints. The last scene independently
   evaluates the one-parameter example of §13.4 by exact dynamic programming. */
(() => {
  'use strict';
  function tile(g,x,y,s,c='mist',w=33) {
    g.rect(x-w/2,y-16,w,32,c,'none',5);
    g.text(x,y,String(s),['teal','purple','ink','red'].includes(c)?'white':'ink',15);
  }
  function row(g,values,y,colour,spacing=42) {
    values.forEach((v,j)=>tile(g,160+(j-(values.length-1)/2)*spacing,y,v,colour(v,j),Math.min(33,spacing-5)));
  }
  function count(z) {
    const ideals=[0,0,1,1,7,3,31,23,95,127];
    const caps=[1500,2800,4094,5094,6688,7444,8688,9688,10688,11688];
    const inv=[112705,429996,335782,24479,10267,72399];
    const memo=new Map();
    function run(mask,passed,rank) {
      if(mask===1023)return [1n,0n];
      const key=mask+1024*passed;
      if(memo.has(key))return memo.get(key);
      let n=0n,sum=0n;
      // Only point 2 is due before the first outsider. Once all remaining
      // named points have appeared, the exterior continuation is unique.
      if(passed<z && (mask&2)) [n,sum]=run(mask,passed+1,rank+1);
      for(let j=0;j<10;j++){
        if((mask & (1<<j)) || (mask & ideals[j])!==ideals[j])continue;
        const [ways,rest]=run(mask|(1<<j),passed,rank+1);
        let score=162*(3000*rank-3*caps[j]);
        if(j>=4)score+=inv[j-4]*((mask & (1<<(j-1))) ? -1000:2000);
        if(j===9)score+=12750*(3000*rank-26973);
        if(j===6)score-=12750*807*rank;
        n+=ways;
        sum+=rest+BigInt(score)*ways;
      }
      memo.set(key,[n,sum]);
      return [n,sum];
    }
    return run(0,0,1);
  }
  let certificateData;
  function results(){
    if(certificateData)return certificateData;
    const data=Array.from({length:11},(_,i)=>count(i));
    let scores=data.map(x=>x[1]);
    for(const r of data) {
      r.push(scores[0]);
      scores=scores.slice(1).map((t,j)=>t-scores[j]);
    }
    return (certificateData=data);
  }
  const fmt=n=>n.toLocaleString('en-AU');
  window.paperScenes={
    mask:{title:'Decode the whole predecessor set',last:10,draw(i,g){
      const value=[0,1,2,3,5,7,9,11,13,15,23][i],bits=[1,2,4,8,16],selected=bits.filter(b=>value&b);
      g.text(160,16,'Each label contributes one bit','muted',13);
      bits.forEach((b,j)=>{
        const x=52+j*54;
        tile(g,x,55,j+1,b&value?'teal':'mist');
        g.text(x,91,String(b),b&value?'teal':'muted',16);
        if(b&value)g.line(x,104,x,117,'teal',2);
      });
      g.rect(15,121,290,49,'mint','none',8);
      g.text(160,145,selected.length?selected.join(' + ')+' = '+value:'0 · no predecessors','ink',17);
      const labels=bits.map((b,j)=>b&value?j+1:null).filter(Boolean);
      return value?'Code '+value+' requires every one of these earlier labels: '+labels.join(', ')+'. The bit weights stay fixed even if the labels change positions in a particular extension.':'A minimum has code zero. Step forward to switch on predecessor labels and add their weights.';
    }},
    starts:{title:'Three starts, no fourth possibility',last:4,draw(i,g){
      const groups=['2','12','13'],reasons=['2 before 1','swap 12 to 21','3 before 2'];
      for(let j=0;j<3;j++) {
        const y=29+46*j,on=i>j;
        tile(g,39,y,groups[j],on?'teal':'mist',45);
        g.text(82,y,reasons[j],on?'ink':'muted',14,'start');
        g.rect(218,y-15,83,30,on?'sand':'mist');
        g.text(259,y,on?'p < ⅓':'?','ink',15);
      }
      g.text(160,166,i===4?'1  <  ⅓ + ⅓ + ⅓  =  1':'Assume a strict counterexample',i===4?'red':'muted',14);
      return ['Only 1 and 2 can start. After 1, the sole new option is 3.','A start with 2 reverses the first pair. Its probability would be below one third.','Both minima can swap. Every start 12 maps to a start 21, already inside the first group.','A start 13 puts 3 ahead of 2. This is also a reversal.','The groups exhaust the sample space. Strict inequalities give a contradiction, while equality is possible.'][i];
    }},
    slots:{title:'Slide a point between its constraints',last:4,draw(i,g){
      const x=[0,1,2,3,2][i],values=['A','B','C','D'];
      g.text(160,15,'A must precede x, and x must precede D','ink',13);
      const colours=['red','teal','teal','teal','red'];
      colours.forEach((c,j)=>{g.circle(40+60*j,52,7,c);});
      values.forEach((v,j)=>tile(g,70+60*j,82,v,j===0||j===3?'sand':'mist'));
      const shown=values.slice();
      if(i)shown.splice(x,0,'x');
      if(i)g.arrow(40+60*x,61,40+60*x,111,'teal',2);
      row(g,shown,133,v=>v==='x'?'teal':(v==='A'||v==='D')?'sand':'mist',60);
      g.text(160,170,i===0?'3 legal slots':i===4?'Mean rank = (2 + 3 + 4) / 3 = 3':'Rank of x = '+(x+1),'teal',14);
      return ['Freeze the order A, B, C, D. Red slots violate a constraint. Each green slot creates exactly one legal extension.','The earliest insertion puts x immediately after A.','The middle insertion leaves one unconstrained item on either side.','The last legal insertion puts x just before D.','The mean is the midpoint between ranks 1 and 5. Either extreme slot has probability one third for this fixed shortened order.'][i];
    }},
    packing:{title:'Pack the positive distances from the left',last:4,draw(i,g){
      g.text(160,16,'Illustration · mass ⅔, cap ⅙ per distance','ink',13);
      for(let j=0;j<6;j++){
        const x=45+46*j;
        g.rect(x-17,54,34,71,j<i?'teal':'mist');
        g.text(x,141,String(j+1),'ink',13);
        if(j<i)g.text(x,89,'⅙','white',16);
      }
      g.line(19,54,299,54,'gold',2,true);
      g.text(160,39,'Capacity','gold',12);
      g.text(160,169,'Distance contribution = '+i*(i+1)/2+' / 6','ink',14);
      return i===4?'Four bins are needed. The minimum first moment is 10/6. Moving any positive mass farther right increases that total.':'Assign one sixth to the nearest unfilled distance. The remaining mass is '+(4-i)+'/6. The caps here illustrate the argument with simple fractions.';
    }},
    bars:{title:'Two named items in three slots',last:5,draw(i,g){
      const [a,b]=[[1,1],[1,2],[1,3],[2,2],[2,3],[3,3]][i];
      g.text(160,17,'Two dividers mark the exterior points','muted',13);
      const seq=[];
      for(let j=1;j<=3;j++) {
        const x=63+97*(j-1);
        g.rect(x-43,41,86,57,'mist');
        g.text(x,112,'Slot '+j,'muted',12);
        if(a===j){tile(g,x-(b===j?18:0),70,'x','teal',30);seq.push('x');}
        if(b===j){tile(g,x+(a===j?18:0),70,'y','purple',30);seq.push('y');}
        if(j<3){g.line(x+48,37,x+48,100,'gold',3);seq.push('│');}
      }
      g.text(160,144,seq.join('   '),'ink',18);
      g.text(160,171,'Placement '+(i+1)+' of 6','teal',13);
      return 'Keep x before y. The pair of slot numbers is ('+a+', '+b+'). Of the four positions in the lower row, choosing two for the named items leaves the other two for the dividers.';
    }},
    score:{title:'A positive sum in every group',last:3,draw(i,g){
      const values=[[3,-1],[-3,2,4],[2,1,-2]];
      g.text(160,15,'Illustrative scores by exterior order','muted',13);
      let total=0;
      values.forEach((a,j)=>{
        const y=47+39*j,active=i>j;
        g.text(28,y,'ABC'[j],'ink',14);
        a.forEach((v,k)=>tile(g,77+41*k,y,v,active?v<0?'sand':'mint':'mist'));
        const s=a.reduce((v,w)=>v+w,0);
        if(active)total+=s;
        g.text(254,y,active?'Sum  +'+s:'Sum  ?',active?'teal':'muted',14);
      });
      g.text(160,164,i===3?'Mean = 6 / 8 = 0.75':'Running total = '+total,'ink',15);
      return i===3?'A score with nonpositive mean cannot have these group totals. Use sums rather than an unweighted mean of the group averages.':'Numbers here illustrate the logic only. Each group may include negative scores. What matters is whether its total is positive.';
    }},
    split:{title:'A negative coefficient can disappear',last:3,draw(i,g){
      const f=['F(z) = 1 − z + 4C(z, 2)','z = 0 gives 1','z = 1 gives 0','z = 2 + u gives 3 + 7u + 4C(u, 2)'];
      g.text(160,18,f[i],'ink',14);
      for(let j=0;j<6;j++) {
        const x=35+j*50, val=1-j+2*j*(j-1);
        const active=!i||i===1&&j===0||i===2&&j===1||i===3&&j>=2;
        g.text(x,58,'z = '+j,'muted',12);
        tile(g,x,94,val,active?val?'teal':'sand':'mist',40);
      }
      g.text(160,143,'C(z, 2) = z(z − 1) / 2','muted',14);
      g.text(160,166,i===2?'This leaf fails strict positivity':'Split at the first remaining integer',i===2?'red':'teal',13);
      return ['A toy polynomial with a negative linear coefficient. Does it stay strictly positive at every nonnegative integer?','The first branch succeeds. The rest must still be checked.','At one the score vanishes. Even if all other branches pass, this polynomial cannot certify a strict contradiction.','All larger integers are covered by one translation. Its coefficients are nonnegative and its constant is positive. The failed branch at one still matters.'][i];
    }},
    cuts:{title:'One rank sequence, two nested ideals',last:5,draw(i,g){
      const gap=[0.7,0.8,0.8,1.1,0.7,0.9,0.8,1],dist=[0];
      gap.forEach(v=>dist.push(dist[dist.length-1]+v));
      g.text(160,15,'Illustrative mean ranks, increasing →','muted',13);
      for(let k=0;k<2;k++){
        const y=59+71*k;
        g.text(13,y-22,k?'Cut at m − 4':'Cut at m','ink',13,'start');
        g.line(15,y,302,y,'line',2);
        dist.forEach((v,j)=>g.circle(290-v*37,y,7,j<4*k?'mist':j===i?'gold':k?'purple':'teal'));
        g.line(301-37*dist[4*k],y-13,301-37*dist[4*k],y+13,'ink',2);
        g.text(14,y+22,i<4*k?'Outside this cut':'Span here = '+(dist[i]-dist[4*k]).toFixed(1),k?'purple':'teal',13,'start');
      }
      g.text(285,170,'j = '+i,'ink',13);
      return i<4?'At distance '+i+' labels from m, only the longer ideal includes this point. Spacings illustrate the calculation.':'Both cuts now see the same point. Its two distances use different starting ranks. Weight the resulting bounds by 0.9 and 0.1.';
    }},
    flow:{title:'Split a unit flow into two chains',last:3,draw(i,g){
      const left=i!==2?'teal':'line',right=i!==1?'purple':'line';
      const b=[160,162],t=[160,23],a=[99,118],c=[99,67],d=[221,93];
      if(i===3)g.rect(68,75,183,60,'sand','none',12);
      [[b,a,left,5],[a,c,left,5],[c,t,left,5],[b,d,right,3],[d,t,right,3]].forEach(([u,v,col,w])=>g.line(...u,...v,col,w));
      for(const [pt,s,col] of [[a,'1',left],[c,'3',left],[d,'2',right],[b,'↓','ink'],[t,'↑','ink']]){
        g.circle(...pt,15,col);g.text(...pt,s,col==='line'?'ink':'white',14);
      }
      g.text(49,93,'2/3',left,16);g.text(274,93,'1/3',right,16);
      return ['Use the order 1 before 3, with 2 free. Add a bottom and a top. The weights are adjacency probabilities.','Lists 132 and 213 place 1 immediately before 3. The chain through both carries two thirds.','Point 2 starts one list in three and ends one in three. Its chain carries the remaining third.','The antichain {1, 2} takes at most one point from each path. Its total weight here is exactly one.'][i];
    }},
    width:{title:'Why use two bounds at width 32?',last:13,draw(i,g){
      const q=0.333334,s=1-q, m=5+i,lo=x=>16*s*s+s/2-q*x,hi=x=>0.07254*32+0.5-1/(4*x);
      const x=k=>26+(k-5)*20.5,y=v=>145-19*v;
      g.line(18,y(2.8),305,y(2.8),'red',1.5,true);
      for(let j=5;j<18;j++){
        g.line(x(j),y(lo(j)),x(j+1),y(lo(j+1)),'teal',2.5);
        g.line(x(j),y(hi(j)),x(j+1),y(hi(j+1)),'purple',2.5);
      }
      for(const j of [5,9,13,18])g.text(x(j),155,String(j),'muted',12);
      g.text(160,176,'Tail parameter ℓ = '+m,'ink',13);
      g.text(12,13,'First  '+lo(m).toFixed(4),'teal',13,'start');
      g.text(164,13,'Second  '+hi(m).toFixed(4),'purple',13,'start');
      g.line(x(m),30,x(m),144,'line',1.5,true);
      for(const [fun,col] of [[lo,'teal'],[hi,'purple']])g.circle(x(m),y(fun(m)),4.5,col);
      g.text(294,76,'2.8 ceiling','red',12,'end');
      return m<=13?'At ℓ = '+m+' the first lower bound already exceeds the allowed 2.8. It only increases for smaller ℓ.':'The second bound exceeds the red ceiling even when the first falls away. It increases from ℓ = 13 onwards. Read the values above for the small margin.';
    }},
    overlap:{title:'Two insertion windows share two slots',last:4,draw(i,g){
      g.text(160,15,'x may take slots 1–3, y slots 2–4','muted',13);
      for(let j=0;j<3;j++){
        g.text(90+68*j,46,'y = '+(j+2),'purple',13);
        g.text(28,74+35*j,'x = '+(j+1),'teal',13);
        for(let k=0;k<3;k++){
          const tie=j===k+1,lit=i===4||i===j+1;
          tile(g,90+68*k,74+35*j,tie?'2':'1',lit?tie?'sand':'mint':'mist',59);
        }
      }
      g.text(160,173,'3 × 3 + 2 = 11 legal placements','ink',14);
      return ['Select a slot for each item. Distinct slots determine their relative order.','If x is first there is no shared slot. Three placements are possible.','If both choose slot 2, xy and yx are distinct choices. This row counts four.','Slot 3 is shared too. It adds one more ordering.','Two common slots each contribute an extra placement beyond the nine slot pairs.'][i];
    }},
    record:{title:'Stop just before the second outsider',last:3,draw(i,g){
      const rows=[['x','y','∗'],['x','∗','y'],['y','x','∗']];
      for(let j=0;j<3;j++) {
        const active=i===3||i===j,y=33+46*j;
        rows[j].forEach((v,k)=>tile(g,33+40*k,y,v,active?v==='∗'?'sand':v==='x'?'teal':'purple':'mist'));
        g.line(142,y-18,142,y+18,'gold',2,true);
        g.text(160,y,'∗ …','muted',16,'start');
        g.text(239,y,j===2?'y first':'x first',active?j===2?'purple':'teal':'muted',14);
      }
      g.text(160,168,'Deadlines   x = 0   ·   y = 1','ink',14);
      return ['The first outsider cannot precede x. Either known point can occupy the first position.','Here y waits until after the first star. The second outsider lies beyond the dashed stopping line.','The only record that begins with y still puts x before the first outsider.','Each legal word has the same conditional weight. One of three puts y ahead of x.'][i];
    }},
    spans:{title:'Group average-rank gaps in threes',last:7,draw(i,g){
      const n=i+1,hit=Math.floor(n/3),rest=n%3,v=hit*2.1+[0,0.66399,1.328][rest];
      g.text(160,15,n+' consecutive gap'+(n===1?'':'s'),'ink',14);
      for(let j=0;j<n;j++){
        const c=j>=3*hit?'gold':j<3?'teal':'purple';
        g.line(24+34*j,73,58+34*j,73,c,6);
      }
      for(let j=0;j<=n;j++)g.circle(24+34*j,73,6,'ink');
      for(let j=0;j<hit;j++)g.text(75+102*j,45,'≥ 2.1',j?'purple':'teal',14);
      g.text(160,115,'Grouped bound ≥ '+Number(v.toFixed(5)),'teal',15);
      g.text(160,149,'0.70 × '+n+' − 0.072 = '+(0.70*n-0.072).toFixed(3),'ink',14);
      return ['All gaps form complete groups of three.','One leftover gap adds more than 0.66399. The loss against 0.70 is below 0.072.','Two leftover gaps give at least 1.328, exactly 0.072 below 1.4.'][rest];
    }},
    certificate:{title:'Recompute the certificate on page 37',last:10,draw(i,g){
      const data=results(),[ways,total,coefficient]=data[i];
      const max=Number(data[10][1]);
      g.text(160,14,'z = '+i+'   ·   '+fmt(ways)+' insertions','ink',14);
      data.forEach((a,j)=>{
        const h=9+59*Math.log10(Number(a[1])/Number(data[0][1]))/Math.log10(max/Number(data[0][1]));
        g.rect(13+27*j,95-h,22,h,j===i?'teal':j<i?'mint':'mist','none',3);
        g.text(24+27*j,107,String(j),j===i?'teal':'muted',11);
      });
      g.text(160,132,'F(z) = '+fmt(total),'ink',14);
      g.text(160,162,'Coefficient '+i+' = '+fmt(coefficient),'teal',14);
      return 'Bars show the scaled totals on a log scale. Exact counts come from placing each available name or advancing one exterior step after point 2. Forward difference '+i+' at zero gives the positive coefficient of C(z, '+i+').';
    }}
  };
})();

/* Pictures for the notes on every sentence. All numbers are computed here. */
(()=>{
'use strict';
const {widget,clip}=W,HUE=['teal','gold','purple','blue','red','ink','muted'],SOFT=['mint','sand','lilac','sky','rose','mist'];
const span=n=>Array.from({length:Math.max(0,n)},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),mod=(v,n)=>((v%n)+n)%n,dn=n=>String(n).replace(/\d/g,q=>'₀₁₂₃₄₅₆₇₈₉'[q]),up=n=>String(n).replace(/[\d-]/g,q=>q==='-'?'⁻':'⁰¹²³⁴⁵⁶⁷⁸⁹'[q]),mn=v=>String(v).replace('-','−'),rnd=(v,d=2)=>mn(Math.round(v*10**d)/10**d),big=v=>v<1e7?Math.round(v).toLocaleString('en-US'):(v/10**Math.floor(Math.log10(v))).toFixed(1)+' · 10'+up(Math.floor(Math.log10(v))),lg=Math.log2,bin=(v,b)=>b?v.toString(2).padStart(b,'0'):'';
const tap=(els,go)=>els.flat().filter(Boolean).forEach(e=>{e.style.cursor='pointer';e.addEventListener('click',go)}),cel=(g,x,y,w,h,s,f='mist',c='ink',z=14,e='none')=>[g.rect(x,y,w,h,f,e,3),...(s===''||s==null?[]:[g.text(x+w/2,y+h/2+.5,s,c,z)])];
const flow=(name,title,caps,draw,h=186)=>widget(name,title,t=>{const c=t.canvas(h);let i=Math.min(caps.length-1,+t.arg||0),s;const go=()=>{const g=c.clear();draw(i,g);b.disabled=!i;f.disabled=i===caps.length-1;s('Step '+(i+1)+' of '+caps.length+'. '+caps[i])},r=t.row(),b=t.button('Back',()=>{i--;go()},r),f=t.button('Next',()=>{i++;go()},r);s=t.say();go()});
const dice=seed=>{let q=seed*7919%2147483647||1;return k=>{q=(q*48271)%2147483647;return q%k}};
/* the older pictures, step by step */
for(const [to,from,h] of [['mask2','mask',178],['slots2','slots',178],['starts2','starts',178],['packing2','packing',178],['score2','score',178],['bars2','bars',178],['split2','split',178],['cuts2','cuts',178],['certificate2','certificate',178],['flow2','flow',186],['width2','width',182],['overlap2','overlap',182],['record2','record',182],['spans2','spans',170]]){const s=window.paperScenes[from];if(!s)continue;const cache={},caps=new Proxy([],{get:(o,k)=>k==='length'?s.last+1:/^\d+$/.test(String(k))?(cache[k]??=s.draw(+k,W.painter(W.make('svg',{})))):o[k]});flow(to,s.title,caps,(i,g)=>s.draw(i,g),h)}
/* orders: a word of codes gives, for each label, its set of predecessors */
const ex=w=>{const n=w.length,L=[],go=(m,l)=>{if(l.length===n){L.push(l);return}for(let i=0;i<n;i++)if(!(m>>i&1)&&(w[i]&m)===w[i])go(m|1<<i,[...l,i+1])};go(0,[]);return L};
const WRD={'0,0,1':'1 before 3, and 2 is free','0,0,1,3':'four points','0,0,1,1':'1 before 3 and 4','0,0,1,1,7':'five points, codes 0,0,1,1,7','0,0,1,5,7':'five points, codes 0,0,1,5,7','0,0,0':'three free points','0,0,1,1,3,15':'six points'};
const wd=s=>s.split(',').map(Number),names=Object.keys(WRD),cset=c=>span(20).filter(i=>c>>i&1).map(i=>i+1),setS=S=>S.length?'{'+S.join(', ')+'}':'∅';
const pos=(l,i)=>l.indexOf(i)+1,prob=(L,a,b)=>L.filter(l=>pos(l,a)<pos(l,b)).length/L.length,rk=(w)=>{const L=ex(w);return w.map((_,i)=>sum(L.map(l=>pos(l,i+1)))/L.length)};
const gcd=(a,b)=>b?gcd(b,a%b):a,fr=(a,b)=>{const d=gcd(a,b)||1;return b/d===1?String(a/d):a/d+'/'+b/d};
const free=(w)=>{const n=w.length,R=[];for(let a=1;a<=n;a++)for(let b=a+1;b<=n;b++)if(!(w[b-1]>>(a-1)&1)&&!(w[a-1]>>(b-1)&1))R.push([a,b]);return R};
const chooser=(t,k,go)=>t.pick('Order',names.map(n=>[n,WRD[n]]),go);
/* 1 all lists */
widget('lists','All allowed lists',t=>{const c=t.canvas(232);let [k,x,y]=(t.arg||'0,0,1:1:2').split(':'),out;x=+x||1;y=+y||2;const go=()=>{const g=c.clear(),w=wd(k),L=ex(w),n=w.length,cols=L.length>16?3:L.length>8?2:1,per=Math.ceil(L.length/cols),z=Math.min(44,216/per),u=Math.min(z,290/cols/n-1);L.forEach((l,i)=>{const X=14+Math.floor(i/per)*300/cols,Y=8+(i%per)*z,ok=pos(l,x)<pos(l,y);l.forEach((v,j)=>cel(g,X+j*u,Y,u-2,Math.min(38,z-3),v,v===x||v===y?(ok?'teal':'gold'):'mist',v===x||v===y?'white':'ink',Math.min(18,z*.55)))});const a=L.filter(l=>pos(l,x)<pos(l,y)).length;out(L.length+' lists keep the rules. In '+a+' of them '+x+' comes before '+y+' (green), in '+(L.length-a)+' it comes after (gold). '+(a&&a<L.length?'The smaller share is '+fr(Math.min(a,L.length-a),L.length)+'.':'This comparison is already decided.'))};const s1=[],mk=()=>{};chooser(t,k,v=>{k=v;const n=wd(k).length;if(x>n)x=1;if(y>n||y===x)y=x%n+1;A.set(x);B.set(y);go()}).value=k;const A=t.slider('First point',1,6,x,v=>{x=Math.min(v,wd(k).length);if(x===y)y=x%wd(k).length+1;B.set(y);A.set(x);go()}),B=t.slider('Second point',1,6,y,v=>{y=Math.min(v,wd(k).length);if(x===y)x=y%wd(k).length+1;A.set(x);B.set(y);go()});out=t.say();go()});
/* 2 the best question */
widget('best','Which question is best?',t=>{const c=t.canvas(206);let k=t.arg||'0,0,1,1,7',out;const go=()=>{const g=c.clear(),w=wd(k),L=ex(w),F=free(w).map(([a,b])=>[a,b,prob(L,a,b)]),d=Math.max(0,...F.map(q=>Math.min(q[2],1-q[2]))),h=Math.min(28,180/Math.max(1,F.length));F.forEach(([a,b,p],i)=>{const y=14+i*h,m=Math.min(p,1-p);g.text(8,y+h/2-2,a+' or '+b,'ink',13,'start');g.rect(62,y,200*p,h-6,'teal','none',2);g.rect(62+200*p,y,200*(1-p),h-6,'sand','none',2);g.text(270,y+h/2-2,fr(Math.round(m*L.length),L.length)+(m===d?' ★':''),m===d?'gold':'muted',13,'start')});[1/3,2/3].forEach(q=>g.line(62+200*q,8,62+200*q,14+F.length*h,'red',1.6,true));out(L.length+' lists. Green: the smaller label comes first. The red lines mark one third and two thirds. The best question (★) leaves '+fr(Math.round(d*L.length),L.length)+' of the lists on the smaller side. So the balance constant is '+rnd(d,3)+'.')};chooser(t,k,v=>{k=v;go()}).value=k;out=t.say();go()});
/* 3 mean ranks */
widget('means','Mean ranks of all points',t=>{const c=t.canvas(170);let [k,q]=(t.arg||'0,0,1,1,7:0').split(':'),out;q=+q||0;const go=()=>{const g=c.clear(),w=wd(k),h=rk(w),n=w.length,X=v=>20+(v-1)*280/(n-1);g.line(20,96,300,96,'ink',1.4);span(n).forEach(i=>{g.line(X(i+1),92,X(i+1),100,'ink',1.2);g.text(X(i+1),114,i+1,'muted',12)});h.forEach((v,i)=>{const up2=i%2;g.line(X(v),96,X(v),up2?44:66,HUE[i],1.6);g.node(X(v),up2?36:60,i+1,HUE[i],12)});const D=h.map((v,i)=>v-i-1),m=Math.max(...D.map(Math.abs));g.text(160,146,h.map((v,i)=>'h'+dn(i+1)+' = '+rnd(v)).join('   '),'ink',n>5?11:12.5);out('The mark of point i stands at its mean position in all '+ex(w).length+' lists. The largest distance between a label and its mean is '+rnd(m)+'. The points are numbered so that the mean ranks never go down.')};chooser(t,k,v=>{k=v;go()}).value=k;out=t.say();go()});
/* 4 which codes can come next */
const ideal=(w,c)=>cset(c).every(i=>(w[i-1]&c)===w[i-1]);
widget('next','Which codes can come next?',t=>{const c=t.canvas(214);let w=wd(t.arg||'0,0,1,1'),out;const go=()=>{const g=c.clear(),n=w.length;g.text(8,14,'word so far','muted',12.5,'start');w.forEach((v,i)=>cel(g,90+i*32,4,29,22,v,'mint','ink',13));const all=span(2**n),ok=all.filter(v=>v&&ideal(w,v)),big1=ok.length;ok.slice(0,24).forEach((v,i)=>{const x=8+(i%4)*77,y=40+Math.floor(i/4)*28;tap(cel(g,x,y,73,24,v+' = '+setS(cset(v)).replace(/, /g,','),v===1?'sand':'mist','ink',n>4?9.5:11),()=>{if(w.length<7){w=[...w,v];go()}})});out('A new point can have '+big1+' different sets of predecessors here (the empty set left out). With a point, all its predecessors must be in the set. For example a set with 3 must contain 1.'+(big1>24?' The first 24 are shown.':''))};t.button('Start again',()=>{w=[0,0,1];go()},t.row());t.say()('Tap a code to add the next label.');out=t.say();go()});
/* 5 take a point out and put it back */
widget('putback','Take one point out and put it back',t=>{const c=t.canvas(190);let [k,i,s]=(t.arg||'0,0,1,1,7:3:0').split(':'),out;i=+i;s=+s||0;const go=()=>{const g=c.clear(),w=wd(k),n=w.length;if(i>n)i=n;const L=ex(w),R=[...new Set(L.map(l=>l.filter(v=>v!==i).join()))];s=mod(s,R.length);const r=R[s].split(',').map(Number),D=cset(w[i-1]),lo=Math.max(0,...D.map(v=>pos(r,v))),ups=r.filter(v=>w[v-1]>>(i-1)&1),hi=ups.length?Math.min(...ups.map(v=>pos(r,v))):n,z=270/n;r.forEach((v,j)=>cel(g,30+j*z,60,z-12,36,v,D.includes(v)?'sand':ups.includes(v)?'lilac':'mist','ink',16));span(n).forEach(j=>{const okk=j>=lo&&j<hi;g.circle(24+j*z,78,6,okk?'teal':'rose','none');if(okk)g.text(24+j*z,112,'rank '+(j+1),'teal',10.5)});g.text(160,24,'point '+i+' is taken out','muted',13);const cnt=hi-lo,m=(lo+1+hi)/2;g.text(160,146,cnt+(cnt===1?' place':' places')+', mean rank '+rnd(m),'gold',16);const H=rk(w)[i-1],M=sum(L.map(l=>Math.max(0,...D.map(v=>pos(l,v)))))/L.length,S=sum(L.map(l=>{const u=span(n).map(v=>v+1).filter(v=>w[v-1]>>(i-1)&1);return u.length?Math.min(...u.map(v=>pos(l,v))):n+1}))/L.length;g.text(160,174,'2 · '+rnd(H,3)+' = '+rnd(M,3)+' + '+rnd(S,3),'ink',14);out('Shortened list '+(s+1)+' of '+R.length+'. Point '+i+' may stand after its last predecessor (yellow) and before its first successor (violet). All these places are equally likely. The line below is the average over all lists: twice the mean rank is the mean rank of the last predecessor plus that of the first successor.')};chooser(t,k,v=>{k=v;s=0;go()}).value=k;t.slider('Point',1,6,i,v=>{i=v;s=0;go()});t.button('Next list',()=>{s++;go()},t.row());out=t.say();go()});
/* 6 blocks one after the other */
flow('stack','Put blocks one after the other',['Three points: a before b, and c is free. There are 3 lists. For each of the two open pairs the smaller share is 1/3.','Put a second copy completely after the first one. Each point of copy 1 comes before each point of copy 2.','The lists of both copies are chosen freely: 3 · 3 = 9 lists. The shares inside a copy do not change.','A comparison between two copies is already decided. So the best question still leaves exactly 1/3.'],(i,g)=>{const B=(x,s,f)=>{g.rect(x,30,120,100,'white','line',8);g.node(x+36,106,'a',f,13);g.node(x+36,54,'b',f,13);g.line(x+36,93,x+36,67,f,2.4);g.node(x+86,80,'c',f,13);g.text(x+60,18,s,'muted',12.5)};B(20,'copy 1','teal');if(i>0){B(180,'copy 2','purple');g.arrow(144,80,176,80,'gold',3)}g.text(160,156,['3 lists, best share 1/3','every point of 1 before 2','3 · 3 = 9 lists','best share still 1/3'][i],'gold',15)},176);
/* 7 random times */
widget('times','Replace places by random times',t=>{const c=t.canvas(176);let s=+t.arg||1,out,cnt=0,S=[0,0,0,0,0];const w=wd('0,0,1,1,7');const go=()=>{const d=dice(s+11);d(5);const L=ex(w),one=()=>{const l=L[d(L.length)];let x=0;return[l,l.map(()=>x-=Math.log((d(100000)+1)/100001)),x-Math.log((d(100000)+1)/100001)]},[l,T,R]=one();for(let i=0;i<200;i++){const [a,b]=one();a.forEach((v,j)=>S[v-1]+=b[j]);cnt++}const g=c.clear(),X=v=>16+v*288/Math.max(R,1);g.line(16,70,304,70,'ink',1.6);g.line(X(R),50,X(R),90,'red',3);g.text(X(R)-4,40,'ceiling','red',12,'end');l.forEach((v,j)=>g.node(X(T[j]),70,v,HUE[v-1],11));g.text(160,108,'list: '+l.join(' '),'ink',14);const H=rk(w);g.text(160,136,'mean times  '+S.map(v=>rnd(v/cnt,1)).join('  '),'teal',13);g.text(160,158,'mean ranks  '+H.map(v=>rnd(v,1)).join('  '),'gold',13);out('The gaps between neighbours are independent random numbers with mean 1. So the point in place 4 has the mean time 4. After '+cnt+' random examples the mean times are close to the mean ranks.')};t.button('200 more examples',()=>{s++;go()},t.row());out=t.say();go()});
/* 8 removing a rival */
widget('rival','Take away a rival',t=>{const c=t.canvas(170);let k=t.arg||'0,0,1,1,7',out;const rem=(w,S)=>{const keep=span(w.length).filter(i=>!S.includes(i+1));return keep.map(i=>keep.reduce((a,j,q)=>a|(w[i]>>j&1)<<q,0))};const go=()=>{const g=c.clear(),w=wd(k),e=S=>ex(rem(w,S)).length,a=e([]),x=e([1]),y=e([2]),xy=e([1,2]);[['all points',x,a,'teal'],['without point 2',xy,y,'gold']].forEach(([s,u,v,f],i)=>{g.text(8,20+i*62,s,'ink',13.5,'start');g.rect(8,32+i*62,290,24,'mist','none',3);g.rect(8,32+i*62,290*u/v,24,f,'none',3);g.text(14,44+i*62,'1 is first: '+u+' of '+v+' = '+rnd(u/v,3),'white',13,'start')});g.text(160,154,x+' · '+y+' ≤ '+a+' · '+xy,x*y<=a*xy?'teal':'red',16);out('If a rival is taken away, the chance of point 1 to come first does not go down. In numbers: '+x*y+' is at most '+a*xy+'. This is positive association: two quantities that grow together are large together.')};t.pick('Order',names.map(n=>[n,WRD[n]]),v=>{k=v;go()}).value=k;out=t.say();go()});
/* 9 waiting for x */
widget('wait','How long until x comes?',t=>{const c=t.canvas(166);let q=+(t.arg||33),out;const go=()=>{const g=c.clear(),p=q/100;span(8).forEach(i=>{const v=p**i;g.rect(16+i*37,130-v*104,30,Math.max(1,v*104),i?'gold':'teal','none',2);g.text(31+i*37,145,i,'muted',12);g.text(31+i*37,121-v*104,rnd(v,2),'ink',11)});g.text(300,20,'mean at most '+rnd(1/(1-p),2),'red',14,'end');out('At each step x is chosen with a chance of at least '+rnd(1-p,2)+'. So after k steps x is still missing with a chance of at most '+rnd(p,2)+' to the power k. The bars add up to 1/(1 − '+rnd(p,2)+') = '+rnd(1/(1-p),2)+'. This is an upper bound for the mean rank of x.')};t.slider('Chance to miss, in percent',5,60,q,v=>{q=v;go()});out=t.say();go()});
/* 10 the gap bounds */
const g0=(u,v)=>Math.max(.6666,.44+.0938*Math.max(u,v),.387+.0735*(u+v));
widget('gap3','Three bounds for the next gap',t=>{const c=t.canvas(176);let [u,v]=(t.arg||'2:3').split(':').map(Number),out;const go=()=>{const g=c.clear(),A=[['0.6666',.6666],['0.44 + 0.0938 · max',.44+.0938*Math.max(u,v)],['0.387 + 0.0735 · sum',.387+.0735*(u+v)]],m=Math.max(...A.map(a=>a[1]));A.forEach(([s,x],i)=>{g.text(8,16+i*46,s,'ink',13,'start');g.rect(8,26+i*46,x*66,20,x===m?'gold':'mint','none',3);g.text(16+x*66,37+i*46,rnd(x,3),x===m?'gold':'muted',14,'start')});g.text(160,162,'next gap is at least '+rnd(m,3),'red',15);out('The two waiting times are '+u+' and '+v+'. The gap between the mean ranks of these two neighbours is at least the largest of the three numbers. Long waiting times force large gaps.')};t.slider('Waiting time of i',1,25,u,x=>{u=x;go()});t.slider('Waiting time of i + 1',1,25,v,x=>{v=x;go()});out=t.say();go()});
/* 11 a tail that falls fast */
widget('tail','A tail that is log-concave',t=>{const c=t.canvas(186);let [a,b]=(t.arg||'8:10').split(':').map(Number),out;const S=x=>Math.exp(-.35*x-.12*x*x);const go=()=>{const g=c.clear(),X=x=>24+x*70,Y=v=>140-v*118;g.line(24,140,310,140,'ink',1.2);let o=null;for(let x=0;x<=4;x+=.05){const p=[X(x),Y(S(x))];if(o)g.line(...o,...p,'teal',2.6);o=p}const u=a/10,v=b/10;[[u,'purple'],[v,'gold'],[u+v,'red']].forEach(([x,f])=>{g.line(X(x),140,X(x),Y(S(x)),f,2);g.circle(X(x),Y(S(x)),5,f);g.text(X(x),154,rnd(x,1),f,12)});g.text(300,18,rnd(S(u+v),3)+' ≤ '+rnd(S(u),3)+' · '+rnd(S(v),3)+' = '+rnd(S(u)*S(v),3),'ink',13.5,'end');let m=0,q=0;for(let x=0;x<14;x+=.001){m+=S(x)*.001;q+=2*x*S(x)*.001}g.text(300,40,'mean square '+rnd(q,3)+' ≤ 2μ² = '+rnd(2*m*m,3),'muted',12,'end');out('S(x) is the chance that a random length T is larger than x. The logarithm of S bends downwards. Then the chance to last a + b is at most the product of the chances for a and for b. So very long lengths are rare.')};t.slider('a in tenths',1,20,a,v=>{a=v;go()});t.slider('b in tenths',1,20,b,v=>{b=v;go()});out=t.say();go()});
/* 12 an area */
widget('area','Cut the product into thin steps',t=>{const c=t.canvas(170);let [A,T]=(t.arg||'7:4').split(':').map(Number),out;const go=()=>{const g=c.clear(),m=Math.min(A,T),z=16;span(m).forEach(s=>{const L=A+T-2*s-1;g.rect(14,20+s*z,L*z,z-2,HUE[s%6],'none',2);g.text(20+L*z,20+s*z+z/2,L,'muted',11.5,'start')});g.text(160,154,'sum '+sum(span(m).map(s=>A+T-2*s-1))+' = '+A+' · '+T,'gold',16);out('For s from 0 to the smaller number '+m+' the strip has the length A + T − 2s. Here each strip is measured in its middle. All strips together give exactly A · T = '+A*T+'.')};t.slider('A',1,9,A,v=>{A=v;go()});t.slider('T',1,8,T,v=>{T=v;go()});out=t.say();go()});
/* 13 fill the nearest distances */
widget('fill','Fill the nearest distances first',t=>{const c=t.canvas(186);let [M,a,s]=(t.arg||'67:15:1').split(':').map(Number),out;const go=()=>{const g=c.clear(),B=[];let r=M;while(r>0){B.push(Math.min(a,r));r-=a}const n=B.length,b=Math.min(28,280/(n+s));B.forEach((v,i)=>{const x=20+(i+s-1)*b;g.rect(x,130-v*3,b-3,v*3,'teal','none',2);g.text(x+b/2-1,144,i+s,'muted',Math.min(12,b*.6))});if(s===2)g.text(20+b/2,144,1,'muted',Math.min(12,b*.6));g.line(20,130-a*3,300,130-a*3,'gold',1.6,true);g.text(300,122-a*3,'at most '+a+'%','gold',12,'end');const m=sum(B.map((v,i)=>v/100*(i+s))),f=(2*s-1)*M/200+(M/100)**2/(2*a/100);g.text(160,168,'mean part '+rnd(m,3)+' ≥ '+rnd(f,3),'red',15);out('A total chance of '+M+'% must be shared among the distances '+s+', '+(s+1)+', '+(s+2)+', … Each distance can take at most '+a+'%. The mean distance is smallest if the nearest ones are filled first. The formula gives '+rnd(f,3)+', and this is never more than the true value '+rnd(m,3)+'.')};t.slider('Total chance in percent',5,100,M,v=>{M=v;go()});t.slider('Limit for each distance in percent',5,40,a,v=>{a=v;go()});t.pick('Distances start at',[[1,'1'],[2,'2']],v=>{s=+v;go()}).value=s;out=t.say();go()});
/* 14 distribution of a rank difference */
widget('diff','How far apart are two points?',t=>{const c=t.canvas(186);let [k,x,y]=(t.arg||'0,0,1,1,7:3:4').split(':'),out;x=+x;y=+y;const go=()=>{const g=c.clear(),w=wd(k),L=ex(w),n=w.length;x=Math.min(x,n);y=Math.min(y,n);if(x===y)y=x%n+1;const N=span(2*n-1).map(i=>L.filter(l=>pos(l,y)-pos(l,x)===i-n+1).length),m=Math.max(...N),b=280/(2*n-1);N.forEach((v,i)=>{const d=i-n+1,X=20+i*b;g.rect(X,130-v/m*100,b-3,Math.max(1,v/m*100),d<0?'gold':'teal','none',2);if(v)g.text(X+b/2,120-v/m*100,v,'ink',12);g.text(X+b/2,144,mn(d),'muted',12)});const mean=sum(N.map((v,i)=>v*(i-n+1)))/L.length;out('Of '+L.length+' lists: the number of lists for each distance from '+x+' to '+y+'. Green: '+y+' comes later. The mean distance is '+rnd(mean,3)+'. On each side of 0 the numbers a, b, c in a row satisfy b² ≥ a · c. This is the theorem of Kahn and Saks.')};chooser(t,k,v=>{k=v;go()}).value=k;t.slider('First point',1,6,x,v=>{x=v;go()});t.slider('Second point',1,6,y,v=>{y=v;go()});out=t.say();go()});
/* 15 the bound for the earlier neighbour */
const HF=(B,s,p=1/3)=>p*(1-B)**2/((1-B-p)*(1-s));
widget('early','A bound from the earlier neighbour',t=>{const c=t.canvas(176);let [B,s]=(t.arg||'0:0').split(':').map(Number),out;const go=()=>{const g=c.clear(),X=x=>24+x*24,Y=v=>140-(v-.4)*430;let o=null;for(let x=0;x<=11.1;x+=.2){const p=[X(x),Y(HF(x/100,s/100))];if(o)g.line(...o,...p,'teal',2.6);o=p}const cap=.5/(1-s/100);g.line(24,Y(cap),300,Y(cap),'red',1.6,true);g.text(300,Y(cap)-9,'1/(2(1 − σ)) = '+rnd(cap,3),'red',12.5,'end');const v=HF(B/100,s/100);g.circle(X(B),Y(v),6,'gold');g.line(24,140,300,140,'ink',1.2);g.text(162,156,'B in percent: '+B,'muted',12.5);out('H is at most '+rnd(v,3)+' · μ. Here B is the chance that u comes before x, and σ the same chance without v. For every B up to 1/9 the factor is at most '+rnd(cap,3)+'.')};t.slider('B in percent',0,11,B,v=>{B=v;go()});t.slider('σ in percent',0,20,s,v=>{s=v;go()});out=t.say();go()});
/* 16 flat, then geometric */
widget('flat','Flat first, then a geometric tail',t=>{const c=t.canvas(180);let [p,a,k]=(t.arg||'33:6:2').split(':').map(Number),out;const go=()=>{const g=c.clear();let kk=Math.min(k,Math.max(0,Math.floor(p/a)-1));const P=p/100,A=a/100,q=(P-(kk+1)*A)/(P-kk*A),S=span(300).map(i=>i<=kk?A:A*q**(i-kk));S.slice(0,14).forEach((v,i)=>{g.rect(16+i*21,130-v*1100,18,Math.max(1,v*1100),i<=kk?'teal':'gold','none',2);g.text(25+i*21,144,i+1,'muted',11)});const m=sum(S.map((v,i)=>v*(i+1))),f=P*P/A-kk*(P-(kk+1)*A/2);g.text(300,18,'total '+rnd(sum(S),3),'ink',13,'end');g.text(160,166,'mean part '+rnd(m,3)+' = '+rnd(f,3),'red',14.5);out('The first '+(kk+1)+' distances have the chance '+rnd(A,2)+' each. Then each is '+rnd(q,3)+' times the one before. The total is '+rnd(P,2)+'. Among all possible log-concave rows with this start it has the largest mean. The formula p²/a − k(p − (k+1)a/2) gives the same number.')};t.slider('Total p in percent',10,33,p,v=>{p=v;go()});t.slider('First chance a in percent',2,16,a,v=>{a=v;go()});t.slider('Extra equal places k',0,4,k,v=>{k=v;go()});out=t.say();go()});
/* 17 a concave curve is lowest at an end */
const GX=(x,l,s)=>{const t=1/3,c=2/3,d=(c-x)**2/2-t*t;return .5*(x+Math.sqrt(Math.max(0,2*d-2*l*t*t)))**2-l*t*(1-x)/(1-s)};
widget('ends','The smallest value is at an end',t=>{const c=t.canvas(176);let [l,m]=(t.arg||'40:12').split(':').map(Number),out;const go=()=>{const g=c.clear(),L=l/100,b=.07,F=x=>(1+L)*x+m*GX(x,L,0),V=span(41).map(i=>F(b*i/40)),lo=Math.min(...V),hi=Math.max(...V),X=x=>24+x/b*280,Y=v=>136-(v-lo)/(hi-lo||1)*96;let o=null;V.forEach((v,i)=>{const p=[X(b*i/40),Y(v)];if(o)g.line(...o,...p,'purple',2.8);o=p});g.line(24,146,304,146,'ink',1.2);[[0,'ξ = 0'],[b,'ξ = b']].forEach(([x,s])=>{g.circle(X(x),Y(F(x)),6,F(x)<=lo+1e-9?'red':'teal');g.text(x?300:28,162,s,'muted',12.5,x?'end':'start')});g.text(160,18,'values at the ends: '+rnd(F(0),3)+' and '+rnd(F(b),3),'ink',13);out('The curve bends downwards. So no value between the ends is smaller than both ends. It is enough to test two points. Here λ = '+rnd(L,2)+', μ = '+m+' and b = 0.07.')};t.slider('λ in hundredths',0,100,l,v=>{l=v;go()});t.slider('μ',4,24,m,v=>{m=v;go()});out=t.say();go()});
/* 18 the bound for the later neighbour */
const LATE=n=>{const c=2/3,r=1-c/n,ld=Math.log(1.602),A=((1+r)/2+r/ld)*(1+(1-n)/(6.5*c))/n,B=r*(1-1.602*r)/ld;return[A,B]};
widget('late','A bound from the later neighbour',t=>{const c=t.canvas(176);let [n,q]=(t.arg||'100:120').split(':').map(Number),out;const go=()=>{const g=c.clear(),N=8/9+(n/100)/9,[A,B]=LATE(N),mk=q/100,F=x=>{const [a,b]=LATE(x);return a-b*mk},X=x=>30+(x-8/9)*9*270,top=1.3758-.3295*mk,lo=top-.12,Y=v=>140-(v-lo)/.15*110;let o=null;span(61).forEach(i=>{const x=8/9+i/540,p=[X(x),Y(F(x))];if(o)g.line(...o,...p,'teal',2.6);o=p});g.line(30,Y(top),300,Y(top),'red',1.8,true);g.text(30,Y(top)-10,'1.3758 − 0.3295 · μ/K = '+rnd(top,4),'red',12.5,'start');g.circle(X(N),Y(F(N)),6,'gold');g.line(30,146,300,146,'ink',1.2);g.text(30,160,'ν = 8/9','muted',12);g.text(300,160,'ν = 1','muted',12);out('W/K is at most '+rnd(F(N),4)+' for ν = '+rnd(N,3)+' and μ/K = '+rnd(mk,2)+'. The red line is the simple bound of the paper. The curve stays below it for each ν between 8/9 and 1.')};t.slider('ν from 8/9 to 1, in percent of the way',0,100,n,v=>{n=v;go()});t.slider('μ/K in hundredths',70,154,q,v=>{q=v;go()});out=t.say();go()});
/* 19 the mark */
widget('mark','The chance of a special start',t=>{const c=t.canvas(166);let m=+t.arg||18,out;const go=()=>{const g=c.clear(),F=m=>{const p=2/3/(m+1.967);return p*(2/3-p)},X=x=>20+(x-9)*17,Y=v=>130-v*2600;span(17).forEach(i=>{const x=i+9;g.rect(X(x),Y(F(x)),13,130-Y(F(x)),x===m?'gold':x>18?'rose':'teal','none',2);if(x%3===0)g.text(X(x)+6,144,x,'muted',11.5)});g.line(20,Y(.021),310,Y(.021),'red',1.6,true);g.text(306,Y(.021)-9,'0.021','red',12,'end');const p=2/3/(m+1.967);g.text(306,18,'p = '+rnd(p,4)+',  p(2/3 − p) = '+rnd(F(m),4),'ink',13,'end');out('If the next child has the label m = '+m+', the chance that a list starts with x and then a point outside the named ones is at least '+rnd(F(m),4)+'. '+(m<19?'This is more than 0.021.':'But labels from 19 on were already excluded.'))};t.slider('Label m of the next child',9,25,m,v=>{m=v;go()});out=t.say();go()});
/* 20 the caps */
widget('caps','Upper bounds for mean ranks',t=>{const c=t.canvas(170);let k=+(t.arg||0),out;const T=[['always: n + 1.8',[8.8,9.8,10.8],'red'],['next child is late',[8.65,9.3,null],'gold'],['and all above x',[7.91,8.56,9.26],'teal']];const go=()=>{const g=c.clear();[7,8,9].forEach((n,j)=>g.text(150+j*62,14,'label '+n,'muted',12.5));T.forEach(([s,V,f],i)=>{const on=i<=k;g.text(8,44+i*40,s,on?'ink':'line',11.5,'start');V.forEach((v,j)=>cel(g,150+j*62-24+(i===0?0:0),32+i*40,50,26,v==null?'none':v,on?SOFT[[4,1,0][i]]:'white',on?'ink':'line',14))});g.text(160,158,'the largest gain: '+rnd(8.8-T[k][1][0],2)+' for label 7','muted',12.5);out(['This bound holds for each label: the mean rank is at most n + 1.8.','If there is no second child of x up to the label, one gets smaller bounds.','If in addition all points from label 3 on are above x, the bounds are even smaller. Smaller bounds make the later tests stronger.'][k])};t.slider('Row',1,3,k+1,v=>{k=v-1;go()});out=t.say();go()});
/* 21 the opening tree */
flow('opening','The first five labels',['Labels 1 and 2 are the only points without predecessors. Label 3 has only the predecessor 1.','Label 4 could have the code 1, 2, 3, 5 or 7. The codes 2, 3, 5 and 7 are excluded by tests. So its code is 1.','Label 5 could have the code 1, 2, 3, 5, 7, 9, 11, 13 or 15. Only 2, 3, 5 and 7 are left.','Each of the four remaining words is treated in its own part of the paper.'],(i,g)=>{const C=(x,y,s,f,c='ink')=>cel(g,x-13,y-12,26,24,s,f,c,13);g.text(8,22,'1, 2, 3','muted',12.5,'start');[0,0,1].forEach((v,j)=>C(96+j*36,22,v,'mint'));if(i>0){g.text(8,72,'label 4','muted',12.5,'start');[1,2,3,5,7].forEach((v,j)=>{C(96+j*36,72,v,v===1?'teal':'rose',v===1?'white':'ink');if(v!==1)g.line(84+j*36,82,108+j*36,62,'red',2)})}if(i>1){g.text(8,122,'label 5','muted',12.5,'start');[1,2,3,5,7,9,11,13,15].forEach((v,j)=>{const ok=[2,3,5,7].includes(v);C(76+j*28,122,v,ok?'teal':'rose',ok?'white':'ink');if(!ok)g.line(66+j*28,132,86+j*28,112,'red',2)})}if(i>2)g.text(160,164,'0,0,1,1 and then 2, 3, 5 or 7','gold',15)},184);
/* 22 deadlines */
widget('due','Deadlines and blocks',t=>{const c=t.canvas(200);let D=(t.arg||'1,1,3,4').split(',').map(Number),out;const E=4;const go=()=>{const g=c.clear(),z=60;span(E+1).forEach(j=>{g.rect(8+j*z,20,z-14,30,'mint','none',3);g.text(8+j*z+(z-14)/2,35,'slot '+(j+1),'ink',11.5);if(j<E)g.node(8+(j+1)*z-7,35,'•','gold',6)});D.forEach((d,i)=>{const y=66+i*24;g.text(4,y+8,String(i+1),HUE[i],14,'start');g.rect(16,y,Math.max(4,d*z-22),16,HUE[i],'none',3);d>4?g.text(d*z-28,y+8,'due '+d,'white',11.5,'end'):g.text(d*z-2,y+8,'due '+d,'muted',11.5,'start')});const S=[...D].sort((a,b)=>a-b),B=S.slice(1).map((v,i)=>v-S[i]);g.text(160,180,'block lengths: 1, then '+B.join(', '),'gold',14);out('The gold dots are the outside points in their fixed order. A named point may stand in each slot up to its deadline: the slot before its first outside successor. Sorted deadlines '+S.join(', ')+' cut the slots into blocks. '+(S[0]===1?'':'In the paper the smallest deadline is always 1.'))};span(4).forEach(i=>t.slider('Deadline of point '+(i+1),1,5,D[i],v=>{D[i]=v;go()}));out=t.say();go()});
/* 23 items into slots */
const CH=(n,k)=>{if(k<0||n<k)return 0;let r=1;for(let i=1;i<=k;i++)r=r*(n-k+i)/i;return Math.round(r)},Br=(r,z)=>r?CH(z+r-1,r):1;
widget('places','Put r ordered items into z slots',t=>{const c=t.canvas(206);let [r,z]=(t.arg||'2:3').split(':').map(Number),out;const go=()=>{const g=c.clear(),A=[],rec=(a,l)=>{if(a.length===r){A.push(a);return}for(let s=l;s<z;s++)rec([...a,s],s)};rec([],0);const cols=A.length>10?3:A.length>5?2:1,per=Math.min(8,Math.ceil(A.length/cols)),w=300/cols;A.slice(0,per*cols).forEach((a,i)=>{const x=10+Math.floor(i/per)*w,y=8+(i%per)*23,u=Math.min(18,(w-14)/Math.max(1,r+z-1));let p=0;for(let s=0;s<z;s++){a.forEach((q,j)=>{if(q===s){cel(g,x+p*u,y,u-2,18,j+1,HUE[j],'white',11);p++}});if(s<z-1){g.circle(x+p*u+u/2-1,y+9,3.4,'gold');p++}}});g.text(160,196,'B = '+Br(r,z)+(A.length>per*cols?' (first '+per*cols+' shown)':''),'red',15);out(r+' items in a fixed order, '+z+' slots. The dots separate the slots. The number of ways is the binomial coefficient of '+(z+r-1)+' over '+r+', which is '+Br(r,z)+'. '+(z===0&&r?'With no slot there is no way.':''))};t.slider('Items r',0,5,r,v=>{r=v;go()});t.slider('Slots z',0,6,z,v=>{z=v;go()});out=t.say();go()});
/* 24 mean place of an item in a block */
widget('inblock','Mean place inside a block',t=>{const c=t.canvas(150);let [r,z,k]=(t.arg||'2:4:1').split(':').map(Number),out;const go=()=>{k=Math.min(k,r);const g=c.clear(),A=[],rec=(a,l)=>{if(a.length===r){A.push(a);return}for(let s=l;s<z;s++)rec([...a,s],s)};rec([],0);const m=sum(A.map(a=>k+a[k-1]))/A.length,f=k+k*(z-1)/(r+1),n=r+z-1,u=290/n;span(n).forEach(i=>cel(g,15+i*u,40,u-3,28,i+1,'mist','muted',12));g.arrow(15+(m-.5)*u,100,15+(m-.5)*u,72,'red',3);g.text(160,122,'mean place '+rnd(m,3)+' = '+k+' + '+k+' · '+(z-1)+'/'+(r+1),'gold',15);g.text(160,18,'places in the block, with '+(z-1)+' outside points','muted',12.5);out('Item '+k+' of '+r+' stands on average in place '+rnd(m,3)+' of this block. The '+(z-1)+' outside points are spread evenly over the '+(r+1)+' gaps. We averaged over all '+A.length+' ways and got the same as the formula: '+rnd(f,3)+'.')};t.slider('Items r',1,4,r,v=>{r=v;go()});t.slider('Slots z',1,6,z,v=>{z=v;go()});t.slider('Item number k',1,4,k,v=>{k=v;go()});out=t.say();go()});
/* 25 the event E */
widget('marked','A start with an outsider in place 2',t=>{const c=t.canvas(160);let k=+(t.arg||0),out;const L=[['1','•','2','3'],['1','2','•','3'],['2','1','•','3'],['1','3','2','•']];const go=()=>{const g=c.clear();L.forEach((l,i)=>{l.forEach((v,j)=>cel(g,40+j*48,10+i*34,42,28,v,i===k?(v==='•'?'gold':'teal'):'mist',i===k?'white':'ink',15));g.text(262,24+i*34,i===0?'yes':'no',i===0?'teal':'red',14)});out(['Point 1 is first and an outsider (•) is second. This start is counted.','Point 1 is first, but the second place holds the named point 2. Not counted.','The first place holds 2. Not counted.','Second is the named point 3. Not counted.'][k])};t.slider('Example',1,4,k+1,v=>{k=v-1;go()});out=t.say();go()});
/* 26 two squares over two weights */
widget('csq','Two squares over two weights',t=>{const c=t.canvas(160);let [x,y,a]=(t.arg||'5:3:60').split(':').map(Number),out;const go=()=>{const g=c.clear(),A=a/100,v=x*x/A+y*y/(1-A),m=(x+y)**2;let o=null;for(let q=.12;q<=.9;q+=.01){const w=x*x/q+y*y/(1-q),p=[20+(q-.1)*340,Math.max(8,130-(w-m)*.7)];if(o)g.line(...o,...p,'teal',2.4);o=p}g.line(20,130,300,130,'red',1.6,true);g.text(300,144,'(x + y)² = '+m,'red',12.5,'end');g.circle(20+(A-.1)*340,Math.max(8,130-(v-m)*.7),6,'gold');g.text(24,144,'value '+rnd(v,1),'gold',14,'start');out('x²/α + y²/(1 − α) is never smaller than (x + y)², whatever the weight α is. This is the inequality of Cauchy and Schwarz. So one can get rid of the unknown α. Equality holds for α = x/(x + y) = '+rnd(x/(x+y),2)+'.')};t.slider('x',1,9,x,v=>{x=v;go()});t.slider('y',1,9,y,v=>{y=v;go()});t.slider('α in percent',12,88,a,v=>{a=v;go()});out=t.say();go()});
/* 27 mean of 1/S */
widget('inv','One over a mean',t=>{const c=t.canvas(150);let S=(t.arg||'1,2,6').split(',').map(Number),out;const go=()=>{const g=c.clear(),m=sum(S)/3,q=sum(S.map(v=>1/v))/3,X=v=>20+v*30,Y=v=>120-v*92;let o=null;for(let v=.95;v<=9;v+=.1){const p=[X(v),Y(1/v)];if(o)g.line(...o,...p,'line',2);o=p}g.poly(S.map(v=>[X(v),Y(1/v)]),'mint','teal',1.6,.6);g.circle(X(m),Y(q),6,'gold');g.circle(X(m),Y(1/m),6,'red');g.text(306,20,'mean of 1/S = '+rnd(q,3),'gold',13.5,'end');g.text(306,40,'1/(mean of S) = '+rnd(1/m,3),'red',13.5,'end');out('The curve 1/S bends upwards. So the mean of the values 1/S (gold) lies above the curve at the mean of S (red). This is Jensen’s inequality.')};S.forEach((s,i)=>t.slider('S'+dn(i+1),1,9,s,v=>{S[i]=v;go()}));out=t.say();go()});
/* 28 coefficients */
widget('signs','Is it positive for every z?',t=>{const c=t.canvas(176);let C=(t.arg||'3,-1,2').split(',').map(Number),out;const go=()=>{const g=c.clear(),F=z=>C[0]+C[1]*z+C[2]*z*(z-1)/2,V=span(8).map(F),m=Math.max(1,...V.map(Math.abs));V.forEach((v,z)=>{const h=v/m*70,x=16+z*37;g.rect(x,h>=0?92-h:92,30,Math.max(1,Math.abs(h)),v>0?'teal':'red','none',2);g.text(x+15,h>=0?82-h:102-h,mn(v),'ink',11.5);g.text(x+15,170,'z='+z,'muted',11)});const plain=C[0]>0&&C[1]>=0&&C[2]>=0,n=[C[0]+C[1],C[1]+C[2],C[2]],sh=n[0]>0&&n[1]>=0&&n[2]>=0;out('F(z) = '+C[0]+' + ('+mn(C[1])+') · z + '+C[2]+' · z(z − 1)/2. '+(plain?'No coefficient is negative and the first is positive. So F is positive for every z.':'There is a negative coefficient. Split: z = 0 gives '+mn(C[0])+'. With z = 1 + y the coefficients become '+n.map(mn).join(', ')+'. '+(C[0]>0&&sh?'Both parts are fine, so F is positive for every z.':'This does not decide it yet. One must split again, or F is really not positive somewhere.')))};t.slider('First coefficient',1,9,C[0],v=>{C[0]=v;go()});t.slider('Coefficient of z',-6,6,C[1],v=>{C[1]=v;go()});t.slider('Coefficient of z(z − 1)/2',0,9,C[2],v=>{C[2]=v;go()});out=t.say();go()});
/* 29 add up partial sums */
widget('partial','Each allowed vector is counted once',t=>{const c=t.canvas(176);let [a,b]=(t.arg||'3:2').split(':').map(Number),out;const N=[[1,2,0,1],[0,1,3,0],[2,0,1,1]];const go=()=>{const g=c.clear();N.forEach((r,i)=>r.forEach((v,j)=>cel(g,40+j*56,18+i*46,50,40,v,i<=a-1&&j<=b?'teal':'mist',i<=a-1&&j<=b?'white':'ink',17)));const s=sum(N.slice(0,a).map(r=>sum(r.slice(0,b+1))));g.text(296,86,s,'gold',26);g.text(296,110,'sum','muted',12);out('Each cell holds the number of orders with one value of L. We need the sum over all cells that are not larger in both directions. Adding first along the rows and then along the columns gives all these sums at once. Here the sum is '+s+'.')};t.slider('Rows',1,3,a,v=>{a=v;go()});t.slider('Columns',1,4,b+1,v=>{b=v-1;go()});out=t.say();go()});
/* 30 remove and add points */
flow('tidy','Tidy up a counterexample',['Suppose some order is a counterexample. It may start with points that must come first.','Take away each point that is forced to be the very first. No open comparison is lost. Now at least two points can be first.','Put a chain of 20 points on top. They come last in a fixed order. No chance and no rank below changes.'],(i,g)=>{if(i===0){g.node(90,150,'a','gold',12);g.node(90,116,'b','gold',12);g.line(90,138,90,128,'ink',2)}const Y=i===0?[84,46]:[130,80];[[60,Y[0],'c'],[120,Y[0],'d'],[60,Y[1],'e'],[120,Y[1],'f']].forEach(([x,y,s])=>g.node(x,y,s,'teal',12));g.line(60,Y[0]-12,60,Y[1]+12,'ink',2);g.line(120,Y[0]-12,120,Y[1]+12,'ink',2);if(i===0){g.line(90,104,62,Y[0]+12,'ink',2);g.line(90,104,118,Y[0]+12,'ink',2)}if(i===2)span(5).forEach(j=>{g.circle(90,54-j*11,4,'purple')});g.text(220,90,['forced start (gold)','two possible starts','20 more points on top'][i],'gold',14)},170);
/* films */
const CC={teal:'#007769',purple:'#6947ae',gold:'#b95b0a',red:'#b53e4b',line:'#aebec8',mist:'#e9eef3',white:'#ffffff',mint:'#c6eae0',lilac:'#ddd2f4',sand:'#fae7b9',rose:'#f6d3d3',ink:'#192c43'};
clip('question','One good question',220,[[6,'Three tasks. Task 1 must come before task 3. Task 2 is free. The true order is hidden.',(g,s)=>{[['1',110,150],['3',110,60],['2',250,105]].forEach(([t,x,y])=>{g.disc(x,y,22,CC.teal);g.text(x,y,t,20,CC.white)});if(s>1.5)g.line([[110,126],[110,84]],CC.gold,4)}],
 [6,'Three lists are possible: 1 2 3, 1 3 2 and 2 1 3.',(g,s)=>[[1,2,3],[1,3,2],[2,1,3]].forEach((l,i)=>{if(s>i*.9)l.forEach((v,j)=>{g.box(120+j*56,20+i*62,46,46,CC.mist,CC.line);g.text(143+j*56,43+i*62,v,22,CC.ink)})})],
 [7,'Ask: does 1 come before 2? "Yes" leaves two lists, "no" leaves one. The smaller share is one third.',(g,s)=>[[1,2,3],[1,3,2],[2,1,3]].forEach((l,i)=>{const yes=i<2;l.forEach((v,j)=>{const on=v<3&&s>1.5;g.box(90+j*56,20+i*62,46,46,on?(yes?CC.teal:CC.gold):CC.mist,CC.line);g.text(113+j*56,43+i*62,v,22,on?CC.white:CC.ink)});if(s>1.5)g.text(310,43+i*62,yes?'yes':'no',20,yes?CC.teal:CC.gold)})],
 [6,'The conjecture says: each order that is not finished has a question with a smaller share of at least one third.',(g,s)=>{g.box(60,80,280,50,CC.mist,CC.line);g.box(60,80,280*Math.min(1,s/2)/3,50,CC.gold,CC.gold);g.line([[60+280/3,64],[60+280/3,146]],CC.red,3);g.text(60+280/3,166,'one third',16,CC.red)}]]);
clip('method','How the computer test works',220,[[7,'Suppose there is a counterexample. Then certain quantities must have a negative or zero mean.',(g,s)=>{['mean rank too large?','reversed too often?','special start too rare?'].forEach((t,i)=>{if(s>i*1.2){g.box(60,26+i*58,280,44,CC.mist,CC.line);g.text(200,48+i*58,t,17,CC.ink)}})}],
 [6,'Add them with fixed positive weights. The mean of the total score cannot be positive.',(g,s)=>{[90,60,40].forEach((w,i)=>g.box(110,40+i*50,w*Math.min(1.8,s/1.5),34,[CC.teal,CC.gold,CC.purple][i],CC.white));if(s>3)g.text(320,110,'mean ≤ 0',20,CC.red)}],
 [7,'Now sort all lists into groups. In one group the points outside keep their order. Only the few named points move.',(g,s)=>{for(let r=0;r<3;r++)for(let k=0;k<6;k++){const named=k===((r+Math.floor(s))%5)||k===((r+Math.floor(s)+2)%6);g.disc(90+k*44,50+r*56,15,named?CC.teal:CC.gold)}}],
 [7,'For each group a computer adds up the scores. The sum is a polynomial that is positive for all group sizes.',(g,s)=>{for(let k=0;k<8;k++)if(s>k*.4)g.box(50+k*38,180-20-k*16,30,20+k*16,CC.teal,CC.white)}],
 [6,'If each group has a positive sum, the mean is positive, too. That is impossible. So there is no counterexample of this kind.',(g,s)=>{g.text(200,80,'mean ≤ 0',26,CC.gold);g.text(200,130,'mean > 0',26,CC.teal);if(s>2)g.line([[110,150],[290,60]],CC.red,5)}]]);
window.OTHER05={ex,wd,cset,ideal,pos,prob,rk,free,g0,HF,GX,LATE,CH,Br,WRD,sum,span};
})();
