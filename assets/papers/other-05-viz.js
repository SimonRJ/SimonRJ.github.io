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
