(() => {
'use strict';
const grid=(g,w,h,d,x,y)=>{
  for(let i=0;i<=w;i++)g.line(x+i*d,y,x+i*d,y+h*d,'line',1);
  for(let j=0;j<=h;j++)g.line(x,y+j*d,x+w*d,y+j*d,'line',1);
};
const trace=(g,p,n,d,x,y)=>{
  p.slice(0,n+1).forEach(([u,v],j)=>{
    if(j)g.line(x+d*p[j-1][0],y+d*p[j-1][1],x+d*u,y+d*v,'teal',3);
    g.circle(x+d*u,y+d*v,j===0||j===n?5:3,j===n?'gold':'teal');
  });
};
const signature=(g,s,x=36,y=148,dy=30)=>{
  const stack=[],arcs=[];
  [...s].forEach((c,j)=>{
    const h=y-dy*j;
    g.text(x-18,h,c,c==='0'?'muted':'ink',13);
    g.line(x-5,h,x+13,h,c==='0'?'line':'ink',c==='0'?1:3);
    if(c==='1')stack.push([j,h]);
    if(c==='2'){
      const [a,b]=stack.pop(),q=x+28+(j-a)*8;
      g.path('M'+(x+13)+' '+b+' H'+q+' V'+h+' H'+(x+13),arcs.length%2?'purple':'teal',3);
      arcs.push([a,j]);
    }
    if(c==='3'){g.line(x+13,h,x+30,h,'gold',3);g.circle(x+30,h,4,'gold')}
  });
  g.line(x,y+9,x,y-dy*(s.length-1)-9,'muted',1,true);
};
const chart=(g,data,i,title,fmt,base=0,top=Math.max(...data),start=0,step=1)=>{
  let x=j=>25+j*270/(data.length-1),y=v=>138-88*(v-base)/(top-base);
  g.text(160,19,title,'ink',14);
  g.line(22,139,300,139);g.line(22,139,22,40);
  data.forEach((v,j)=>{
    if(j)g.line(x(j-1),y(data[j-1]),x(j),y(v),'teal',2);
    g.circle(x(j),y(v),i===j?5:2.7,i===j?'gold':'teal');
    if(j===0||j===data.length-1||j===i&&j>1&&j<data.length-2)g.text(x(j),158,start+step*j,'ink',12);
  });
  g.text(160,178,fmt,'muted',12);
};
const times=[[243,127],[550,267],[1233,571],[2703,1249],[5589,2291],[11717,4835],[24935,9192],[55287,19474],[116575,40086],[242157,78084],[497411,143891]];
const work=[71,130,233,366,548,766,1044,1320,1603,1837,2011,2134,1997,1367,685,231];
window.paperScenes={
  walk:{title:'Try a return to a used vertex',last:5,draw(i,g){
    const p=[[0,2],[1,2],[1,1],[2,1],[2,2]];
    grid(g,3,3,42,97,14);trace(g,p,Math.min(i,4),42,97,14);
    if(i===5){g.arrow(176,98,148,98,'red');g.circle(139,98,9,'none','red',2)}
    g.text(160,165,i===5?'Occupied vertex · reject':i+' steps  ·  '+(i+1)+' sites','ink',14);
    return ['Begin at a fixed origin.','One step right visits a new vertex.','A turn is allowed.','Move right into another unoccupied site.','A downward move reaches the fifth distinct vertex.','A left turn uses a new edge but reaches the second vertex again. This move is illegal.'][i];
  }},
  box:{title:'A walk spanning ten by eight cells',last:6,draw(i,g){
    const p=[[0,2],[2,2],[2,0],[6,0],[6,4],[4,4],[4,8],[8,8],[8,5],[10,5]],all=[p[0]];
    for(const [a,b] of p.slice(1)){
      let [x,y]=all[all.length-1];while(x!==a||y!==b){x+=Math.sign(a-x);y+=Math.sign(b-y);all.push([x,y])}
    }
    const n=[0,4,8,14,18,22,all.length-1][i],q=all.slice(0,n+1);
    grid(g,10,8,17,75,22);
    const xs=q.map(v=>v[0]),ys=q.map(v=>v[1]);
    g.rect(75,22+Math.min(...ys)*17,Math.max(...xs)*17,(Math.max(...ys)-Math.min(...ys))*17,'none','gold',0);
    trace(g,all,n,17,75,22);
    g.text(160,174,'Current spans   '+Math.max(...xs)+' × '+(Math.max(...ys)-Math.min(...ys)),'ink',13);
    return 'After '+n+' moves, read the extreme coordinates of the visited sites. The full example has '+(all.length-1)+' moves, above the lower bound of 18.';
  }},
  rectangles:{title:'Which rectangles fit in nine steps?',last:3,draw(i,g){
    const w=i+1;
    for(let u=1;u<=4;u++){
      g.text(32,29+u*29,'W '+u,'ink',12);
      for(let l=1;l<=8;l++){
        const x=45+l*29,ok=l>=u&&l+u<=9;
        if(u===1)g.text(x,21,l,'muted');
        g.rect(x-12,17+u*29,24,24,ok?(u===w?'teal':'mint'):'mist');
        g.text(x,29+u*29,ok?(l===u?'1':'2'):'–',u===w&&ok?'white':'ink',12);
      }
    }
    g.text(160,171,'Columns give L · entries give multiplicity','muted',12);
    return 'For width '+w+' take lengths '+w+' through '+(9-w)+'. Each nonsquare counts twice to include the rotated box. Straight walks have zero width and are omitted here.';
  }},
  cuts:{title:'Read a cut from the bottom',last:2,draw(i,g){
    const s=['030010230','300000012','102001002'][i];
    signature(g,s,53,158,17);
    g.text(215,43,'Signature','muted',13);g.text(215,70,s,'ink',18);
    g.text(215,113,(2-i)+' free','gold',15);g.text(215,141,(i===2?2:1)+' paired arc'+(i===2?'s':''),'teal',14);
    return ['The two orange stubs end freely. Positions five and seven have to meet.','Only the bottom strand leads to a free endpoint. The top two marks pair.','Both pairs are prescribed. No strand on this side ends freely.'][i];
  }},
  kink:{title:'Move the cut past one vertex',last:5,draw(i,g){
    const cases=[[0,0,0,0],[0,0,1,0],[0,0,1,1],[1,0,0,1],[1,0,0,0],[1,1,0,0]],s=cases[i];
    const p=[[69,82],[160,17],[249,82],[160,142]];
    g.path('M198 7 V46 H121 V153','muted',1.5);
    p.forEach(([x,y],j)=>g.line(160,82,x,y,s[j]?j<2?'teal':'gold':'line',s[j]?5:1));
    g.circle(160,82,6,'ink');
    g.text(160,171,(s[0]+s[1])+' incoming  ·  '+(s[2]+s[3])+' outgoing','ink',14);
    return ['Unused site. The line can pass this vertex without occupying it.','A single new output may start an endpoint when permitted by the signature.','Occupy both new edges and prescribe their future connections.','Continue one incoming edge through a turn.','Only a free strand can end at this site.','Two matching incoming ends meet. No space remains for another edge.'][i];
  }},
  polynomial:{title:'Shift before adding',last:2,draw(i,g){
    const a=[0,0,1,0,3,0,0],b=[0,0,0,0,2,0,1],z=a.map((v,j)=>i===0?v:(a[j-2]||0)+(i===2?b[j]:0));
    z.forEach((v,j)=>{const x=35+j*41;g.rect(x-12,133-24*v,24,24*v,'teal');if(i===2&&b[j])g.rect(x-12,133-24*b[j],24,24*b[j],'gold');g.text(x,148,j,'ink',13);if(v)g.text(x,121-24*v,v,'ink',13)});
    g.line(13,133,301,133);g.text(160,174,'Number of occupied edges','muted',13);
    return ['One partial walk has length two. Three have length four.','Insert two new edges. Each bar moves two positions right.','Gold shows counts already at the target. The new totals are three at length four and four at length six.'][i];
  }},
  splice:{title:'Insert two new crossings',last:2,draw(i,g){
    const a=['1002','0012','1200'][i],b=['1212','1122','1122'][i];
    signature(g,a,40,128,31);signature(g,b,209,128,31);g.arrow(120,82,162,82);
    g.text(68,160,a);g.text(236,160,b);
    return ['Insert between the old pair. Each old end now has its own new partner.','Insert below the old pair. The outside arc must surround the inside one.','Insert above the old pair. Reflection gives the same nested output.'][i];
  }},
  access:{title:'Reachable arcs at an insertion',last:4,draw(i,g){
    const arcs=[[17,51,26],[63,300,93],[74,139,40],[210,282,54],[226,270,29]];
    arcs.forEach(([x,y,h],j)=>{const col=i===j?([1,2,3].includes(j)?'teal':'red'):'line';g.path('M'+x+' 119 v-'+h+' H'+y+' v'+h,col,j===i?4:2)});
    g.line(12,119,305,119);g.path('M161 119 V139 H187 V119','gold',4);g.text(174,162,'Insert here','ink',13);
    return ['The isolated arc is beyond the outer enclosure.','The enclosing arc can be reached from inside.','This neighbour is visible on the left.','The near arc on the right is also accessible.','The deeper right arc would require crossing its enclosing arc. Three targets were possible.'][i];
  }},
  free:{title:'An insertion beside a free end',last:3,draw(i,g){
    const s=['3','12','123','132'][i];
    signature(g,s,92,135,48);g.text(226,83,s,'ink',23);g.text(226,115,s.includes('3')?'One free':'No free','muted',13);
    return ['One free strand is exposed at the cut.','A single insertion pairs with the free strand.','Insert two. One takes the old partner and the upper one is free.','Alternatively the inner mark stays free, with the other two paired around it.'][i];
  }},
  timings:{title:'New CPU time divided by old',last:10,draw(i,g){
    const ratios=times.map(([a,b])=>b/a),percent=(100*ratios[i]).toFixed(1);
    chart(g,ratios,i,'N = '+(41+2*i)+'   ·   '+percent+'% of the old time','Maximum step count',.25,.55,41,2);
    return 'Table 1 gives '+times[i][1].toLocaleString('en-AU')+' seconds versus '+times[i][0].toLocaleString('en-AU')+' seconds. Time saved is '+(100-Number(percent)).toFixed(1)+'%.';
  }},
  residues:{title:'Recover an integer below 20',last:2,draw(i,g){
    const selected=[];
    for(let v=0;v<20;v++){
      const ok=i===0||v%4===1&&(i===1||v%5===3);
      if(ok)selected.push(v);
      const x=44+58*(v%5),y=23+38*Math.floor(v/5);
      g.rect(x-23,y-14,46,28,ok?'teal':'mist');g.text(x,y,v,ok?'white':'muted',14);
    }
    g.text(160,167,selected.length+' possible value'+(selected.length===1?'':'s'),'ink',14);
    return ['One unknown integer below 4 × 5.','Remainder 1 modulo 4 leaves five candidates.','Remainder 3 modulo 5 singles out 13. Larger coprime moduli work the same way.'][i];
  }},
  loads:{title:'The cost of each width',last:15,draw(i,g){
    chart(g,work,i,'Width '+(20+i)+'   ·   '+work[i].toLocaleString('en-AU')+' CPU-hours','Rectangle width',0,2200,20);
    return 'Table 3 reports aggregate time over all cores. The peak at width 31 corresponds to 2,134 CPU-hours.';
  }},
  growth:{title:'Ratios of successive exact counts',last:6,draw(i,g){
    const c=[1.1107224538074655e31,2.9442884996760677e31,7.802379607777973e31,2.06797849568187e32,5.479527817642859e32,1.4521421672415758e33,3.84732723164455e33,1.0194710293557466e34],r=c.slice(1).map((v,j)=>v/c[j]);
    chart(g,r,i,'c('+(73+i)+') / c('+(72+i)+')   ≈   '+r[i].toFixed(6),'Length of longer walk',2.648,2.653,73);
    return 'If only the exponential factor were present this ratio would be constant. The power and parity corrections can shift each finite ratio.';
  }},
  metrics:{title:'Three distances on a two-step turn',last:2,draw(i,g){
    const p=[[72,126],[72,38],[160,38]];
    const data=[[2,1,'End distance²'],[4,9,'Gyration²'],[6,6,'Monomer distance²']];
    g.line(...p[0],...p[1],'teal',4);g.line(...p[1],...p[2],'teal',4);g.line(...p[0],...p[2],'gold',2,true);
    p.forEach((a,j)=>{g.circle(...a,7,i===2&&j===1?'purple':'ink');g.text(a[0]-15,a[1]-10,j,'ink',14)});
    if(i===1){g.circle(101.33,67.33,5,'purple');p.forEach(a=>g.line(...a,101.33,67.33,'purple',1.5,true))}
    g.text(240,79,data[i][0]+' / '+data[i][1],'ink',19);g.text(160,163,data[i][2],'ink',14);
    return ['The endpoint vector has components 1 and 1, so its squared length is 2.','The three unordered squared distances sum to 1 + 1 + 2 = 4. Divide by 3². Purple marks the centre of mass.','Squared distances to both ends total 2 + 2 + 2 = 6 across three vertices. Divide by twice the number of vertices.'][i];
  }},
  fit:{title:'Table 4 means and predicted values',last:5,draw(i,g){
    const a=[[274.78,748.8],[274.92,739.1],[276.79,744],[276.419,742.86],[276.17,742.99],[276.30,743.34]];
    const b=[[276.04,743.5],[276.63,745.2],[276.58,745.6],[276.72,745.7],[276.70,745.78],[276.70,745.64]];
    const x=v=>43+(v-274)*64,y=v=>139-(v-738)*8;
    g.line(43,139,303,139);g.line(43,139,43,22);g.line(43,y(750),303,y(750),'gold',2,true);g.line(x(277.752),139,x(277.752),20,'gold',2,true);
    [a,b].forEach((arr,k)=>arr.forEach(([u,v],j)=>g.circle(x(u),y(v),i===j?5:2.5,k?'purple':'teal')));
    g.text(19,79,'γ','ink',16);g.text(160,156,'Critical point','ink',13);g.text(160,177,'L = '+(2*i)+'  ·  order 2 (teal), order 3 (purple)','muted',12);
    return 'Gold lines mark the polygon estimate and predicted exponent. The dots show enlarged differences among group means, without error bars. See Figure 8 for the individual fits.';
  }},
  relation:{title:'Cancellation in equation (12)',last:2,draw(i,g){
    const c=.771182,d=.1081975,e=.339043;
    const terms=[246/91*d/c,-2*e/c,.5];let v=0;
    terms.forEach((term,j)=>{
      const y=31+j*41;
      g.line(160,y-16,160,y+16,'line');
      if(j>i)return;
      g.rect(160+Math.min(0,term*154),y-12,Math.abs(term*154),24,term>0?'teal':'purple');
      g.text(term>0?39:262,y,(term>0?'+':'')+term.toFixed(6),'ink',13);v+=term;
    });
    g.text(160,162,'Running sum   '+v.toFixed(8),'ink',15);
    return ['Scale the gyration ratio by 246/91.','Subtract twice the monomer ratio. The sum is close to minus one half.','Add one half. The small residual uses rounded input values, so it can differ slightly from the paper’s reported fit.'][i];
  }}
};
})();
