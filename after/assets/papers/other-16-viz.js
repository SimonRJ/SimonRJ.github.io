'use strict';
window.paperScenes = {
  lattice: {title:'Six possible rules',last:5,draw(i,g){
    const sets=['∅','{1}','{2}','{1, 2}'], coords=[[160,160],[64,92],[256,92],[160,24]];
    const mask=[0,1,3,5,7,15][i];
    for(const [a,b] of [[0,1],[0,2],[1,3],[2,3]])g.line(...coords[a],...coords[b]);
    coords.forEach(([x,y],j)=>{
      const on=mask>>j&1,top=on&&!coords.some((_,k)=>k!==j&&(j&k)===j&&(mask>>k&1));
      g.rect(x-34,y-18,68,36,top?'teal':on?'mint':'mist',on?'teal':'line',10);
      g.text(x,y,sets[j],top?'white':'ink',16)
    });
    return ['No true inputs.','Only the empty set is true.','All subsets of {1} are true.','Swap the two labels to get a new rule.','Two incomparable peaks. Both require the empty set.','The top forces every input to be true.'][i]+' Dark green marks the maximal true sets.';
  }},
  orbit:{title:'Six permutations, three images',last:5,draw(i,g){
    const p=['123','132','213','231','312','321'][i];
    for(let j=0;j<3;j++){
      const x=57+103*j;
      g.circle(x,28,19,j?'mist':'teal');g.text(x,28,j+1,j?'ink':'white',16);
      g.circle(x,129,19,j+1===+p[0]?'teal':'mist');g.text(x,129,j+1,j+1===+p[0]?'white':'ink',16);
    }
    [2,1,0].forEach(j=>g.arrow(57+j*103,50,57+(+p[j]-1)*103,106,j?'muted':'teal',j?1.5:3));
    g.text(160,170,'{1}   →   {'+p[0]+'}','ink',17);
    return 'Permutation '+p+' sends the marked singleton to {'+p[0]+'}. Each image occurs twice.';
  }},
  connect:{title:'Assign entire components together',last:3,draw(i,g){
    const a=i&1?'gold':'teal',b=i&2?'gold':'teal';
    for (let x of [61,161,261])g.line(x,47,161,149,'line',2,true);
    g.line(61,47,161,47,a,3);
    ['12','23','4'].forEach((s,j)=>{g.circle(61+100*j,47,27,j===2?b:a);g.text(61+100*j,47,'{'+s.split('').join(',')+'}','white',14)});
    g.text(111,93,'share {2}',a);g.circle(161,149,23,'ink');g.text(161,149,'∅','white',16);
    return 'Both sides contain ∅. The first two peaks must agree because {2} is outside the common family. Peak {4} can choose either side independently.';
  }},
  slices:{title:'From a diamond to four choices',last:3,draw(i,g){
    const pts=[[160,24],[75,93],[245,93],[160,162]];
    for(const [a,b] of [[0,1],[0,2],[1,3],[2,3]])g.line(...pts[a],...pts[b]);
    pts.forEach(([x,y],j)=>{
      const active=[[1,2],[3],[0],[0,1,2,3]][i].includes(j);
      g.rect(x-40,y-18,80,36,active?'teal':'mist','line',7);
      g.text(x,y,['00   U','10   χ','01   υ','11   L'][j],active?'white':'ink',16)
    });
    return ['Choose the two middle slices. Neither has to contain the other.','Both bits present. L must fit inside the intersection.','Neither bit present. U must cover the union.','The four slices now determine a single function.'][i];
  }},
  flood:{title:'A component search',last:7,draw(i,g){
    const xy=[[34,61],[74,110],[122,62],[150,147],[186,49],[220,95],[284,136]];
    const col=j=>j>=i?'mist':j<4?'teal':j<6?'purple':'gold';
    for(let [a,b] of [[0,1],[1,2],[1,3],[4,5]])g.line(...xy[a],...xy[b],b<i?col(a):'line',3);
    xy.forEach(([x,y],j)=>{g.circle(x,y,16,col(j),'line');g.text(x,y,j+1,j<i?'white':'ink')});
    const n=+(i>0)+(i>4)+(i>6);
    g.text(160,15,'Components found   '+n,'ink',15);
    return ['Choose an unmarked vertex.','Start at vertex 1.','Follow the edge to 2.','From 2 we can reach 3.','Mark 4 too. This component is exhausted.','5 starts a new component.','6 is reachable from 5.','7 has no neighbours. It forms the third component.'][i];
  }},
  cores:{title:'How much can one chip do?',last:9,draw(i,g){
    for(let j=0;j<300;j++)g.rect(21+j%30*9.3,18+Math.floor(j/30)*12,7.5,9,j<30*(i+1)?'teal':'mist','none',1);
    g.text(160,162,30*(i+1)+' cores   ×   450 MHz','ink',15);
    return 'At 4.061 cycles per result, this many active cores would give about '+(30*(i+1)*.45/4.061).toFixed(2)+' billion results a second before other delays.';
  }},
  modulus:{title:'Check the remainder digit by digit',last:6,draw(i,g){
    const chunks='286386577668298411128469151667598498812366'.match(/.{6}/g);
    let rem=0;
    chunks.forEach((s,j)=>{
      if(j<=i)rem=(rem*1000000+Number(s))%210;
      const x=13+75*(j%4),y=12+42*Math.floor(j/4);
      g.rect(x,y,69,35,j===i?'teal':j<i?'mint':'mist');
      g.text(x+34.5,y+18,s,j===i?'white':'ink',14)
    });
    g.rect(13,120,294,38,'sand');g.text(160,139,'Remainder mod 210   =   '+rem,'ink',16);
    return i===6?'The last remainder is 6. Adding or removing 210 would leave it unchanged.':'Multiply the previous remainder by a million and add the next six digits. Reduce modulo 210.';
  }},
  risk:{title:'The example fault model',last:5,draw(i,g){
    const hrs=[0,10000,20000,30000,40000,47000][i];
    g.line(38,12,38,151);g.line(38,151,304,151);
    for(const p of [0,10,20])g.text(32,151-p*6,p+'%','muted',12,'end');
    const x=h=>38+256*h/47000,y=h=>151-600*(1-Math.exp(-h*.000005));
    for(let h=1000;h<=47000;h+=1000)g.line(x(h-1000),y(h-1000),x(h),y(h),h<=hrs?'teal':'line',2.5);
    g.circle(x(hrs),y(hrs),5,'gold');g.text(165,171,hrs.toLocaleString('en-AU')+' FPGA hours');
    return 'Probability of one or more upsets at the illustrative rate is '+((1-Math.exp(-hrs*.000005))*100).toFixed(2)+'%.';
  }}
};
