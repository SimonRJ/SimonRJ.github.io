(() => {
'use strict';
const wheel = (n,x=160,y=86,r=64) => Array.from({length:n},(_,j)=>[x+r*Math.sin(j*2*Math.PI/n), y-r*Math.cos(j*2*Math.PI/n)]);
const pairs = n => Array.from({length:n},(_,i)=>Array.from({length:i},(_,j)=>[j,i])).flat();
window.paperScenes={
  neighbours:{title:'The view from v',last:3,draw(i,g){
    const p=wheel(8,160,92,75);
    for(const [j,k] of pairs(8)){
      const same=(k<4)===(j<4), edge=(j+k)%3===0||k-j===1;
      if(i===0 || same && (i===2&&k<4 || i===3&&j>=4))g.line(...p[j],...p[k],edge?'red':'#3f6c9e',i===0?1:2,!edge);
    }
    p.forEach((pos,j)=>{
      if(i<2)g.line(160,92,...pos,j<4?'red':'#3f6c9e',2.5,j>=4);
      g.circle(...pos,6,j<4?'red':'#3f6c9e');
    });
    g.circle(160,92,12,'ink');g.text(160,92,'v','white',14);
    return ['A small illustration. Solid red pairs are edges, dashed blue pairs are absent.','Group the other eight vertices by the colour of their link to v.','Look inside the red group. Four mutually red neighbours would give a red five with v.','Now inside the blue group. One solid red pair suffices to stop these four making a blue five with v.'][i];
  }},
  degrees:{title:'Split the other vertices',last:5,draw(i,g){
    const n=i===0?50:i===1?49:46, d=i<2?24:19+i, q=n-1-d;
    g.text(160,27,'Order '+n+'  ·  centre excluded','ink',16);
    g.rect(13,61,d*6,36,'red');g.rect(13+d*6,61,q*6,36,'#3f6c9e');
    g.text(13+3*d,79,d+' neighbours','white',13);g.text(13+6*d+3*q,79,q+' others','white',13);
    g.text(160,125,'Maximum on either side   24','muted');
    g.text(160,154,q>24?'Impossible':'Degree correction   '+d*(2*d-n)/2,'ink',15);
    return i===0?'Even filling the red side to 24 leaves 25 on the blue side.':i===1?'At order 49 both sides have to be full.':'At 46 vertices the two counts sum to 45. Put d = '+d+' into d(d − 23).';
  }},
  triples:{title:'A single triple in (1.2)',last:3,draw(i,g){
    const p=[[160,22],[66,122],[254,122]], e=pairs(3);
    e.forEach(([j,k],a)=>g.line(...p[j],...p[k],a<i?'teal':'line',3,a>=i));
    p.forEach((q,j)=>{g.circle(...q,15,'ink');g.text(...q,i===3?'−1':i===1&&j===2?'+1':'0','white',13)});
    g.text(160,164,'Contribution   '+[0,'+1',0,'−3'][i],'ink',16);
    return ['With no edges there is nothing to count in either induced graph.','At the isolated vertex the opposite edge lies in its dual neighbourhood.','At the centre the other two vertices have no edge. At the ends the other two are on different sides.','Every vertex sees an edge in its positive neighbourhood. Each contributes minus one.'][i];
  }},
  overlap:{title:'Reconstruct Figure 1',last:4,draw(i,g){
    const p=[[90,33],[230,33],[160,96],[46,96],[274,96],[95,153],[225,153]];
    const edges=[[0,1],[0,2],[0,3],[1,2],[1,4]];
    edges.forEach(([j,k],a)=>{if(i>=(a===0?0:a<3?1:2))g.line(...p[j],...p[k],a===0?'ink':a<3?'teal':'purple',3)});
    if(i===4){g.path('M46 110 Q160 149 274 110','gold',2);[2,3,4].forEach(j=>g.line(...p[j],...p[5],'gold',2,true))}
    p.forEach((a,j)=>{if(i<[0,0,1,1,2,3,3][j])return;g.circle(...a,15,j<2?'ink':j===3?'teal':j===4?'purple':'mist');g.text(...a,['a','b','K','B','A','L₁','L₂'][j],j<2||j===3||j===4?'white':'ink',14)});
    return ['Fix the edge ab. Each remaining circle will stand for a set of vertices.','The neighbours of a are b, K and B.','The neighbours of b are a, K and A. Count the overlap K just once.','Those seeing neither centre are split into L₁ and L₂.','Orange marks pairs yet to test between regions. The solver also checks the internal choices for L₁.'][i];
  }},
  marks:{title:'Discard seven, keep one',last:7,draw(i,g){
    for(let j=0;j<8;j++){
      const x=46+j%4*76,y=37+Math.floor(j/4)*60;
      g.circle(x,y,20,j<i?'mist':'teal');g.text(x,y,j+1,j<i?'muted':'white',15);
      if(j<i)g.line(x-14,y+12,x+14,y-12,'red',2);
    }
    g.text(160,152,(8-i)+' suitable '+(i===7?'mark remains':'marks remain'),'ink',15);
    return 'Worst case for eight suitable markings. Each deletion so far has removed a useful one. Even seven such deletions cannot remove all eight.';
  }},
  multiplicity:{title:'How a point is counted',last:4,draw(i,g){
    for(let j=0;j<4;j++){
      const x=46+j*76;g.rect(x-27,20,54,50,j<i?'mint':'mist');g.text(x,45,'A'+(j+1),'ink',14);
      if(j<i)g.line(x,70,160,108,'teal');
    }
    g.circle(160,110,11,'gold');g.text(160,147,'Set hits  '+i+'     Pair hits  '+i*(i-1)/2,'ink',15);
    return 'This point contributes '+(2*i-i*(i-1)/2)+'/3 to the inclusion–exclusion lower bound and '+(i?1:0)+' to the union. The lower bound never overcounts it.';
  }},
  clauses:{title:'Ten pairs, two conditions',last:3,draw(i,g){
    const p=wheel(5,160,75,60);
    pairs(5).forEach(([j,k],a)=>g.line(...p[j],...p[k],i===0?'line':i===1||i===2&&a?'red':'#3f6c9e',2.5));
    p.forEach(a=>g.circle(...a,6,'ink'));
    g.text(160,161,['Undecided','All red','Both colours','All blue'][i],'ink',15);
    return ['Each pair becomes one binary choice.','The clause asking for a missing edge fails.','One blue edge is enough to break this red five. Other five-sets still need checks.','The clause asking for a red edge fails.'][i];
  }},
  shapes:{title:'Guaranteed small subgraphs',last:3,draw(i,g){
    if(i===0){
      const p=[[92,24],[228,24],[228,162],[92,162]];
      for(let j=0;j<4;j++)g.line(...p[j],...p[(j+1)%4],'teal',3);
      g.line(...p[0],...p[2],'teal',3);
      p.forEach(a=>g.circle(...a,7,'ink'));
      return 'Four vertices and five edges give two triangles sharing a diagonal.';
    }
    g.text(160,24,'Five vertices · ten pairs','ink',16);
    for(let j=0;j<10;j++){
      const x=46+57*(j%5),y=63+45*Math.floor(j/5);
      g.rect(x-20,y-17,40,34,j===9?'sand':'mint');
      g.text(x,y,j!==9?'✓':i===1?'?':i===2?'0':'1',j===9?'ink':'teal',16);
    }
    g.text(160,159,['','Nine fixed · one free','B₁ · last pair absent','B₂ · last pair present'][i],'ink',14);
    return ['','Each tick represents a prescribed edge or non-edge. The drawing in the paper gives the actual adjacencies.','One possibility is to leave the remaining pair unjoined.','The order-24 extension test can force the last pair to be joined.'][i];
  }},
  phases:{title:'Follow the feasible cases',last:3,draw(i,g){
    ['≈ 12 million','15,248','17','0'].forEach((s,j)=>{g.rect(10,7+44*j,300,36,j===i?'teal':'mist');g.text(24,25+44*j,['Overlaps','Phase 1','Phase 2','Phase 3'][j],j===i?'white':'ink',14,'start');g.text(296,25+44*j,j<=i?s:'…',j===i?'white':'ink',14,'end')});
    return ['Begin with the compatible overlaps from the sufficient list.','Resolve even the cases that initially exceeded the time limit.','Add an extra vertex to the feasibility test. Only 17 cases survive.','Requiring one more vertex rules out all 17.'][i];
  }}
};
})();
