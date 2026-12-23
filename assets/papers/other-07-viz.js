/* Original illustrations for the near-transversal argument. Equal labels denote equal colours. */
'use strict';
(() => {
  const palette=['teal','purple','gold','red','ink'];
  function label(g,x,y,value,tone='ink',radius=11) {
    g.circle(x,y,radius,tone);
    g.text(x,y+0.5,String(value),'white',Math.min(13,radius+2));
  }
  function link(g,a,b,tone='line',width=2,dashed=false) {
    g.line(a[0],a[1],b[0],b[1],tone,width,dashed);
  }
  function ring(n,cx,cy,r,angle=0) {
    return Array.from({length:n},(_,i)=>[cx+r*Math.cos(angle+i*2*Math.PI/n),cy+r*Math.sin(angle+i*2*Math.PI/n)]);
  }
  function square(g,x,colours,names,on,tones) {
    const v=[[x-40,41],[x+40,41],[x+40,125],[x-40,125]];
    const tags=[[x,22],[x+61,83],[x,146],[x-61,83]];
    v.forEach((p,j)=>{
      const active=on.includes(j);
      link(g,p,v[(j+1)%4],active?tones[j]:'line',active?5:1.8,!active);
      g.text(...tags[j],colours[j],active?'ink':'muted',13);
    });
    v.forEach((p,j)=>label(g,...p,names[j],on.includes(j)||on.includes((j+3)%4)?'ink':'muted',13));
  }
  function ribbon(g,col,y,caption) {
    const width=260/col.length;
    col.forEach((c,j)=>g.rect(30+j*width,y,width-1.5,16,c));
    g.text(160,y-12,caption,'ink',13);
  }
  window.paperScenes={
    latin:{title:'From cells to matching edges',last:4,draw(i,g){
      const choice=[0,1,3,2];
      const y=r=>34+37*r;
      for(let r=0;r<4;r++) {
        for(let c=0;c<4;c++){
          const s=(r+c)%4, chosen=r<i&&c===choice[r];
          g.rect(6+37*c,y(r)-17,34,34,chosen?palette[s]:'mist');
          g.text(23+37*c,y(r),s,chosen?'white':'muted',16);
        }
      }
      for(let r=0;r<i;r++){
        const c=choice[r],s=(r+c)%4;
        g.line(194,y(r),290,y(c),palette[s],3.6,r===3);
        const t=r===3 ? .3 : .67;
        label(g,194+96*t,(1-t)*y(r)+t*y(c),s,palette[s],9);
      }
      g.text(194,10,'Row','muted',12);g.text(290,10,'Col','muted',12);
      for(let r=0;r<4;r++){
        label(g,194,y(r),r);label(g,290,y(r),r);
      }
      g.text(160,174,['Addition modulo 4','Symbol 0','Symbols 0, 2','Symbols 0, 2, 1','Symbol 1 repeats'][i],i===4?'red':'ink',14);
      return ['Read a cell as an edge joining its row to its column.','Row 0 meets column 0 at symbol 0.','Row 1 and column 1 produce a different symbol.','Row 2 meets column 3 at symbol 1. Three cells pass all tests.','The spare row 3 and column 2 meet at 1. The dashed edge would repeat the purple symbol.'][i];
    }},
    steiner:{title:'From triples to coloured edges',last:4,draw(i,g){
      for(let c=0;c<3;c++) {
        const x=38+c*47;
        g.text(x,18,'ABC'[c],palette[c],15);
        for(let r=0;r<3;r++){
          const y=52+46*r;
          if(r<i&&c<2)g.line(x,y,x+47,y,palette[r],4);
          label(g,x,y,3*c+r+1,r<i?palette[r]:'muted',13);
        }
      }
      g.arrow(154,98,181,98);
      for(let r=0;r<3;r++){
        const y=52+46*r;
        if(r<i)g.line(207,y,297,y,palette[r],4);
        label(g,207,y,r+1);label(g,297,y,r+4);
        if(r<i)label(g,252,y,r+7,palette[r]);
      }
      g.text(252,18,'Projected edges','muted',12);
      if(i===4)g.text(160,174,'3 edges · 9 distinct points','teal',14);
      return ['Take the nine points of a three-by-three affine plane. Lines are triples. Sort the points by column.','The triple 1, 4, 7 becomes the edge 1–4 with colour 7.','The next edge avoids both old endpoints and the old colour.','All three rows give disjoint triples. Only these three lines of the plane are shown.','Lifting the rainbow matching back uses each point once. This small example even has a perfect matching.'][i];
    }},
    blocks:{title:'A hidden two-by-two table',last:3,draw(i,g){
      for(let r=0;r<6;r++)for(let c=0;c<6;c++){
        const b=((r>=3)+(c>=3))%2, symbol=b*3+(r+c)%3;
        const x=9+26*c+(c>=3?3:0),y=13+26*r+(r>=3?3:0);
        g.rect(x,y,24,24,b?'sand':'mint','none',3);
        g.text(x+12,y+12,i===0?symbol:b,'ink',13);
      }
      if(i>=2)for(let r=0;r<6;r++)g.circle(21+r*26+(r>=3?3:0),25+r*26+(r>=3?3:0),10,'none','teal',1.7);
      const lines=[['Six symbols','0, 1, 2','3, 4, 5'],['Block symbols','0  0  0','1  1  1'],['Row sum  3','Column sum  3','Total  6 ≡ 0'],['All colours','Total  3 ≡ 1','Conflict']][i];
      lines.forEach((t,j)=>g.text(245,54+37*j,t,i===3&&j===2?'red':'ink',14));
      return ['Use the lower three symbols on the two diagonal blocks and the upper three elsewhere.','Replace each symbol by its block number. Every entry now equals row block plus column block modulo two.','Any selection using every row and column has even block sum. A diagonal illustrates this parity.','Using each of the six symbols would require three ones, an odd block sum.'][i];
    }},
    switcher:{title:'Change only the closing colour',last:3,draw(i,g){
      for(let j=0;j<2;j++){
        const on=i===0?[0,1,2]:i===1?[0,1,2,3]:(j+i)%2?[0,2]:[1,3];
        square(g,79+162*j,['1','2','3',j?'d':'c'],['w','x','y','z'],on,['teal','purple','gold',j?'red':'ink']);
      }
      g.text(160,171,['Same three colours','Different closing edges','M₁   ·   1, 2, 3, c','M₂   ·   1, 2, 3, d'][i],'ink',14);
      return ['Follow the same ordered colours around three sides of each square.','The closing edges have different colours c and d.','Take vertical edges on the left and horizontal edges on the right.','Reverse both choices. Each vertex stays covered and the only palette change is c to d.'][i];
    }},
    edge:{title:'Same palette, different endpoints',last:3,draw(i,g){
      for(let j=0;j<2;j++){
        const on=i===0?[0]:i===1?[0,1,2,3]:i-2===j?[1,3]:[2];
        square(g,79+162*j,['c','d′','b','d'],['u','v','x','w'],on,['ink','purple','gold','teal']);
      }
      g.text(160,171,['Two inputs of colour c','Opposite edges have colour b','Accept pair 1   ·   d, d′, b','Accept pair 2   ·   d, d′, b'][i],'ink',13);
      return ['The two top edges specify candidate pairs of endpoints.','The three other edges of each square have the same colours in this illustration.','Cover the first pair with its two side edges. Take the bottom edge of the second square.','Swap roles. All four lower vertices stay covered, as do the same three colours.'][i];
    }},
    template:{title:'A small assignment template',last:4,draw(i,g){
      const edges=[[0,2],[0,1],[1,3]],pick=[[],[2,0,1],[2,0,1],[0,1,3],[0,1,3]][i];
      const tx=j=>50+110*j,bx=j=>32+85*j;
      edges.forEach((a,j)=>a.forEach(k=>g.line(tx(j),43,bx(k),132,pick[j]===k?'teal':'line',pick[j]===k?5:1.5)));
      for(let j=0;j<3;j++)label(g,tx(j),43,'X'+(j+1),'ink',15);
      for(let j=0;j<4;j++)label(g,bx(j),132,['Y₁','Y₂','Z₁','Z₂'][j],j<2?'teal':i&&!pick.includes(j)?'muted':'gold',15);
      g.text(160,10,'Three local absorbers','ink',13);g.text(74,166,'Fixed','teal');g.text(244,166,'Choice','ink');
      return ['Illustration with m = 1. The three tasks must cover both fixed pairs and one candidate.','If Z₁ is selected, give it to X1.','The remaining two tasks can cover Y₁ and Y₂. Each accepted pair is used once.','If Z₂ is selected instead, the assignments shift along the chain.','The same template handles both selections. The lemma supplies a bounded degree even when m is large.'][i];
    }},
    menu:{title:'One request activates one switch',last:3,draw(i,g){
      for(let j=1;j<=3;j++){
        const x=80*j-26,active=i===j;
        g.line(x,42,x,76,active?'gold':'line',active?4:1.5,!active);
        g.line(x+28,42,x+28,76,active?'purple':'line',active?4:1.5,!active);
        g.line(x,42,x+28,42,'muted',1.8,true);
        for(const dx of [0,28]){
          g.circle(x+dx,42,5,active?'ink':'line');
          g.circle(x+dx,76,5,'teal');
        }
        g.text(x+14,19,'Pair '+j,active?'teal':'muted');
        g.rect(x-13,120,54,27,active?'teal':'mist','line');
        g.text(x+14,134,'S'+j,active?'white':'ink');
        if(active)g.arrow(x+14,119,285,86,'teal',2);
        else g.arrow(x+14,119,x+14,86,'muted',2);
      }
      g.text(285,52,'Spare','ink',12);g.circle(275,76,5,i?'teal':'line');g.circle(295,76,5,i?'teal':'line');
      g.text(160,169,'Three choices shown out of 100','muted',12);
      return i?'The two side colours serve pair '+i+'. Switch S'+i+' now covers the spare pair. All other switches stay local.':'Each switch can cover the pair directly above it or the common spare pair. Select a request by advancing the frame.';
    }},
    path:{title:'Exchange two edges for three',last:4,draw(i,g){
      const x=j=>25+54*j;
      const tags=['d₁','0','d₂','0','d₃'];
      for(let j=0;j<5;j++){
        const active=j%2?i<3:i>0&&j<=2*i-2;
        g.line(x(j),84,x(j+1),84,active?(j%2?'ink':palette[j/2]):'line',active?5:2,!active);
        g.text(x(j)+27,59,tags[j],active?'ink':'muted',14);
      }
      ['u','x₁','x₂','x₃','x₄','v'].forEach((a,j)=>label(g,x(j),84,a,j===0||j===5?'gold':'ink',13));
      g.text(160,133,['2 identity edges','First candidate','Two candidate links','3 rainbow edges','6 endpoints covered'][i],'ink',15);
      return ['Four inner vertices are paired by colour 0. The outer two are free.','Consider a new first edge from u. Its colour d₁ must be available.','The middle link uses a second fresh colour. These are proposed edges while the old pairing is still shown.','Replace both identity edges and include the final link to v.','The odd positions along the path form a perfect matching on these six vertices.'][i];
    }},
    cycle:{title:'Two matchings on eight vertices',last:3,draw(i,g){
      const p=ring(8,101,92,70,Math.PI/8);
      p.forEach((a,j)=>{
        const show=i===1||((i===0||i===3)?j%2===1:j%2===0);
        link(g,a,p[(j+1)%8],show?(j%2?'ink':palette[j/2]):'line',show?5:2,!show);
      });
      p.forEach(a=>g.circle(...a,6,'white','ink'));
      ['d','d₁','d₂','d₃'].forEach((s,j)=>{
        const on=i===1||i===2;
        g.line(213,41+34*j,245,41+34*j,on?palette[j]:'ink',5);
        g.text(270,41+34*j,on?s:'0','ink',15);
      });
      return ['Start with four disjoint edges of the identity colour.','The intervening edges have four different colours, including the requested d.','Take the other alternating half. It covers the same eight vertices.','Return to identity mode to release d and its three companion colours.'][i];
    }},
    chain:{title:'Compose three exchanges',last:3,draw(i,g){
      const names=['c','a','b','d'];
      for(let j=0;j<3;j++)g.line(38+81*j,64,119+81*j,64,i===3-j?'gold':'line',4);
      names.forEach((s,j)=>label(g,38+81*j,64,s,j===3-i?'muted':palette[j],16));
      const used=names.filter((s,j)=>j!==3-i);
      g.text(160,18,'Colours on a three-edge detour','muted');
      g.text(160,111,'Used once','ink');
      used.forEach((s,j)=>label(g,103+57*j,147,s,palette[names.indexOf(s)],15));
      return ['The three switches initially spend c, a and b, alongside their private palettes.','Free b by using d on the last link.','Move the unused position to a by switching a to b.','Switch c to a. Both middle colours are restored. The combined exchange substitutes d for c.'][i];
    }},
    expand:{title:'Two growing neighbourhoods',last:4,draw(i,g){
      const p=ring(16,160,93,76,Math.PI);
      for(let j=0;j<16;j++)link(g,p[j],p[(j+1)%16],'line',2);
      p.forEach((a,j)=>{
        const left=Math.min(j,16-j)<=i,right=Math.abs(8-j)<=i;
        g.circle(...a,left||right?8:5,left&&right?'gold':left?'teal':right?'purple':'line');
      });
      g.text(160,73,'Radius '+i,'ink',15);
      g.text(160,97,(1+2*i)+' of 16 each','ink',13);
      g.text(160,120,i===4?'Overlap':'Disjoint',i===4?'teal':'muted');
      return i<4?'Start at opposite vertices of this illustrative cycle. Each coloured ball includes every point within '+i+' steps.':'Each ball contains nine of sixteen vertices. They must intersect. The gold points give meeting places for paths.';
    }},
    rotate:{title:'Three calls with two random parts each',last:3,draw(i,g){
      const rows=[['Free A','B₁','C₁'],['A₁','Free B','C₂'],['A₂','B₂','Free C']];
      for(let j=0;j<3;j++){
        g.text(82+j*83,18,'ABC'[j],'muted');
        g.text(15,49+40*j,j+1,'ink');
        rows[j].forEach((s,k)=>{
          const active=i>j;
          g.rect(43+83*k,32+40*j,77,33,active?(j===k?'sand':'mint'):'mist');
          g.text(82+83*k,49+40*j,s,active?'ink':'muted',14);
        });
      }
      g.text(160,166,'Gold = arbitrary remainder','ink',13);
      return ['Take two disjoint samples per column. The remaining vertices in that column form its free part.','Use random B₁ and C₁ to support any suitable remainder in A.','The second matching uses new samples in A and C to cover an arbitrary B part.','Every set is used only once. The union of the three matchings is still a matching.'][i];
    }},
    addition:{title:'Where the unused pair goes',last:4,draw(i,g){
      const u='line',m='teal',a='purple',t='gold',v='ink';
      const rows=[
        [u,u,u,u,u,u,u,u,u,u,u,u],
        [m,m,m,m,m,m,u,u,u,u,u,u],
        [m,m,m,m,m,m,m,u,u,u,u,u],
        [m,m,m,m,m,m,m,a,a,t,t,u],
        [m,m,m,m,m,m,m,a,a,v,v,u]
      ][i];
      ribbon(g,rows,41,'Rows');
      ribbon(g,rows,90,'Columns');
      ribbon(g,rows.map(c=>c===t?u:c),139,'Permanent colours spent');
      g.text(160,173,rows.filter(c=>c!==u&&c!==t).length+' permanent edges','ink',13);
      return ['An illustrative budget for twelve rows. Positions in each strip count resources.','A large rainbow matching spends six of each resource.','The extra-colour stage adds one edge. Five row and column slots remain.','Purple marks permanent additions. Gold marks two temporarily paired slots that still need distinct colours.','Absorption rematches the gold slots using fresh colours. Eleven edges leave one unused position per strip.'][i];
    }},
    balance:{title:'Check Figure 6 by counting edges',last:3,draw(i,g){
      const id=[23,19,43,24][i],rb=[24,30,6,24][i];
      g.text(160,20,['Before the move','Exchange 4 for 6','Exchange 24 for 24','Exchange 19 for 18'][i],'ink',15);
      [['Identity',id,'teal'],['Rainbow',rb,'purple']].forEach(([s,n,c],j)=>{
        g.text(15,58+55*j,s,'ink',13,'start');
        g.text(303,58+55*j,n,c,15,'end');
        for(let a=0;a<n;a++)g.rect(15+6.5*a,71+55*j,5,15,c,'none',1);
      });
      g.text(160,165,'Total '+(id+rb),'ink',14);
      return ['Count just the blocks involved in the exchange.','Two new vertices and two old spares enter the six provisional edges. Some colours will repeat until the next trade.','Flip the six four-edge blocks. Eighteen rainbow colours must be recovered.','The rainbow count is unchanged. One extra identity pair has appeared and two new vertices are spare.'][i];
    }},
    gain:{title:'Two local improvements',last:4,draw(i,g){
      const states=[[0,0,0],[1,-9,10],[1,-9,10],[1,-8,9],[1,-8,9]];
      const [s,r,d]=states[i];
      g.text(160,20,'Changes from the initial state','ink',14);
      const entries=[['Pairs taken',s],['Rainbow size',r],['Identity size',d]];
      entries.forEach(([name,v],j)=>{
        const y=57+32*j;
        g.text(8,y,name,'ink',13,'start');g.line(186,y-11,186,y+11,'muted');
        if(v)g.rect(186+Math.min(0,v)*7,y-7,Math.abs(v)*7,14,v<0?'gold':'teal');
        g.text(305,y,(v>0?'+':'')+v,'ink',14,'end');
      });
      g.text(160,163,'Score change   10 × '+s+' '+(r<0?'−':'+')+' '+Math.abs(r)+' = '+(10*s+r),'teal',14);
      return ['The score pays ten for a supplied pair and one for a rainbow edge.','Claim 6 accepts a pair but loses nine rainbow edges.','The gain of ten identity edges offsets the rainbow loss and covers the extra pair.','Claim 7 can trade one identity edge for one rainbow edge without changing the number of pairs covered.','Both moves raise the score by one. Neither can remain possible at a maximum.'][i];
    }},
    repair:{title:'Four choices from a longer list',last:5,draw(i,g){
      g.text(160,22,'Example with k = 4','muted');
      for(let j=0;j<9;j++){
        const on=j%2?j<2*i:i<5;
        g.line(20+31*j,84,51+31*j,84,on?(j%2?palette[(j-1)/2]:'ink'):'line',on?4:1.6,!on);
        if(j%2)g.text(35+31*j,58,'d'+((j+1)/2),on?'ink':'muted');
      }
      for(let j=0;j<10;j++)g.circle(20+31*j,84,6,(i===5&&(j===0||j===9))?'gold':'white','ink');
      g.text(160,126,'5 identity edges  ↔  4 fresh colours','ink',14);
      g.text(160,156,i===5?'Two spare endpoints':'Selected '+i+' of 4','teal');
      return i===0?'Choose four distinct colours from twenty offers. Each identity edge joins the next pair.':i<5?'The next connecting edge must avoid repeated endpoints and previously selected colours. These are candidate alternatives.':'Taking the four connecting edges leaves precisely the first and last vertex free.';
    }},
    interleave:{title:'Alternating segments in Figure 13',last:4,draw(i,g){
      g.text(160,22,'Three prescribed colours','ink',14);
      const x=j=>17+26*j;
      for(let j=0;j<3;j++){
        const start=4*j;
        g.rect(x(start)-9,52,96,69,'mist');
        for(let k=0;k<3;k++){
          const color=k===1?'red':'ink',a=x(start+k);
          g.line(a,89,a+26,89,i===4&&k!==1?'line':color,4);
          g.text(a+13,k===1?68:109,k===1?'c'+(j+1):'0',color,12);
        }
        if(j<2&&i>j){
          g.line(x(start+3),89,x(start+4),89,'teal',4);
          g.text(x(start+3)+13,41,'d'+(j+1),'teal',13);
        }
      }
      for(let k=0;k<12;k++)g.circle(x(k),89,5,i===4&&(k===0||k===11)?'gold':'white','ink');
      g.text(160,151,['Three separate segments','First link','Second link','6 identity pairs','5 colours and 2 spares'][i],'ink',14);
      return ['Each four-vertex segment has two identity edges and one requested colour between them.','The first connector is forced by its two neighbouring points.','The next connector completes one alternating path.','Selecting the black edges covers all twelve points.','Take red requested edges and teal connector edges instead. Three requested colours need two connectors in this illustration.'][i];
    }}
  };
})();
