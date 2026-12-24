'use strict';
(() => {
  const bit = (n,d=2) => n.toString(2).padStart(d,'0');
  const chip = (g,x,y,value,fill='mist',ink='ink',w=37) => {
    g.rect(x-w/2,y-13,w,26,fill);g.text(x,y,String(value),ink,14);
  };
  window.paperScenes = {
    core:{title:'From three sets to one core',last:4,draw(i,g) {
      const sets = [['a','b','c'],['a','d','e'],['a',i===4?'d':'f','g']];
      const pairs = [[0,1],[0,2],[1,2]];
      g.text(79,14,'Sets','muted');g.text(237,14,'Intersections','muted');
      sets.forEach((r,y)=>{
        r.forEach((s,x)=>chip(g,44+x*38,44+y*40,s,!x&&i?'teal':i===4&&s==='d'?'gold':'mist',!x&&i?'white':'ink',32));
      });
      pairs.forEach(([a,b],k)=>{
        let common=sets[a].filter(x=>sets[b].includes(x)).join(', ');
        g.text(192,44+k*40,(a+1)+' ∩ '+(b+1),'muted',13);
        chip(g,257,44+k*40,k<i?'{'+common+'}':'?',common.length>1?'sand':i>k?'mint':'mist','ink',66);
      });
      g.text(160,166,i===4?'One pair gained an element':i===3?'Core = {a}':'Compare every pair','ink',14);
      return ['Three rows represent the three sets.','The first two share a.','The first and third share a too.','All three intersections match. Removing a leaves disjoint petals.','Replace f with d. Only the last intersection changes. Two rows now share an element missing from the first.'][i];
    }},
    blocks:{title:'Three blocks of two symbols',last:7,draw(i,g){
      const b=bit(i,3),letters=['ab','cd','ef'],word=n=>Array.from(bit(n,3),(v,j)=>letters[j][+v]).join('');
      letters.forEach((pair,k)=>{
        g.text(60+99*k,16,'Block '+(k+1),'muted',13);
        [...pair].forEach((c,j)=>chip(g,39+99*k+42*j,47,c,+b[k]===j?'teal':'mist',+b[k]===j?'white':'ink'));
      });
      g.text(160,83,'Choose one from each','ink',14);
      for(let j=0;j<8;j++)chip(g,46+76*(j%4),118+36*Math.floor(j/4),j<=i?word(j):'·',j===i?'sand':'mist','ink',60);
      return 'Choice '+(i+1)+' of 8 gives '+word(i)+'. Three rows cannot all differ in a block with just two choices. A sunflower would force three identical rows.';
    }},
    diagonal:{title:'From independent words to agreement',last:3,draw(i,g){
      const words=['aa','ab','ba','bb'];
      g.text(173,16,'Second word','muted',12);
      words.forEach((s,j)=>{
        g.text(76+j*64,37,s,'ink',14);g.text(24,61+j*33,s,'ink',14);
      });
      let count=0;
      words.forEach((r,j)=>words.forEach((s,k)=>{
        const keep=i===0||i===1&&r[0]===s[0]||r===s;
        if(keep)count++;
        chip(g,76+k*64,61+j*33,keep?(i===3?r:'1'):'·',keep?(i>=2?'teal':'mint'):'mist',i>=2&&keep?'white':'ink',53);
      }));
      return ['Two groups can pick any of four words independently. This two-index model has 16 choices.','Keep pairs with the same first letter. Eight entries remain.','Require the second letters to agree as well. Only four choices remain.','The four survivors can each be named by one word shared across both groups. In the actual proof a violating column kills a tuple of r words.'][i];
    }},
    rainbow:{title:'All 27 colourings of one three-set',last:26,draw(i,g){
      const colours=['teal','gold','purple'];
      let good=0;
      for(let j=0;j<=i;j++){
        const a=j.toString(3).padStart(3,'0').split('').map(Number);
        const ok=new Set(a).size===3;
        if(ok)good++;
        const x=19+35*(j%9),y=26+33*Math.floor(j/9);
        if(ok)g.rect(x-16,y-12,32,24,'mint','teal');
        if(j===i&&!ok)g.rect(x-16,y-12,32,24,'mist','line');
        a.forEach((c,k)=>g.circle(x+10*(k-1),y,4.2,colours[c]));
      }
      g.text(160,128,good+' rainbow out of '+(i+1)+' checked','ink',15);
      g.text(160,158,i===26?'6 / 27 = 2 / 9':'Look for three different colours','teal',14);
      return 'Each triple is a colouring of the same three elements. '+(i===26?'Six permutations of three colours work.':'A green outline marks a retained set. Scrub to the end to count them all.');
    }},
    pair:{title:'Three ways to pair four binary names',last:2,draw(i,g){
      const p=i+1,pts=[[72,49],[248,49],[72,127],[248,127]];
      for(let x=0;x<4;x++)if((x^p)>x)g.line(...pts[x],...pts[x^p],p===3?'gold':'muted',3);
      pts.forEach(([x,y],j)=>chip(g,x,y,bit(j),j===1||j===2?'teal':'mist',j===1||j===2?'white':'ink',48));
      g.text(160,15,'Pair by adding  '+bit(p),'ink',15);
      g.text(160,166,p===3?'01 ⊕ 10 = 11':'01 and 10 stay separate',p===3?'gold':'muted',14);
      return p===3?'Only difference 11 pairs 01 and 10. Their shorter names now collide. The correction subtracts this specific term.':'Pair each binary name with its exclusive-or partner. Two pairs require just one bit to name.';
    }},
    plane:{title:'Figure 2 · One placement, three tests',last:4,draw(i,g){
      const t=1/6,eta=t*t/4,L=89,R=L+137*(1+eta),Z=L+137*t,y=[25,25+137/3,25+274/3,162];
      const segment=(x,j,u,k,c,w=2)=>g.line(x,y[j],u,y[k],c,w);
      g.rect(L,y[0],R-L,137,'mist','line',0);
      if(i===1)segment(L,1,R,1,'gold',3);
      if(i===2)g.rect(L,y[1],Z-L,y[2]-y[1],'sand','gold',0);
      if(i>=3){
        let x=i===3?L:R;
        g.path('M'+x+' '+y[0]+' L'+Z+' '+y[1]+' L'+x+' '+y[3]+' Z','gold',2,'sand');
      }
      [L,R].forEach((x,j)=>{
        segment(x,0,x,3,'teal',3);g.text(x,11,j?'B':'A','teal',14);
        y.forEach(yy=>g.circle(x,yy,4,'teal'));
      });
      [1,2].forEach(j=>{
        g.circle(Z,y[j],5,'purple');
        g.text(Z+11,y[j]+(j===1?-12:12),j===1?'Z₁':'Z₂','purple',13,'start');
        g.text(L-12,y[j],j===1?'a₁':'a₂','ink',13,'end');
        g.text(R+12,y[j],j===1?'b₁':'b₂','ink',13,'start');
      });
      g.text(160,177,'r = 4     t = 1/6     η = 1/144','muted',12);
      return ['Only the two vertical segments carry individual width. The rectangle has semiperimeter 2 + η.','The first satellite lies on the joining segment. A shared letter can be copied there.','The small rectangle is twice as tall as it is wide. Its two vertical sides together exceed its semiperimeter by 1/6.','The triangle increases the width of A. Compare A and the first satellite against B.','Use the same satellite with B for the reverse implication. The triangle is wider this time.'][i];
    }},
    sphere:{title:'An average on a circle',last:5,draw(i,g){
      const t=(5-i)*Math.PI/16,x=160+72*Math.cos(t),y=72*Math.sin(t);
      g.circle(160,82,72,'mist','line');
      g.line(160,82,232,82,'line',1,true);
      g.line(160,82,x,82-y,'teal');g.line(160,82,x,82+y,'teal');
      g.line(x,82-y,x,82+y,'muted',1,true);
      g.circle(x,82-y,5,'teal');g.circle(x,82+y,5,'teal');g.circle(x,82,4,'gold');
      g.text(82,82,'centre','muted',12,'end');
      g.text(160,173,'Average radius  '+Math.cos(t).toFixed(3),'ink',14);
      return i===5?'Only when the points coincide can their average have the original radius one.':'The two green points have length one. The gold midpoint has smaller length. An equal-length average excludes this case.';
    }},
    mask:{title:'Figure 3 · Reconstruct the false tie',last:5,draw(i,g){
      const heads=[0,1,2,2,3],tails=[2,1,3,3,2],z=i<3?1:i-3;
      const labels=['Head','Tail','Mask','Shifted'];
      labels.forEach((s,j)=>g.text(7,47+30*j,s,'muted',13,'start'));
      heads.forEach((h,j)=>{
        const x=92+j*50,v=tails[j],m=z^v;
        g.text(x,16,['A','B','P','R','T'][j],h===2?'purple':'ink',14);
        [h,v,m,m^v].forEach((s,k)=>{
          const seen=k<2||k===2&&i>=1||i>=2;
          chip(g,x,47+30*k,seen?bit(s):'·',k===3&&seen?'teal':h===2?'sand':'mist',k===3&&seen?'white':'ink',43);
        });
      });
      g.text(160,171,'Target z = '+bit(z),'ink',14);
      return i===0?'P and R have the same head and tail. Other entries differ, so the column is a violation.':i===1?'For each occupied head, exclusive-or its tail with 01 to find the required mask.':'The shifted tails agree. In the smaller call, P and R force both dummy anchors to be '+bit(3^z)+'. Each target gives a different correction.';
    }},
    vote:{title:'A majority in each half',last:4,draw(i,g){
      const all=[...Array(10).keys()],odd=[0,1,4,5,9][i];
      [0,1].forEach(j=>{
        const x=84+152*j;
        g.rect(x-72,14,144,93,'mist');
        g.text(x,31,j?'Class two':'Class one','ink',14);
        all.slice(5*j,5*j+5).forEach((z,k)=>g.circle(x-53+26.5*k,65,10,z===odd?'gold':'teal'));
        g.text(x,92,(Math.floor(odd/5)===j?4:5)+' of 5','teal',14);
        g.arrow(x,110,x,134,'muted');
        chip(g,x,156,j?'V':'U','teal','white',52);
      });
      return 'Move the one dissenting vote. Both classes still report green. This small example illustrates a split with more than three quarters on both sides.';
    }},
    count:{title:'A coefficient that counts local flags',last:5,draw(i,g){
      const flags=[1,0,1,1,0],sum=flags.slice(0,i).reduce((a,b)=>a+b,0);
      flags.forEach((b,j)=>chip(g,44+j*58,34,b,j<i?(b?'teal':'sand'):'mist',j<i&&b?'white':'ink'));
      g.text(160,73,'Product so far = '+['1','z','z²','z³'][sum],'ink',15);
      g.line(24,139,296,139,'line');
      for(let j=0;j<=5;j++){
        if(j===sum)g.rect(36+j*45,104,23,35,'teal');
        g.text(48+j*45,157,['1','z','z²','z³','z⁴','z⁵'][j],'muted',13);
      }
      return i===5?'The only nonzero coefficient is the one at degree three. Exactly three flags are on.':i?'Read the next flag. A one multiplies by z and a zero multiplies by one.':'Start with the constant one. Each flag is read only at its own site.';
    }},
    degree:{title:'One slot needs double capacity',last:5,draw(i,g){
      // A valid characteristic-two example for n=5, m=4096, a₀=3.
      const votes=[0,1,0,2,0],M=4095,d=1366;
      const used=[0,1,2].map(j=>votes.slice(0,i).filter(a=>a===j).length*d);
      const colours=['teal','purple','gold'];
      votes.forEach((v,j)=>g.circle(70+j*45,20,10,j<i?colours[v]:'mist','line'));
      used.forEach((u,j)=>{
        const y=47+j*37;
        g.text(16,y+10,['a','b','c'][j],'ink',14);
        g.rect(32,y,212,20,'mist','none',1);
        g.rect(32,y,106,20,'mint','none',1);
        if(u)g.rect(32,y,212*u/(2*M),20,colours[j],'none',1);
        g.line(138,y-3,138,y+23,'ink',1.5,true);
        g.text(309,y+10,u.toLocaleString('en-AU'),'ink',13,'end');
      });
      g.text(160,170,'Ordinary limit 4,095   ·   Double 8,190','muted',13);
      return i===5?'Three votes cost 4,098 degrees. Only the term doubling slot a can survive.':'Here m = 4,096 and five voters each spend 1,366 degrees in one slot. The dashed mark shows ordinary capacity.';
    }},
    wires:{title:'Figure 4 · Why two wires cost less',last:3,draw(i,g){
      const a=29,b=291,x=145,y=87;
      g.line(a,y,b,y,'line',2,true);
      g.circle(a,y,6,'purple');g.circle(b,y,6,'teal');
      g.text(a,111,'V','purple',15);g.text(b,111,'U','teal',15);
      [0,1].forEach(j=>{
        const u=x+30*j,v=j?b:a,c=j?'teal':'purple';
        g.text(u,47,j?'C₁':'C₂',c,13);
        g.line(u,56,u,119,'line',1,true);
        [67,98,113].forEach((z,k)=>{
          if(i>=(j?2:1))g.line(v,y,u,z,c,1);
          g.circle(u,z,4,c);
        });
        g.text(u,135,j?'1':'0','ink',13);
      });
      g.text(160,16,'Projection along the chosen axis','ink',14);
      g.text(160,165,i===3?'Distance saved ≥ 0.9 before scaling':'Schematic · separation exaggerated','muted',13);
      return ['Projection zero selects the left voters, projection one the right.','The first class shown sends its projected majority towards V.','The other class starts closer to U along the chosen axis.','For T = 10d the two longest wires total at most 2T − 0.9, while the destinations span 2T.'][i];
    }},
    inclusion:{title:'Two ways to find a repeated head',last:3,draw(i,g){
      // One exact term is worth 1. At least one T agrees with I. Others may be arbitrary.
      const values=[[1,0],[0,1],[1,1],[1,3]][i],a=values[0],b=values[1];
      g.text(160,16,'One mask component · I₀ = I₁ = 1','ink',14);
      [a,b].forEach((n,j)=>chip(g,92+j*136,49,(j?'T₁':'T₀')+' = '+n,n===1?'mint':'sand','ink',95));
      g.text(160,88,'T₀ I₁   +   I₀ T₁   −   T₀ T₁','muted',16);
      g.text(160,120,a+'   +   '+b+'   −   '+(a*b)+'   =   1','ink',19);
      g.text(160,160,'(1 − '+a+') × (1 − '+b+') = 0','teal',15);
      return ['Only the first alternative recovers the exact component.','The second alternative is exact instead.','Two exact alternatives would count twice. Subtraction leaves one copy.','Even an arbitrary second value cancels when the first alternative is exact. These integer examples also reduce modulo the field characteristic.'][i];
    }}
  };
})();
window.paperScenes.degenerate={title:'Extract the diagonal from a fixed sum',last:5,draw(i,g){
  const z=(5-i)/5;
  // s=5 and a=2. Choose x₁,x₂ in {0,1,2}, with integer x₀=(x₁+x₂)/2.
  g.text(160,13,'s = 5     a = 2     z = '+z.toFixed(1),'ink',14);
  const pts=[[0,0],[0,2],[1,1],[2,0],[2,2]];
  g.text(50,43,'x₁','muted');g.text(88,43,'x₂','muted');
  pts.forEach(([x,y],k)=>{
    const a=(x+y)/2,p=(x-a)**2+(y-a)**2,v=z**p;
    const Y=66+23*k;
    g.text(50,Y,x,'ink',14);g.text(88,Y,y,'ink',14);
    g.rect(119,Y-7,123,14,'mist');
    if(v)g.rect(119,Y-7,123*v,14,p?'gold':'teal');
    g.text(278,Y,v.toFixed(2),'ink',13);
  });
  g.text(183,43,'Coefficient','muted');
  return i===5?'Only equal pairs have exponent zero. Three diagonal terms survive.':'Every pair shown has an integer average x₀. For unequal pairs the exponent is two, so the gold bars shrink like z².';
}};
window.paperScenes.series={title:'Why the corrections have finite total',last:12,draw(i,g){
  // Display a geometric series after normalising the exponent step for readability.
  const ratio=Math.pow(2,-0.5),limit=1/(1-ratio);
  let total=0;
  g.line(20,144,300,144,'line');
  g.line(20,32,300,32,'muted',1.5,true);
  g.text(160,14,'Infinite total  '+limit.toFixed(3),'muted',13);
  for(let j=0;j<=i;j++){
    const v=ratio**j;
    total+=v;
    const x=24+21*j,y=144-112*total/limit;
    g.rect(x,y,17,112*total/limit,'mint','none',1);
    g.rect(x,y,17,112*v/limit,'teal','none',1);
  }
  g.text(160,167,'Sum through '+i+' = '+total.toFixed(3),'ink',14);
  return 'Illustration with ratio 2⁻¹ᐟ². The dark tip adds '+Math.pow(ratio,i).toFixed(3)+'. In the proof the positive gap fixes the ratio below one, even when convergence is much slower.';
}};
window.paperScenes.diagonalDegree={title:'A two-site degree tensor',last:3,draw(i,g){
  g.text(160,13,'m = 4    ·    '+(i===3?'Second basis reversed':'Total degree 3'),'ink',14);
  for(let j=0;j<4;j++){
    const x=89+j*48,y=60+j*33;
    const order=[[0,1,2,3],[3,1,2,0],[3,1,2,0],[3,2,1,0]][i];
    g.text(x,35,order[j],'muted',13);g.text(49,y,j,'muted',13);
    for(let k=0;k<4;k++){
      const active=j+order[k]===3;
      const focus=i===2&&(k===1||k===2);
      g.rect(68+k*48,y-14,42,28,active?'teal':focus?'sand':'mist');
      g.text(89+k*48,y,active?'1':'0',active?'white':'muted');
    }
  }
  return ['The two degrees add to three. Four ones lie on the opposite diagonal.','Exchange the outer two columns. This just renames basis vectors at one site.','The two middle columns must exchange places as well.','The array is now the four-label diagonal. Local basis reversal is invertible, so both arrays have equal price.'][i];
}};
