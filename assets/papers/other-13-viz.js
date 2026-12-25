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

/* Pictures for the notes on every sentence. All numbers are computed here. */
(()=>{
'use strict';
const {widget,clip}=W,HUE=['teal','gold','purple','blue','red','ink','muted'],SOFT=['mint','sand','lilac','sky','rose','mist'];
const span=n=>Array.from({length:Math.max(0,n)},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),mod=(v,n)=>((v%n)+n)%n,dn=n=>String(n).replace(/\d/g,q=>'₀₁₂₃₄₅₆₇₈₉'[q]),up=n=>String(n).replace(/[\d-]/g,q=>q==='-'?'⁻':'⁰¹²³⁴⁵⁶⁷⁸⁹'[q]),mn=v=>String(v).replace('-','−'),rnd=(v,d=2)=>mn(Math.round(v*10**d)/10**d),big=v=>v<1e7?Math.round(v).toLocaleString('en-US'):(v/10**Math.floor(Math.log10(v))).toFixed(1)+' · 10'+up(Math.floor(Math.log10(v))),lg=Math.log2,bin=(v,b)=>b?v.toString(2).padStart(b,'0'):'';
const tap=(els,go)=>els.flat().filter(Boolean).forEach(e=>{e.style.cursor='pointer';e.addEventListener('click',go)}),cel=(g,x,y,w,h,s,f='mist',c='ink',z=14,e='none')=>[g.rect(x,y,w,h,f,e,3),...(s===''||s==null?[]:[g.text(x+w/2,y+h/2+.5,s,c,z)])];
const flow=(name,title,caps,draw,h=186)=>widget(name,title,t=>{const c=t.canvas(h);let i=Math.min(caps.length-1,+t.arg||0),s;const go=()=>{const g=c.clear();draw(i,g);b.disabled=!i;f.disabled=i===caps.length-1;s('Step '+(i+1)+' of '+caps.length+'. '+caps[i])},r=t.row(),b=t.button('Back',()=>{i--;go()},r),f=t.button('Next',()=>{i++;go()},r);s=t.say();go()});
const dice=seed=>{let q=seed*7919%2147483647||1;return k=>{q=(q*48271)%2147483647;return q%k}};
const round=(n,r,x=160,y=r+14,a0=0)=>span(n).map(i=>[x+r*Math.sin(a0+i*2*Math.PI/n),y-r*Math.cos(a0+i*2*Math.PI/n)]);
/* the older pictures, step by step */
for(const [to,from,h] of [['core2','core',178],['blocks2','blocks',172],['diagonal2','diagonal',178],['rainbow2','rainbow',172],['pair2','pair',178],['plane2','plane',186],['sphere2','sphere',182],['mask2','mask',182],['vote2','vote',182],['series2','series',180],['count2','count',182],['degree2','degree',182],['diagdeg2','diagonalDegree',182],['degen2','degenerate',182],['wires2','wires',182],['incl2','inclusion',182]]){const s=window.paperScenes[from];if(!s)continue;const caps=span(s.last+1).map(i=>s.draw(i,W.painter(W.make('svg',{}))));flow(to,s.title.replace(/^Figure \d · /,''),caps,(i,g)=>s.draw(i,g),h)}
const kind=c=>new Set(c).size===1?'same':new Set(c).size===c.length?'all different':'partly repeated';
/* 1 a sunflower */
widget('petals','Draw a sunflower',t=>{const c=t.canvas(214);let [r,a,b]=(t.arg||'5:2:2').split(':').map(Number),out;const go=()=>{const g=c.clear();span(r).forEach(i=>{const w=i*2*Math.PI/r-Math.PI/2,x=160+58*Math.cos(w),y=106+58*Math.sin(w),e=W.make('ellipse',{cx:x,cy:y,rx:46,ry:Math.min(26,70/r+8),transform:'rotate('+w*180/Math.PI+' '+x+' '+y+')',fill:'none',stroke:'#aebec8','stroke-width':2},g.svg);span(b).forEach(j=>{const s=b===1?0:(j-(b-1)/2)*20;g.circle(160+(66+(j%2?8:-6)*(b>2))*Math.cos(w)-s*Math.sin(w)*.55,106+(66+(j%2?8:-6)*(b>2))*Math.sin(w)+s*Math.cos(w)*.55,6,HUE[i%6])})});g.circle(160,106,25,'sand','gold',2);span(a).forEach(j=>{const p=a===1?[160,106]:[160+12*Math.cos(j*2*Math.PI/a),106+12*Math.sin(j*2*Math.PI/a)];g.circle(...p,5,'gold')});out(r+' sets with '+(a+b)+' elements each. '+(a?'Every pair shares exactly the '+a+' gold element'+(a>1?'s':'')+', the core.':'The core is empty: the sets are disjoint. That is allowed too.')+' The other '+b+' element'+(b>1?'s':'')+' of each set form its petal.')};t.slider('Number of sets r',3,8,r,v=>{r=v;go()});t.slider('Elements in the core',0,4,a,v=>{a=v;go()});t.slider('Elements in each petal',1,3,b,v=>{b=v;go()});out=t.say();go()});
/* 2 words in rows */
widget('words','Three words, column by column',t=>{const c=t.canvas(190);let A=(t.arg||'000/011/022').split('/').map(r=>[...r].map(Number)),out;const L=['abc','def','ghi','jkl'];const go=()=>{const g=c.clear(),k=A[0].length,w=Math.min(64,250/k),x0=46;A.forEach((r,i)=>{g.text(20,52+i*38,'A'+dn(i+1),'muted',14);r.forEach((v,j)=>{const q=kind(A.map(z=>z[j]));tap(cel(g,x0+j*w,36+i*38,w-6,32,L[j][v],q==='same'?'gold':q==='all different'?'mint':'rose',q==='same'?'white':'ink',17),()=>{A[i][j]=(v+1)%3;go()})})});span(k).forEach(j=>{const q=kind(A.map(z=>z[j]));g.text(x0+j*w+w/2-3,18,q==='same'?'same':q==='all different'?'different':'partly','muted',11.5);g.text(x0+j*w+w/2-3,164,q==='partly repeated'?'✗':'✓',q==='partly repeated'?'red':'teal',18)});const Q=span(k).map(j=>kind(A.map(z=>z[j]))),bad=Q.filter(q=>q==='partly repeated').length,eq=Q.every(q=>q==='same');out(bad?bad+' column'+(bad>1?'s have':' has')+' a letter that appears exactly twice. So the three sets are not a sunflower.':eq?'All columns are constant. The three rows are the same word three times.':'No column is spoiled. The three sets form a sunflower. Its core is {'+span(k).filter(j=>Q[j]==='same').map(j=>L[j][A[0][j]]).join(', ')+'}.')};t.say()('Tap a letter to change it.');out=t.say();go()});
/* 3 small families */
const FAM={blocks:['blocks of two',[[0,2],[0,3],[1,2],[1,3]],[[60,50],[60,150],[260,50],[260,150]]],tri:['two triangles',[[0,1],[1,2],[0,2],[3,4],[4,5],[3,5]],[[40,150],[90,50],[140,150],[190,150],[240,50],[290,150]]]};
const isSun=S=>{const I=(a,b)=>a.filter(x=>b.includes(x)).join(),p=[I(S[0],S[1]),I(S[0],S[2]),I(S[1],S[2])];return p[0]===p[1]&&p[1]===p[2]};
widget('small','Pairs without a sunflower of three',t=>{const c=t.canvas(190);let [k,i]=(t.arg||'tri:0').split(':'),out;i=+i||0;const go=()=>{const g=c.clear(),[,F,P]=FAM[k],T=[];for(let a=0;a<F.length;a++)for(let b=a+1;b<F.length;b++)for(let d=b+1;d<F.length;d++)T.push([a,b,d]);i=mod(i,T.length);const S=T[i];F.forEach(([a,b],j)=>g.line(...P[a],...P[b],S.includes(j)?HUE[S.indexOf(j)]:'line',S.includes(j)?6:2));P.forEach((p,j)=>g.node(...p,j+1,'ink',13));const n=T.filter(s=>isSun(s.map(x=>F[x]))).length;out('Each line is a set with two elements. There are '+F.length+' sets. Marked: '+S.map(x=>'{'+F[x].map(v=>v+1).join(', ')+'}').join(', ')+'. This is no sunflower. All '+T.length+' choices of three were tested, and '+(n||'none')+' of them is one.')};t.pick('Family',[['blocks','4 sets from two blocks'],['tri','6 sets from two triangles']],v=>{k=v;i=0;go()}).value=k;t.button('Next three sets',()=>{i++;go()},t.row());out=t.say();go()});
/* 4 growth */
const fac=k=>k<2?1:k*fac(k-1);
widget('grow','A factorial or a power',t=>{const c=t.canvas(150);let [r,k]=(t.arg||'3:10').split(':').map(Number),out;const go=()=>{const g=c.clear(),a=(r-1)**k,b=fac(k)*a,X=v=>Math.log10(v)*7.2;[['lower bound (r − 1)ᵏ',a,'teal'],['old upper bound k!(r − 1)ᵏ',b,'gold']].forEach(([s,v,f],i)=>{g.text(8,18+i*62,s,'muted',12.5,'start');g.rect(8,30+i*62,Math.max(3,X(v)),24,f,'none',3);const big1=X(v)>210;g.text(big1?14:16+X(v),43+i*62,big(v),big1?'white':'ink',14,'start')});g.text(8,140,'the factor k! alone: '+big(fac(k)),'red',13,'start');out('r = '+r+' petals, sets with k = '+k+' elements. Between the two old bounds lies the factor k!. It grows faster than every power cᵏ. The bars use a logarithmic scale.')};t.slider('Petals r',3,8,r,v=>{r=v;go()});t.slider('Set size k',1,20,k,v=>{k=v;go()});out=t.say();go()});
/* 5 the classical proof */
flow('hit','The old proof with the factorial',['Take disjoint sets from the family, as many as possible. If there were r of them, they would be a sunflower with an empty core.','So there are at most r − 1. Together they have at most k(r − 1) elements. This set is called U.','Every set of the family meets U. Otherwise one could add it to the disjoint ones.','Sort the family by an element of U. Remove this element. The rest is a family with sets of size k − 1, again without a sunflower. So each step costs a factor k(r − 1).'],(i,g)=>{const S=[[70,60],[70,128]];if(i>0)g.rect(14,22,112,144,'sand','gold',10);S.forEach((p,j)=>{g.rect(p[0]-48,p[1]-22,96,44,'mint','teal',20);span(3).forEach(q=>g.circle(p[0]-28+q*28,p[1],7,'teal'))});if(i>0)g.text(8,12,'U: at most k(r − 1)','gold',12,'start');if(i>1){[[190,50,98,60],[230,100,98,60],[200,146,70,128]].forEach(([x,y,u,v],j)=>{g.line(x,y,u,v,i===3&&j<2?'red':'purple',2.4);g.circle(x,y,7,'purple');g.circle(x+34,y+6,7,'purple');g.line(x,y,x+34,y+6,'purple',2.4)})}if(i===3){g.circle(98,60,11,'none','red',3);g.text(222,18,'remove the red element','red',12.5)}},178);
/* 6 padding */
flow('pad','Make all sets equally large',['Three sets with 2, 1 and 3 elements. The largest size is k = 3.','Fill up the small ones with new elements. Each new element is used in one set only.','Two sets still share exactly the same elements as before. So the sunflowers are the same.'],(i,g)=>{const S=[['1','2'],['1'],['1','4','5']],N=[['x'],['y','z'],[]];S.forEach((s,j)=>{const y=20+j*50;g.text(24,y+17,'A'+dn(j+1),'muted',14);const a=[...s.map(v=>[v,0]),...(i?N[j].map(v=>[v,1]):[])];a.forEach(([v,n],q)=>cel(g,56+q*52,y,44,34,v,n?'lilac':v==='1'?'gold':'mint',v==='1'?'white':'ink',16));if(i===2)g.text(240,y+17,['∩ A₂ = {1}','∩ A₃ = {1}','∩ A₁ = {1}'][j],'teal',14)})},170);
/* 7 random colours */
const TRI=(()=>{const L=[];for(let a=0;a<6;a++)for(let b=a+1;b<6;b++)for(let d=b+1;d<6;d++)L.push([a,b,d]);return L})();
const cols=s=>{const d=dice(s+3);d(9);return span(6).map(()=>d(3))},rain=C=>TRI.filter(q=>new Set(q.map(x=>C[x])).size===3);
widget('colour','Colour the elements at random',t=>{const c=t.canvas(206);let s=+t.arg||1,out;const go=()=>{const g=c.clear(),C=cols(s);span(6).forEach(i=>g.node(34+i*50,24,i+1,HUE[C[i]],16));TRI.forEach((q,i)=>{const ok=new Set(q.map(x=>C[x])).size===3,x=10+(i%5)*62,y=56+Math.floor(i/5)*37;g.rect(x,y,56,31,ok?'mint':'white',ok?'teal':'line',4);q.forEach((v,j)=>g.node(x+12+j*16,y+15.5,v+1,HUE[C[v]],7.5))});const all=sum(span(729).map(j=>rain(span(6).map(i=>Math.floor(j/3**i)%3)).length));out('Six elements get one of three colours each. Of the 20 sets with three elements, '+rain(C).length+' have all three colours (green frame). Over all 729 colourings the total is '+big(all)+', so the average is '+rnd(all/729)+' = 20 · 6/27.')};t.button('Colour again',()=>{s++;go()},t.row());out=t.say();go()});
/* 8 rare or not */
widget('rainrate','What the colouring costs',t=>{const c=t.canvas(140);let k=+t.arg||3,out;const go=()=>{const g=c.clear(),p=fac(k)/k**k,e=Math.exp(-k),X=v=>Math.max(2,300+Math.log10(v)*32);[['k!/kᵏ',p,'teal'],['1/eᵏ',e,'purple']].forEach(([s,v,f],i)=>{g.text(8,16+i*60,s+' = '+(v<1e-3?v.toExponential(1).replace(/e-(\d+)/,(_,q)=>' · 10'+up('-'+q)):rnd(v,4)),'ink',14,'start');g.rect(8,28+i*60,X(v),22,f,'none',3)});out('With k = '+k+' colours a set with '+k+' elements gets all colours with the chance '+k+'!/'+k+up(k)+'. This is more than 1/e'+up(k)+'. So the family shrinks by a factor of at most e'+up(k)+' = '+big(Math.exp(k))+', which is again a power. The bars use a logarithmic scale.')};t.slider('Set size k',1,12,k,v=>{k=v;go()});out=t.say();go()});
/* 9 choices of tuples */
widget('tuples','From free choice to one shared word',t=>{const c=t.canvas(150);let [r,N]=(t.arg||'3:4').split(':').map(Number),out;const go=()=>{const g=c.clear(),X=v=>Math.max(3,lg(v)*7.4);[['free choice: N to the power r',N**r,'gold'],['one shared word: N',N,'teal']].forEach(([s,v,f],i)=>{g.text(8,16+i*66,s,'muted',12.5,'start');g.rect(8,28+i*66,X(v),24,f,'none',3);g.text(16+X(v),41+i*66,big(v),'ink',15,'start')});out(r+' groups each choose one of '+N+' words. That gives '+N+up(r)+' = '+big(N**r)+' possible rows. If the family has no sunflower, every row with different words is killed in some column. Only the '+N+' rows survive in which all groups have the same word.')};t.slider('Groups r',3,6,r,v=>{r=v;go()});t.slider('Words N',2,64,N,v=>{N=v;go()});out=t.say();go()});
/* 10 a diagonal */
widget('diag','A shared label as a table',t=>{const c=t.canvas(214);let [L,m]=(t.arg||'4:0').split(':').map(Number),out;const go=()=>{const g=c.clear(),z=Math.min(36,176/L);g.text(130+0,12,m?'site 2 has forgotten the label':'label at site 2','muted',12);if(m){span(L).forEach(i=>{cel(g,110,24+i*z,z-3,z-3,'1','teal','white',Math.min(15,z*.5));g.text(96,24+i*z+z/2,i+1,'muted',12)})}else span(L).forEach(i=>{g.text(30,24+i*z+z/2,i+1,'muted',12);span(L).forEach(j=>cel(g,42+j*z,24+i*z,z-3,z-3,i===j?'1':'0',i===j?'teal':'mist',i===j?'white':'muted',Math.min(15,z*.5)))});g.text(262,70,'bits:','muted',13);g.text(262,96,m?0:rnd(lg(L)),'gold',26);out(m?'Now only site 1 knows the label. One single site shares nothing with anybody. So the price is 0.':'The number at row i and column j is 1 if both sites hold the same label, and 0 otherwise. This is the tensor that shares one of '+L+' labels. Its full price is log₂ '+L+' = '+rnd(lg(L))+'.')};t.slider('Labels L',1,8,L,v=>{L=v;go()});t.pick('Second site',[[0,'keeps the label'],[1,'forgets it']],v=>{m=+v;go()}).value=m;out=t.say();go()});
/* 11 squeeze */
widget('squeeze','Between two powers of two',t=>{const c=t.canvas(150);let [L,m]=(t.arg||'3:1').split(':').map(Number),out;const go=()=>{const g=c.clear(),v=lg(L),lo=Math.floor(m*v+1e-9)/m,hi=Math.ceil(m*v-1e-9)/m,a=Math.floor(v),X=q=>20+(q-a)*280;g.line(20,70,300,70,'ink',1.4);[a,a+1].forEach(q=>{g.line(X(q),64,X(q),76,'ink',1.4);g.text(X(q),92,q,'ink',13)});g.rect(X(lo),58,Math.max(2,X(hi)-X(lo)),24,'sand','gold',2);g.line(X(v),44,X(v),88,'teal',4);g.text(Math.max(70,Math.min(250,X(v))),32,'log₂ '+L+' = '+rnd(v,3),'teal',14);g.text(160,128,rnd(lo,3)+' ≤ price per copy ≤ '+rnd(hi,3),'gold',15);out('Take '+m+' cop'+(m>1?'ies':'y')+'. They have '+L+up(m)+' labels. '+(lo===hi?'This is exactly 2'+up(Math.round(m*v))+'. So the price per copy is exactly '+rnd(v)+'.':'This lies between 2'+up(Math.floor(m*v+1e-9))+' and 2'+up(Math.ceil(m*v-1e-9))+'. Divide by '+m+': the gap is at most 1/'+m+'. For many copies only log₂ '+L+' is left.'))};t.slider('Labels L',3,7,L,v=>{L=v;go()});t.slider('Copies m',1,30,m,v=>{m=v;go()});out=t.say();go()});
/* 12 rules of agreement */
const RUL=c=>{const [A,B,Y,Z]=c,R=[['A, B → Z₁',A,B,Y],['A, B → Z₂',A,B,Z],['A, Z₁ → B',A,Y,B],['A, Z₂ → B',A,Z,B],['B, Z₁ → A',B,Y,A],['B, Z₂ → A',B,Z,A],['Z₁, Z₂ → A',Y,Z,A]];return R.map(([s,u,v,w])=>[s,u!==v?0:v===w?1:2])};
widget('rules','Seven rules for four groups',t=>{const c=t.canvas(206);let C=[...(t.arg||'0112')].map(Number),out;const go=()=>{const g=c.clear(),R=RUL(C),q=kind(C);['A','B','Z₁','Z₂'].forEach((s,i)=>{g.text(40+i*80,14,s,'muted',14);tap(cel(g,18+i*80,26,44,36,'abcd'[C[i]],SOFT[C[i]],'ink',18),()=>{C[i]=(C[i]+1)%4;go()})});R.forEach(([s,v],i)=>{const x=8+(i%2)*156,y=76+Math.floor(i/2)*32;cel(g,x,y,150,27,s+(v===2?'  broken':v?'  kept':'  silent'),v===2?'red':v?'mint':'mist',v===2?'white':v?'ink':'muted',12.5)});const b=R.filter(x=>x[1]===2).length;out(b?'A letter repeats, but the column is not constant. '+b+' rule'+(b>1?'s are':' is')+' broken. So the test gives 0.':q==='same'?'All letters are equal. Every rule is kept.':'All letters are different. No rule says anything.')};t.say()('Tap a letter to change it.');out=t.say();go()});
/* 13 width */
const SHP={point:['one point',[[0,0]]],seg:['a segment',[[-60,-20],[60,20]]],tri:['a triangle',[[-60,-45],[60,-45],[10,55]]],rect:['a rectangle',[[-60,-40],[60,-40],[60,40],[-60,40]]]};
const semi=P=>{const Q=[...P].sort((a,b)=>a[0]-b[0]||a[1]-b[1]),X=(o,a,b)=>(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0]),h=L=>{const H=[];for(const p of L){while(H.length>1&&X(H.at(-2),H.at(-1),p)<=0)H.pop();H.push(p)}H.pop();return H};if(Q.length<2)return 0;const H=[...h(Q),...h(Q.reverse())];return sum(H.map((p,i)=>Math.hypot(p[0]-H[(i+1)%H.length][0],p[1]-H[(i+1)%H.length][1])))/2},supp=(P,a)=>Math.max(...P.map(p=>p[0]*Math.cos(a)+p[1]*Math.sin(a)));
widget('width','Width from all directions',t=>{const c=t.canvas(216);let [k,a]=(t.arg||'tri:40').split(':'),out;a=+a;const go=()=>{const g=c.clear(),P=SHP[k][1],w=a*Math.PI/180,m=supp(P,w),O=[130,110],V=p=>[O[0]+p[0],O[1]-p[1]];if(P.length>1)g.poly(P.map(V),'mint','teal',2.4);P.forEach(p=>g.circle(...V(p),5,'teal'));g.line(...V([-95*Math.cos(w),-95*Math.sin(w)]),...V([95*Math.cos(w),95*Math.sin(w)]),'line',1.6);const e=[m*Math.cos(w),m*Math.sin(w)],n=[-Math.sin(w),Math.cos(w)];g.line(...V([e[0]-80*n[0],e[1]-80*n[1]]),...V([e[0]+80*n[0],e[1]+80*n[1]]),'gold',2,'5 4');g.arrow(...O,...V(e),'red',3);g.text(276,60,'farthest','muted',12);g.text(276,80,rnd(m/40),'red',19);const av=sum(span(720).map(i=>supp(P,i*Math.PI/360)))/720;g.text(276,124,'half the','muted',12);g.text(276,139,'boundary','muted',12);g.text(276,160,rnd(semi(P)/40),'teal',19);out('Look in one direction and note how far the shape reaches (red). The average over all directions, times π, is '+rnd(av*Math.PI/40)+'. That is exactly half the length of the boundary'+(k==='seg'?'. A segment is counted twice, there and back, so its width is its length.':k==='point'?'. A single point has width 0.':'.'))};t.pick('Shape',Object.entries(SHP).map(([a,v])=>[a,v[0]]),v=>{k=v;go()}).value=k;t.slider('Direction in degrees',0,360,a,v=>{a=v;go()});out=t.say();go()});
/* 14 the numbers of the planar placement */
const planar=r=>{const t=1/(2*(r-1)),eta=t*t/4,D=2+eta,inc=s=>{let m=9;for(let i=1;i<=r-2;i++){const y=1-i/(r-1);m=Math.min(m,(Math.hypot(y,s)+Math.hypot(1-y,s)-1)/2)}return m};return{t,eta,D,rho:eta/D,g1:t/D,g2:(inc(t)-eta)/D,g3:(inc(1+eta-t)-eta)/D}};
widget('gaps','How much room is left for r petals?',t=>{const c=t.canvas(176);let r=+t.arg||4,out;const go=()=>{const g=c.clear(),p=planar(r),R=[['surplus ρ',p.rho,'gold'],['gap for Zᵢ, Zⱼ → A',r>3?p.g1:null,'purple'],['gap for A, Zᵢ → B',p.g2,'teal'],['gap for B, Zᵢ → A',p.g3,'blue']];R.forEach(([s,v,f],i)=>{g.text(8,16+i*42,s,'ink',13,'start');if(v==null){g.text(312,16+i*42,'not needed','muted',13,'end');return}g.text(312,16+i*42,v<1e-3?v.toExponential(1).replace(/e-(\d+)/,(_,q)=>' · 10'+up('-'+q)):rnd(v,4),f,14,'end');g.rect(8,26+i*42,Math.max(2,300+Math.log10(v)*70),12,f,'none',2)});out('r = '+r+': t = 1/'+2*(r-1)+', η = t²/4 = '+rnd(p.eta,5)+'. All gaps are positive, so every test has a bounded cost. But the surplus shrinks about like 1/(16 r²). Logarithmic scale.')};t.slider('Petals r',3,30,r,v=>{r=v;go()});out=t.say();go()});
/* 15 roots of unity */
widget('roots','Phases that cancel',t=>{const c=t.canvas(206);let [n,m]=(t.arg||'2:1').split(':').map(Number),out,sm;const go=()=>{const g=c.clear(),L=n+1;m=Math.min(m,n);const e=m-n,R=40;let x=190,y=100;g.circle(84,100,60,'none','line',1.4);span(L).forEach(s=>{const a=2*Math.PI*e*s/L;g.line(84,100,84+60*Math.cos(a),100-60*Math.sin(a),HUE[s%6],2.6);g.circle(84+60*Math.cos(a),100-60*Math.sin(a),5,HUE[s%6])});const z=m===n?Math.min(R,110/L):R;const P=[[x,y]];span(L).forEach(s=>{const a=2*Math.PI*e*s/L,u=x+z*Math.cos(a),v=y-z*Math.sin(a);g.arrow(x,y,u,v,HUE[s%6],3);x=u;y=v});g.circle(190,100,4,'ink');g.text(84,182,L+' phases','muted',12.5);g.text(240,182,m===n?'sum = '+L:'sum = 0',m===n?'teal':'red',16);out(n+' new sites, L = '+L+'. '+m+' of them chose the right letter. The phases are the powers of e^(2πi·'+(e<0?'('+mn(e)+')':e)+'/'+L+'). '+(m===n?'All point the same way. Their sum is '+L+', and divided by '+L+' this gives 1.':'Put end to end, the arrows close up. The sum is 0. So this wrong output disappears.'))};t.slider('New sites c',1,6,n,v=>{n=v;go()});sm=t.slider('Sites with the right letter m',0,6,m,v=>{m=v;go()});out=t.say();go()});
/* 16 points with one length */
const box=(q,m)=>{let L=[[]];for(let i=0;i<m;i++)L=L.flatMap(v=>span(q).map(x=>[...v,x]));return L},nrm=v=>sum(v.map(x=>x*x)),dot=(u,v)=>sum(u.map((x,i)=>x*v[i]));
widget('shell','Points with the same length',t=>{const c=t.canvas(214);let [q,n]=(t.arg||'8:25').split(':').map(Number),out;const go=()=>{const g=c.clear(),z=Math.min(24,180/(q-1)),V=box(q,2),H=V.filter(v=>nrm(v)===n);V.forEach(v=>{const on=nrm(v)===n;g.circle(40+v[0]*z,196-v[1]*z,on?7:3,on?'gold':'line')});g.path('M'+(40+Math.sqrt(n)*z)+' 196 A'+Math.sqrt(n)*z+' '+Math.sqrt(n)*z+' 0 0 0 40 '+(196-Math.sqrt(n)*z),'purple',1.4,'none',1);g.text(268,60,H.length,'gold',30);g.text(268,84,'points','muted',13);out('All pairs of numbers from 0 to '+(q-1)+'. '+(H.length?'With x² + y² = '+n+' there '+(H.length===1?'is 1 point: ':'are '+H.length+' points: ')+H.map(v=>'('+v+')').join(', ')+'.':'No point has x² + y² = '+n+'.')+' The proof uses many more coordinates. Then some length occurs very often.')};t.slider('Numbers per coordinate q',3,9,q,v=>{q=v;go()});t.slider('Squared length',1,100,n,v=>{n=v;go()});out=t.say();go()});
/* 17 the equation has few solutions */
const EQ=(()=>{const V=box(4,3),u=[1,2,2],H=V.filter(v=>nrm(v)===9),best={};V.forEach(v=>{const k=nrm(v)+'|'+dot(u,v);(best[k]=best[k]||[]).push(v)});const Vu=Object.values(best).sort((a,b)=>b.length-a.length)[0],cnt=(G,S)=>{let n=0,d=0;S.forEach(a=>S.forEach(b=>{const g=u.map((x,i)=>x+b[i]-a[i]);if(G.some(h=>h.join()===g.join())){n++;if(a.join()===b.join())d++}}));return[n,d]};return{V,u,H,Vu,free:cnt(V,V),good:cnt(H,Vu)}})();
widget('forced','How many solutions are left?',t=>{const c=t.canvas(150);let m=t.arg===undefined||t.arg===''?1:+t.arg,out;const go=()=>{const g=c.clear(),[n,d]=m?EQ.good:EQ.free;g.text(160,18,'g = u + v₂ − v₁,   u = ('+EQ.u+')','ink',15);[['solutions',n,'gold'],['with v₁ = v₂ and g = u',d,'teal']].forEach(([s,v,f],i)=>{g.text(8,48+i*50,s,'muted',12.5,'start');g.rect(8,58+i*50,Math.max(3,Math.log10(v+1)*70),20,f,'none',3);g.text(18+Math.log10(v+1)*70,69+i*50,v,'ink',15,'start')});out(m?'All g have the same length as u. The v have equal lengths and equal products with u: '+EQ.Vu.map(v=>'('+v+')').join(', ')+'. Now only the wanted solutions are left.':'The numbers are 0 to 3 in three coordinates, without further conditions. Then there are many unwanted solutions.')};t.pick('Vectors',[[1,'chosen as in the proof'],[0,'all vectors']],v=>{m=+v;go()}).value=m;out=t.say();go()});
/* 18 parameters of the broadcast */
const par=(b,l)=>{const d=Math.ceil(Math.sqrt(b*l))+4,m=Math.ceil(b/d)+6;return{d,m,up:(b/d+7)*(d+l)}};
widget('params','The extra cost per bit goes to zero',t=>{const c=t.canvas(176);let [e,l]=(t.arg||'3:3').split(':').map(Number),out;const go=()=>{const g=c.clear(),b=10**e,p=par(b,l),X=x=>36+(x-1)*44,Y=v=>140-v*38;g.line(36,140,310,140,'ink',1.2);g.line(36,Y(1),310,Y(1),'teal',1.6,'5 4');g.text(306,Y(1)+12,'1 per bit','teal',12,'end');let q=null;for(let x=1;x<=7;x+=.1){const B=Math.round(10**x),v=par(B,l).up/B,y=Y(Math.min(v,3.4));if(q)g.line(...q,X(x),y,'gold',2.4);q=[X(x),y]}g.circle(X(e),Y(Math.min(3.4,p.up/b)),6,'red');span(7).forEach(i=>g.text(X(i+1),156,'10'+up(i+1),'muted',11));out('Labels with b = '+big(b)+' bits. The paper takes d = '+big(p.d)+' and m = '+big(p.m)+'. The bound for the input is '+rnd(p.up/b,3)+' per bit. For long labels it comes close to 1.')};t.slider('Bits b: 10 to the power',1,7,e,v=>{e=v;go()});t.slider('ℓ',2,8,l,v=>{l=v;go()});out=t.say();go()});
/* 19 pairings */
widget('match','Pair the labels by x + p',t=>{const c=t.canvas(214);let [x,y,p]=(t.arg||'3:5:6').split(':').map(Number),out;const go=()=>{const g=c.clear(),P=round(8,82,160,108);span(8).forEach(i=>{const j=i^p;if(i<j)g.line(...P[i],...P[j],(i===x||j===x)&&(i===y||j===y)&&x!==y?'red':'teal',(i===x||j===x)&&(i===y||j===y)&&x!==y?7:3)});span(8).forEach(i=>tap(cel(g,P[i][0]-20,P[i][1]-13,40,26,bin(i,3),i===x?'gold':i===y?'purple':'mist',i===x||i===y?'white':'ink',14),()=>{if(i!==x)y=i;go()}));out('Adding p = '+bin(p,3)+' without carrying pairs the eight labels. x = '+bin(x,3)+' (gold), y = '+bin(y,3)+' (purple). '+(x===y?'They are equal, so they have the same partner name in every pairing.':(x^y)===p?'x + y = '+bin(x^y,3)+' = p. So this pairing joins them: a false match.':'x + y = '+bin(x^y,3)+'. So only the pairing with this p would join them.'))};t.slider('Pairing p',1,7,p,v=>{p=v;go()});t.slider('Label x',0,7,x,v=>{x=v;go()});t.slider('Label y',0,7,y,v=>{y=v;go()});out=t.say();go()});
/* 20 the corrections add up */
widget('addup','Does the sum of corrections stay small?',t=>{const c=t.canvas(176);let [G,C]=(t.arg||'40:50').split(':').map(Number),out;const go=()=>{const g=c.clear(),q=G/100,k=C/100,T=span(40).map(i=>{const b=i+1;return 1-q*b+k*Math.sqrt(b)}),F=[];let f=1;T.forEach(v=>{f+=2**v;F.push(lg(f))});const M=Math.max(4,...F.map(v=>v)),Y=v=>140-v*118/M;g.line(20,140,312,140,'ink',1.2);F.forEach((v,i)=>g.rect(20+i*7.3,Y(v),5.6,140-Y(v),'mint','teal',1));let o=null;T.forEach((v,i)=>{const p=[23+i*7.3,Y(Math.max(-1,Math.min(v,M)))];if(o)g.line(...o,...p,'red',2);o=p});g.text(20,156,'bits b = 1 … 40','muted',12,'start');g.text(312,14,'cost after 40 bits: '+rnd(F[39]),'teal',13.5,'end');out('Red: the logarithm of the correction at length b, that is 1 − gb + C√b. Bars: the cost of the whole test. '+(q>0?'With g = '+rnd(q)+' the corrections shrink in the end. The bars stop growing: the cost is bounded for every length.':'With g = 0 the corrections do not shrink. The cost keeps growing with the length.'))};t.slider('Gap g in hundredths',0,100,G,v=>{G=v;go()});t.slider('Constant C in hundredths',0,200,C,v=>{C=v;go()});out=t.say();go()});
/* 21 the free masks of a column */
const NAMES=['A','B','P','R','T'];
const solve=(H,V,z)=>[0,1,2,3].map(a=>{const S=[...new Set(V.filter((_,i)=>H[i]===a))];return S.length===0?'free':S.length>1?'none':S[0]^z});
widget('heads','Which masks make all tails equal?',t=>{const c=t.canvas(220);let [h,v,z]=(t.arg||'01223:21332:1').split(':'),out;let H=[...h].map(Number),V=[...v].map(Number);z=+z;const go=()=>{const g=c.clear(),M=solve(H,V,z);['site','head','tail','shifted'].forEach((s,i)=>g.text(8,18+i*32,s,'muted',12.5,'start'));H.forEach((a,i)=>{const x=64+i*51,m=M[a];g.text(x+21,18,NAMES[i],'ink',14);tap(cel(g,x,37,42,26,bin(a,2),SOFT[a]),()=>{H[i]=(a+1)%4;go()});tap(cel(g,x,69,42,26,bin(V[i],2),'mist'),()=>{V[i]=(V[i]+1)%4;go()});cel(g,x,101,42,26,m==='none'?'✗':bin(V[i]^m,2),m==='none'?'rose':'teal',m==='none'?'red':'white')});g.text(8,152,'mask for each head','muted',12.5,'start');M.forEach((m,a)=>{cel(g,8+a*78,164,70,44,'',SOFT[a]);g.text(43+a*78,176,'head '+bin(a,2),'ink',12);g.text(43+a*78,196,m==='free'?'any':m==='none'?'none':bin(m,2),m==='none'?'red':'ink',15)});out(M.includes('none')?'One head has two different tails. The same mask cannot make them equal. So there is no false tie for this z.':'All tails become z = '+bin(z,2)+' if each head uses the mask tail + z. This is a false tie: the original letters are not all equal.')};t.slider('Common value z',0,3,z,v=>{z=v;go()});t.say()('Tap a head or a tail to change it. Adding is done without carrying: 11 + 01 = 10.');out=t.say();go()});
/* 22 a product trick */
widget('trick','Correct without knowing which one',t=>{const c=t.canvas(168);let [a,b,p,q]=(t.arg||'3,2,3,5').split(',').map(Number),out;const go=()=>{const g=c.clear(),ex=a*b,co=(a-p)*(b-q),res=ex-co;[['I₀ · I₁',ex,'teal'],['(I₀ − T₀) · (I₁ − T₁)',co,co?'red':'muted'],['difference',res,res===ex?'teal':'gold']].forEach(([s,v,f],i)=>{cel(g,8,12+i*50,206,38,s,'mist','ink',15);cel(g,224,12+i*50,88,38,mn(v),f,'white',18)});out('I₀ = '+a+', I₁ = '+b+' are the exact values. T₀ = '+p+', T₁ = '+q+' are the cheap ones. '+(a===p||b===q?'One cheap value is exact ('+(a===p?'T₀ = I₀':'T₁ = I₁')+'). So the second product is 0, and the difference is exactly I₀ · I₁. The other cheap value may be anything.':'No cheap value is exact, so the difference is wrong. In the proof this never happens where it matters.')+' Expanded, the difference is I₀T₁ + T₀I₁ − T₀T₁ = '+(a*q+p*b-p*q)+'.')};[['I₀',v=>a=v,()=>a],['I₁',v=>b=v,()=>b],['T₀',v=>p=v,()=>p],['T₁',v=>q=v,()=>q]].forEach(([s,f,h])=>t.slider(s,0,6,h(),v=>{f(v);go()}));out=t.say();go()});
/* 23 a vote with degrees */
const vote=(n,T)=>{const a0=Math.floor(n/2)+1;let m=2;while(m<100*(n+1)**2)m*=2;const d=Math.floor((m-1)/a0)+1;return{a0,m,d,left:T.map(t=>m-1-t*d),twice:T.map(t=>2*(m-1)-t*d)}};
widget('degvote','Votes use up degree',t=>{const c=t.canvas(214);let T=(t.arg||'3,1,1').split(',').map(Number),out;const go=()=>{const g=c.clear(),n=Math.max(1,sum(T)),v=vote(n,T),z=120/(v.m-1);T.forEach((k,i)=>{const x=20+i*102,win=k>=v.a0;[[x,1,v.left[i]],[x+42,2,v.twice[i]]].forEach(([u,f,l])=>{const h=f*(v.m-1)*z*.66;g.rect(u,170-h,34,h,'white','line',3);if(l>=0)g.rect(u,170-l*z*.66,34,l*z*.66,'teal','none',2);else g.text(u+17,158,'✗','red',18);g.text(u+17,180,f===1?'single':'double','muted',10.5)});g.text(x+38,200,'abc'[i]+': '+k+' vote'+(k===1?'':'s'),win?'gold':'ink',14)});const w=T.findIndex(k=>k>=v.a0);out(n+' voters, m = '+big(v.m)+'. Each vote takes d = '+big(v.d)+' away from the store of its letter. A single store holds '+big(v.m-1)+'. '+(w>=0?'Letter '+'abc'[w]+' has a majority of '+v.a0+' or more. Its single store is not enough ('+T[w]+' · '+v.d+' > '+(v.m-1)+'). Only the term survives in which this letter has the double store.':'No letter has '+v.a0+' votes. Then no single store is used up, and nothing is promised.'))};['a','b','c'].forEach((s,i)=>t.slider('Votes for '+s,0,6,T[i],v=>{T[i]=v;go()}));out=t.say();go()});
/* 24 count by a polynomial */
widget('counter','Count with a product',t=>{const c=t.canvas(196);let B=[...(t.arg||'10110')].map(Number),k=2,out;const go=()=>{const g=c.clear(),n=B.length,s=sum(B);B.forEach((b,i)=>{tap(cel(g,14+i*60,10,48,34,b,b?'teal':'mist',b?'white':'ink',17),()=>{B[i]=1-b;go()});g.text(38+i*60,56,b?'z':'1','ink',15)});g.text(160,78,'product = z'+up(s),'gold',17);span(n+1).forEach(j=>{cel(g,10+j*51,104,44,30,j===s?'1':'0',j===s?'teal':'mist',j===s?'white':'muted',15);g.text(32+j*51,146,'z'+up(j),'muted',12.5)});const pts=span(n+1).map(i=>i+1);g.text(160,176,'values at z = 1, …, '+(n+1)+': '+pts.map(z=>z**s).slice(0,4).map(big).join(', ')+' …','ink',12.5);out('Each site gives the factor z if its bit is 1, and 1 otherwise. The product is z'+up(s)+', because '+s+' bits are 1. The coefficients can be found from '+(n+1)+' values, and each value is a product of local factors.')};t.say()('Tap a bit to change it.');out=t.say();go()});
/* 25 reduce an exponent */
widget('reduce','Replace tᵐ by z·t',t=>{const c=t.canvas(170);let [m,a]=(t.arg||'4:6').split(':').map(Number),out;const go=()=>{const g=c.clear(),P=[[a,0]];while(P.at(-1)[0]>=m)P.push([P.at(-1)[0]-(m-1),P.at(-1)[1]+1]);const w=Math.min(96,300/P.length);P.forEach(([e,z],i)=>{cel(g,10+i*w,44,w-18,40,(z?(z>1?'z'+up(z):'z')+' ':'')+(e?'t'+up(e):'1'),i===P.length-1?(e===m-1?'gold':'mist'):'mint',i===P.length-1&&e===m-1?'white':'ink',15);if(i)g.arrow(10+i*w-16,64,10+i*w-3,64,'muted',2)});const [e,z]=P.at(-1);g.text(160,20,'t'+up(m)+' is replaced by z·t, so the exponent drops by '+(m-1),'ink',13);g.text(160,120,'coefficient of t'+up(m-1)+':  '+(e===m-1?(z?z>1?'z'+up(z):'z':'1'):'0'),e===m-1?'gold':'muted',18);g.text(160,150,e===m-1&&z<2?(z?'counts for the derivative at 0':'counts at z = 0'):'','teal',13);out('m = '+m+', total degree '+a+'. '+(e===m-1?'The end is t'+up(m-1)+', so the entry is a power of z. This happens for degrees '+(m-1)+', '+2*(m-1)+', '+3*(m-1)+', …':'The end is not t'+up(m-1)+', so the entry is 0.'))};t.slider('m',2,6,m,v=>{m=v;go()});t.slider('Total degree',0,18,a,v=>{a=v;go()});out=t.say();go()});
/* 26 degree tuples */
widget('degtuples','Three sites share a fixed total',t=>{const c=t.canvas(206);let [m,k]=(t.arg||'5:0').split(':').map(Number),out;const go=()=>{const g=c.clear(),L=[];for(let a=0;a<m;a++)for(let b=0;b<m;b++){const e=k?mod(m-1-a-b,m):m-1-a-b;if(e>=0)L.push([a,b,e])}const z=Math.min(38,170/m);span(m).forEach(a=>{g.text(24,22+a*z+z/2,a,'muted',12);g.text(38+a*z+z/2,12,a,'muted',12);span(m).forEach(b=>{const q=L.find(v=>v[0]===a&&v[1]===b);cel(g,38+b*z,22+a*z,z-3,z-3,q?q[2]:'',q?(a+b+q[2]>m-1?'sand':'mint'):'mist','ink',Math.min(15,z*.45))})});g.text(278,70,L.length,'gold',26);g.text(278,92,'entries','muted',12.5);out('Rows: degree at site 1. Columns: degree at site 2. In the cell stands the degree at site 3. '+(k?'Now only the remainder after division by '+m+' counts. Every cell is filled: '+m+' · '+m+' entries. If m is a power of the characteristic, a change of basis turns one table into the other.':'The sum is always '+(m-1)+'. There are '+L.length+' entries.'))};t.slider('m',2,8,m,v=>{m=v;go()});t.pick('Rule',[[0,'sum equals m − 1'],[1,'sum leaves remainder m − 1']],v=>{k=+v;go()}).value=k;out=t.say();go()});
/* 27 two shapes that overlap */
const PAIRS=[['two segments in a line',[[0,0],[80,0],[40,0]],[[40,0],[80,0],[160,0]]],['a square cut in two',[[0,0],[60,0],[60,100],[0,100]],[[60,0],[120,0],[120,100],[60,100]]],['two triangles, one side',[[0,50],[70,0],[70,100]],[[70,0],[70,100],[150,50]]],['two squares, one corner',[[0,0],[60,0],[60,60],[0,60]],[[60,60],[120,60],[120,110],[60,110]]]];
widget('hulls','Join and overlap',t=>{const c=t.canvas(216);let i=+t.arg||0,out;const go=()=>{const g=c.clear(),[,A,B]=PAIRS[i],I=A.filter(p=>B.some(q=>q.join()===p.join())),U=[...A,...B.filter(q=>!A.some(p=>p.join()===q.join()))],V=p=>[80+p[0],136-p[1]],w=[A,B,U,I].map(P=>semi(P)/20);if(semi(U)>0&&i)g.poly(hull(U).map(V),'mist','line',1.4);[[A,'teal'],[B,'purple']].forEach(([P,h])=>P.forEach(p=>g.circle(...V(p),I.some(q=>q.join()===p.join())?9:6,h)));I.forEach(p=>g.circle(...V(p),5,'gold'));const L=[['A',w[0],'teal'],['B',w[1],'purple'],['A ∪ B',w[2],'ink'],['A ∩ B',w[3],'gold']];L.forEach(([s,v,h],j)=>cel(g,6+j*78,160,74,26,s+': '+rnd(v),'mist',h,12.5));g.text(160,203,rnd(w[2])+' + '+rnd(w[3])+(Math.abs(w[2]+w[3]-w[0]-w[1])<1e-9?' = ':' ≤ ')+rnd(w[0])+' + '+rnd(w[1]),'gold',15);out('Widths of four sets of points. Together with the common part (gold) the union is never wider than the two sets one by one. This picture shows the inequality for the width of flat shapes.')};t.pick('Shapes',PAIRS.map((p,j)=>[j,p[0]]),v=>{i=+v;go()}).value=i;out=t.say();go()});
const hull=P=>{const Q=[...P].sort((a,b)=>a[0]-b[0]||a[1]-b[1]),X=(o,a,b)=>(a[0]-o[0])*(b[1]-o[1])-(a[1]-o[1])*(b[0]-o[0]),h=L=>{const H=[];for(const p of L){while(H.length>1&&X(H.at(-2),H.at(-1),p)<=0)H.pop();H.push(p)}H.pop();return H};return[...h(Q),...h(Q.reverse())]};
/* 28 adding shapes */
widget('mink','Add a segment to a shape',t=>{const c=t.canvas(206);let [a,l]=(t.arg||'30:60').split(':').map(Number),out;const go=()=>{const g=c.clear(),K=[[0,0],[70,10],[30,70]],v=[l*Math.cos(a*Math.PI/180),l*Math.sin(a*Math.PI/180)],S=[...K,...K.map(p=>[p[0]+v[0],p[1]+v[1]])],V=p=>[110+p[0],140-p[1]];g.poly(hull(S).map(V),'sand','gold',2);g.poly(K.map(V),'mint','teal',2);g.arrow(...V(K[2]),...V([K[2][0]+v[0],K[2][1]+v[1]]),'purple',3);const w=[semi(K)/20,l/20,semi(S)/20];g.text(160,186,rnd(w[0])+' + '+rnd(w[1])+' = '+rnd(w[2]),'gold',17);out('The green triangle is pushed along the arrow. The yellow shape is everything it passes over. Its width is the width of the triangle plus the length of the arrow, for every direction.')};t.slider('Direction',0,180,a,v=>{a=v;go()});t.slider('Length',0,90,l,v=>{l=v;go()});out=t.say();go()});
/* 29 average of rotations */
widget('spin','The average of rotated copies is round',t=>{const c=t.canvas(214);let n=+t.arg||3,out;const go=()=>{const g=c.clear(),K=[[60,0],[-20,30],[-30,-35]],A=span(360).map(i=>i*Math.PI/180),h=A.map(w=>sum(span(n).map(j=>supp(K,w-j*2*Math.PI/n)))/n),E=A.map((w,i)=>{const d=(h[(i+1)%360]-h[(i+359)%360])/(2*Math.PI/180);return[h[i]*Math.cos(w)-d*Math.sin(w),h[i]*Math.sin(w)+d*Math.cos(w)]}),V=p=>[160+p[0]*1.6,104-p[1]*1.6];span(Math.min(n,12)).forEach(j=>{const w=j*2*Math.PI/n,R=K.map(p=>[p[0]*Math.cos(w)-p[1]*Math.sin(w),p[0]*Math.sin(w)+p[1]*Math.cos(w)]);g.poly(R.map(V),'none','line',1)});g.poly(E.map(V),'mint','teal',2.6,.6);const av=sum(h)/360*Math.PI/20;out(n+' rotated cop'+(n>1?'ies':'y')+' of a triangle (grey) and their average (green). The width stays the same: '+rnd(av)+'. With more copies the average becomes a disc.')};t.slider('Copies',1,24,n,v=>{n=v;go()});out=t.say();go()});
/* 30 squares measure the difference */
widget('spread','Zero only if all are equal',t=>{const c=t.canvas(170);let X=(t.arg||'2,4,6').split(',').map(Number),out;const go=()=>{const g=c.clear(),x0=sum(X)/3,s=sum(X.map(x=>(x-x0)**2)),l=sum(X.map(x=>x*x))-3*x0*x0,V=x=>26+x*33;g.line(V(0),70,V(8),70,'ink',1.4);span(9).forEach(i=>{g.line(V(i),66,V(i),74,'ink',1);g.text(V(i),88,i,'muted',12)});g.line(V(x0),30,V(x0),74,'gold',2.4);g.text(V(x0),20,'mean '+rnd(x0),'gold',13);X.forEach((x,i)=>g.node(V(x),52-i*0,i+1,HUE[i],11));g.text(160,118,X.map(x=>x+'²').join(' + ')+' − 3 · '+rnd(x0)+'² = '+rnd(l),'ink',14.5);g.text(160,146,'sum of the squared distances = '+rnd(s),s<1e-9?'teal':'gold',15);out(s<1e-9?'All three numbers are equal to their mean. The exponent is 0, so this term survives at z = 0.':'The numbers are not all equal. The exponent is positive, so z to this power becomes 0 at z = 0.')};X.forEach((x,i)=>t.slider('x'+dn(i+1),0,8,x,v=>{X[i]=v;go()}));out=t.say();go()});
/* 31 words that differ a lot */
const CODE=(()=>{const d=dice(12);d(7);const L=[];while(L.length<8){const w=span(16).map(()=>d(2));if(L.every(v=>v.filter((x,i)=>x!==w[i]).length>=6))L.push(w)}return L})();
widget('codes','Split the voters by one letter',t=>{const c=t.canvas(226);let [j,off]=(t.arg||'0:').split(':'),out;j=+j;let act=span(8).map(i=>!(off||'').includes(i));const go=()=>{const g=c.clear();CODE.forEach((w,i)=>{const y=14+i*24;tap(cel(g,4,y,34,20,'x'+dn(i+1),act[i]?'gold':'mist',act[i]?'white':'muted',12.5),()=>{act[i]=!act[i];go()});w.forEach((b,q)=>cel(g,44+q*17,y,15,20,b,!act[i]?'white':q===j?(b?'purple':'teal'):'mist',!act[i]?'line':q===j?'white':'muted',12))});g.text(51+j*17,8,'▾','red',13);const n=act.filter(Boolean).length,a=CODE.filter((w,i)=>act[i]&&w[j]).length,S=span(16).map(q=>{const k=CODE.filter((w,i)=>act[i]&&w[q]).length;return Math.min(k,n-k)});g.text(160,216,'class 1: '+a+'     class 0: '+(n-a),'ink',14);out('Eight voters with words of 16 letters. Two words always differ in at least 6 places. Column '+(j+1)+' splits the '+n+' active voters into '+a+' and '+(n-a)+'. The best column has '+Math.max(...S)+' on the smaller side.')};t.slider('Column',1,16,j+1,v=>{j=v-1;go()});t.say()('Tap a voter to switch it on or off.');out=t.say();go()});
/* 32 two wires */
widget('wires3','Two short wires against one long distance',t=>{const c=t.canvas(196);let d=+t.arg||36,out;const go=()=>{const g=c.clear(),T=10*d,a=Math.sqrt(T*T-2*T+d),b=Math.sqrt(T*T+d);g.circle(20,60,10,'gold');g.circle(300,60,10,'gold');g.text(20,38,'U','ink',14);g.text(300,38,'V','ink',14);g.line(20,60,300,60,'line',1.4,'5 4');g.line(20,60,166,26,'teal',3);g.line(300,60,154,96,'purple',3);g.circle(166,26,7,'teal');g.circle(154,96,7,'purple');g.text(200,22,'class 1','teal',12.5);g.text(118,100,'class 2','purple',12.5);[['wire to U',a,'teal'],['wire to V',b,'purple'],['U to V',2*T,'gold'],['gap',2*T-a-b,'red']].forEach(([s,v,f],i)=>{g.text(8+i*78,130,s,'muted',11.5,'start');g.text(8+i*78,150,rnd(v,i===3?3:1),f,15,'start')});g.text(160,180,'the gap is always at least 0.9','red',13.5);out('Words of length d = '+d+', destinations at distance T = 10d = '+T+' from the middle. Class 1 lies one step nearer to U. This one step is enough: the two wires together are shorter than the distance from U to V by '+rnd(2*T-a-b,3)+'. The drawing is not to scale.')};t.slider('Length d',12,120,d,v=>{d=v;go()});out=t.say();go()});
/* 33 the anchor layers */
widget('layers','How thick are the anchors?',t=>{const c=t.canvas(214);let [s,z]=(t.arg||'2:0').split(':').map(Number),out;const go=()=>{const g=c.clear(),h=1.025,P=2.0005,D=P+2*h,S=s*4e-4,ts=(2*h-P-S*D)/2,Y=v=>104-v*78,th=ts*900;[[1,'A'],[-1,'B']].forEach(([q,n])=>{g.line(70,Y(q*h),250,Y(q*h),q>0?'teal':'purple',5);g.line(70,Y(q*h)+q*th,250,Y(q*h)+q*th,q>0?'teal':'purple',5);g.text(270,Y(q*h)+q*th/2,n,q>0?'teal':'purple',16)});g.rect(70,Y(h),180,Y(-h)-Y(h),'none','line',2);g.rect(150,98,20,12,'gold','none',3);g.text(182,104,'centre','muted',12,'start');if(z)g.poly([[70,Y(h)],[250,Y(h)],[160,104]],'sand','gold',2.4,.5);const w=(P+ts)/D;g.text(40,60,'width','muted',12);g.text(40,80,rnd(z?(1+Math.sqrt(1+h*h))/D:w,4),z?'gold':'teal',15);out(z?'One central point joined to A gives a triangle with sides 2 and twice √(1 + h²). Half its boundary, divided by D, is '+rnd((1+Math.sqrt(1+h*h))/D,3)+'. That is at least 0.06 more than the width of A, which is at most 0.5.':'h = 1.025, D = '+rnd(D,3)+'. The second layer lies t = '+rnd(ts,4)+' further in. Then each anchor has the width (1 − s)/2 = '+rnd((1-S)/2,5)+' with s = '+rnd(S,5)+'. The thickness is drawn much too large.')};t.pick('Surplus s',[[1,'ρ'],[2,'2ρ']],v=>{s=+v;go()}).value=s;t.pick('Show',[[0,'the layers'],[1,'one central point added']],v=>{z=+v;go()}).value=z;out=t.say();go()});
/* 34 the guard */
const guard=(A,B,V)=>{const L=[A,B,...V],n=V.length,cnt=x=>L.filter(y=>y===x).length,same=new Set(L).size===1,big1=Math.max(...[0,1,2,3].map(x=>V.filter(y=>y===x).length));return{same,anchor:!same&&(cnt(A)>1||cnt(B)>1),big:!same&&big1>.75*n,rep:!same&&new Set(L).size<L.length,max:big1}};
widget('guard','What does the guard stop?',t=>{const c=t.canvas(176);let C=[...(t.arg||'0123311223')].map(Number),out;const go=()=>{const g=c.clear(),q=guard(C[0],C[1],C.slice(2));C.forEach((x,i)=>{const X=i<2?20+i*48:134+((i-2)%4)*44,Y=i<2?44:24+Math.floor((i-2)/4)*42;tap(cel(g,X,Y,38,34,'abcd'[x],SOFT[x],'ink',17,i<2?'gold':'none'),()=>{C[i]=(C[i]+1)%4;go()})});g.text(62,30,'anchors','muted',12);g.text(218,12,'satellites','muted',12);const s=q.same?['passes, everything agrees','teal']:q.anchor?['stopped: an anchor letter repeats','red']:q.big?['stopped: a very large majority','red']:q.rep?['passes the guard, stopped later','gold']:['no repetition: nothing is asked','muted'];cel(g,30,122,260,38,s[0],s[1],'white',15);out(q.same?'All letters are equal. The guard returns its fixed tensor.':q.anchor?'One of the two anchor letters occurs a second time, but not all letters agree.':q.big?q.max+' of 8 satellites have the same letter. In this small model the limit is 3/4. In the paper it is 255/256.':q.rep?'Only satellite letters repeat, and none occurs too often. The recursive test of Section 11 has to deal with this.':'With four letters and ten places this cannot happen.')};t.say()('Tap a letter to change it.');out=t.say();go()});
/* 35 a polynomial that picks one label */
widget('pick1','One at its own label, zero at the others',t=>{const c=t.canvas(196);let [i,x]=(t.arg||'1:2').split(':').map(Number),out;const Z=[1,2,4,5],P=(i,u)=>Z.reduce((p,z,j)=>j===i?p:p*(u-z)/(Z[i]-z),1);const go=()=>{const g=c.clear(),X=u=>10+u*50,Y=v=>120-Math.max(-1.3,Math.min(2.2,v))*44;g.line(X(0),Y(0),X(6),Y(0),'ink',1.2);g.line(X(0),Y(1),X(6),Y(1),'line',1.2,'4 4');g.text(X(6)-4,Y(1)-9,'1','muted',12);let o=null;for(let u=.4;u<=5.7;u+=.05){const p=[X(u),Y(P(i,u))];if(o)g.line(...o,...p,'purple',2.4);o=p}Z.forEach((z,j)=>{g.circle(X(z),Y(j===i?1:0),7,j===i?'gold':'teal');g.text(X(z),Y(0)+18,z,'ink',13)});out('The labels are 1, 2, 4 and 5. The polynomial for label '+Z[i]+' is 1 there and 0 at the other three. So multiplying by its value at x keeps exactly the right term.')};t.pick('Label',Z.map((z,j)=>[j,String(z)]),v=>{i=+v;go()}).value=i;out=t.say();go()});
/* 36 how often can a group shrink */
widget('depth','How often can the group shrink?',t=>{const c=t.canvas(150);let [e,p]=(t.arg||'10:256').split(':').map(Number),out;const go=()=>{const g=c.clear(),n=2**e,D=Math.floor(lg(n)/-lg(1-1/p)),X=k=>14+k*290/Math.max(1,D);let o=null;for(let k=0;k<=60;k++){const u=k/60*D,q=[X(u),120-lg(n*(1-1/p)**u)/20*104];if(o)g.line(...o,...q,'teal',3);o=q}g.line(14,120,306,120,'ink',1.2);g.text(14,136,'step 0','muted',12,'start');g.text(306,136,'step '+big(D),'muted',12,'end');g.text(300,20,'at most '+big(D)+' steps','gold',16,'end');out('Start with '+big(n)+' voters. Each time at least 1/'+p+' of them drop out. As long as anybody is left, there were at most '+big(D)+' such steps. The number grows only like the logarithm: for the square of the size it is about twice as large.')};t.slider('Voters: 2 to the power',1,20,e,v=>{e=v;go()});t.pick('Lost each time',[[2,'at least 1/2'],[16,'at least 1/16'],[256,'at least 1/256, as in the paper']],v=>{p=+v;go()}).value=p;out=t.say();go()});
/* 37 four cost bounds */
widget('stages','The cost gets smaller in four steps',t=>{const c=t.canvas(196);let k=t.arg===undefined||t.arg===''?3:+t.arg,out;const N=['compare directly','small slope','logarithm','bounded'],F=[x=>x,x=>18+x/8,x=>Math.min(x,14+9*lg(1+x/14)),()=>40];const go=()=>{const g=c.clear(),X=x=>24+x*2.8,Y=v=>160-v*1.42;g.line(24,160,312,160,'ink',1.2);g.line(24,160,24,14,'ink',1.2);g.text(312,176,'bits of a letter','muted',12,'end');g.text(30,12,'cost','muted',12,'start');F.forEach((f,i)=>{if(i>k)return;let o=null;for(let x=0;x<=100;x+=2){const p=[X(x),Y(Math.min(f(x),100))];if(o)g.line(...o,...p,HUE[i],i===k?4:1.8);o=p}g.text(38,28+i*17,N[i],HUE[i],12.5,'start')});out(['Compare the two anchors directly. The cost grows with every bit, with slope 2ρ.','On the inner groups a recursive test costs only ρ/4 per bit, plus a fixed amount.','With this cheaper test the cost on the original groups grows only like a logarithm.','With slightly larger groups the cost stays below a fixed limit, however long the letters are.'][k]+' The curves show the shape only. The real constants are not known.')};t.slider('Step',1,4,k+1,v=>{k=v-1;go()});out=t.say();go()});
/* 38 the final numbers */
widget('final','How the bound depends on r',t=>{const c=t.canvas(176);let e=+t.arg||2,out;const go=()=>{const g=c.clear(),r=e===1?3:2**e,H=lg(2*r),L=lg(2*H),v=H**4*L**2.5,R=[['H = log₂(2r)',H,'teal'],['L = log₂(2H)',L,'purple'],['H⁴ · L^(5/2)',v,'gold'],['r⁵, the planar bound',r**5,'red']];R.forEach(([s,x,f],i)=>{g.text(8,16+i*42,s,'ink',13,'start');g.text(312,16+i*42,x<100?rnd(x):big(x),f,14.5,'end');g.rect(8,26+i*42,Math.max(2,Math.min(304,lg(1+x)*3.6)),10,f,'none',2)});out('r = '+big(r)+' petals. The logarithm of the base is at most a constant times '+big(v)+'. '+(r**5>v?'This is smaller than r⁵ = '+big(r**5)+'.':'For small r the simple planar bound r⁵ = '+big(r**5)+' is smaller.')+' Both formulas leave out unknown constants.')};t.slider('Petals: 3, or 2 to the power',1,30,e,v=>{e=v;go()});out=t.say();go()});
/* 39 two families multiplied */
flow('product','Multiply two families',['Family 1: six pairs without a sunflower of three.','Family 2: the same, but with six new elements.','Join each set of family 1 with each set of family 2. This gives 6 · 6 = 36 sets with four elements.','A sunflower among them would give a sunflower in family 1 or in family 2. So there is none. We tested all 7140 choices of three.'],(i,g)=>{const T=(x,y,c)=>{[[0,0],[44,0]].forEach(([u])=>{const P=[[x+u,y+34],[x+u+17,y],[x+u+34,y+34]];[[0,1],[1,2],[0,2]].forEach(([a,b])=>g.line(...P[a],...P[b],c,3));P.forEach(p=>g.circle(...p,5,'ink'))})};T(20,30,'teal');g.text(60,86,'6 sets','teal',13);if(i>0){T(20,110,'purple');g.text(60,166,'6 sets','purple',13)}if(i>1){span(36).forEach(k=>{const x=150+(k%6)*27,y=20+Math.floor(k/6)*25;g.rect(x,y,24,22,'mist',i===3?'teal':'line',3);g.line(x+4,y+7,x+20,y+7,'teal',3);g.line(x+4,y+15,x+20,y+15,'purple',3)});g.text(230,178,i===3?'no sunflower':'36 sets','gold',14)}},190);
/* 40 two offsets */
flow('offsets','Bring two results to the same form',['Branch 1 returns the extra tensor Q₁. Branch 2 returns another one, Q₂. Two different forms cannot be added.','Give each branch the missing one as a supply. It only passes through.','Now both return Q₁ and Q₂. The results can be added or subtracted, and the price of the common part is paid back.'],(i,g)=>{[[0,'branch 1','Q₁','Q₂'],[1,'branch 2','Q₂','Q₁']].forEach(([j,s,a,b])=>{const y=22+j*66;cel(g,8,y,86,44,s,'mist','ink',14);g.arrow(98,y+22,126,y+22,'muted',2);cel(g,132,y,70,44,'result','mint','ink',14);cel(g,206,y,46,44,a,j?'lilac':'sand','ink',16);if(i>0)cel(g,256,y,46,44,b,j?'sand':'lilac','ink',16,i===1?'red':'none')});g.text(160,164,['different forms','add the missing part','the same form'][i],i===2?'teal':i?'red':'gold',15)},178);
/* 41 domain and promise */
widget('promise','Domain and promise',t=>{const c=t.canvas(190);let k=t.arg===undefined||t.arg===''?1:+t.arg,out;const P=[[['outside','red'],'Outside the domain. Such an input must never reach the gate. A gate before it has to send it to 0.'],[['domain','gold'],'Inside the domain, but outside the promise. The result may be anything. But the price bound must hold.'],[['promise','teal'],'Inside the promise. Here the result is prescribed exactly, and the price bound holds as well.']];const go=()=>{const g=c.clear();tap([g.rect(6,8,308,150,k===0?'rose':'white','line',10)],()=>{k=0;go()});tap([g.rect(46,30,228,110,k===1?'sand':'white','gold',10)],()=>{k=1;go()});tap([g.rect(104,58,112,58,k===2?'mint':'white','teal',10)],()=>{k=2;go()});g.text(160,20,'all inputs','muted',13);g.text(160,44,'domain','gold',14);g.text(160,88,'promise','teal',15);g.text(160,176,P[k][0][0],P[k][0][1],15);out(P[k][1])};t.say()('Tap one of the three areas.');out=t.say();go()});
/* 42 adding costs */
widget('lsum','Costs of a sum',t=>{const c=t.canvas(150);let [x,y]=(t.arg||'5:3').split(':').map(Number),out;const go=()=>{const g=c.clear(),v=lg(2**x+2**y);[['cost x',x,'teal'],['cost y',y,'purple'],['cost of the sum',v,'gold']].forEach(([s,q,f],i)=>{g.text(8,24+i*44,s,'ink',13,'start');g.rect(110,12+i*44,Math.max(2,q*15),24,f,'none',3);g.text(118+q*15,25+i*44,rnd(q),'ink',14.5,'start')});out('log₂(2'+up(x)+' + 2'+up(y)+') = log₂ '+(2**x+2**y)+' = '+rnd(v)+'. This is at most 1 more than the larger cost. If one cost is much smaller, it hardly counts.')};t.slider('x',0,12,x,v=>{x=v;go()});t.slider('y',0,12,y,v=>{y=v;go()});out=t.say();go()});
/* 43 the extra term per copy */
widget('percopy','A fixed loss, shared by many copies',t=>{const c=t.canvas(150);let [d,e]=(t.arg||'4:2').split(':').map(Number),out;const go=()=>{const g=c.clear(),n=10**e;let o=null;const X=x=>26+x*46,Y=v=>120-v*30;g.line(26,120,310,120,'ink',1.2);for(let x=0;x<=6;x+=.1){const m=10**x,p=[X(x),Y(lg(d*m+1)/m)];if(o)g.line(...o,...p,'gold',2.6);o=p}const v=lg(d*n+1)/n;g.circle(X(e),Y(v),6,'red');span(7).forEach(i=>g.text(X(i),136,'10'+up(i),'muted',11.5));g.text(306,20,'extra cost per copy: '+(v<1e-3?v.toExponential(1).replace(/e-(\d+)/,(_,q)=>' · 10'+up('-'+q)):rnd(v,4)),'red',14,'end');out('n = '+big(n)+' copies, degree d = '+d+'. One needs dn + 1 = '+big(d*n+1)+' values. This costs log₂('+big(d*n+1)+') = '+rnd(lg(d*n+1))+' for all copies together. For one copy only the n-th part of it is left, and this goes to 0.')};t.slider('Copies: 10 to the power',0,6,e,v=>{e=v;go()});t.slider('Degree d',1,12,d,v=>{d=v;go()});out=t.say();go()});
/* 44 history */
widget('history','The base per element, old and new',t=>{const c=t.canvas(170);let e=+t.arg||3,out;const go=()=>{const g=c.clear(),k=10**e,A=2*k/Math.E,B=lg(k+1),R=[['1960: about 2k/e','1960',A,'red'],['2021: about log₂(k + 1)','2021',B,'gold'],['2026: a fixed number','2026',1,'teal']];R.forEach(([s,,v,f],i)=>{g.text(8,16+i*52,s,'ink',13,'start');g.rect(8,28+i*52,Math.max(4,lg(1+v)*7.6),18,f,'none',3);g.text(16+lg(1+v)*7.6,38+i*52,i===2?'does not grow':'× '+big(v),f,14,'start')});out('r = 3 petals, sets with k = '+big(k)+' elements. The bounds have the form baseᵏ. Shown is how the base grows with k, without the constant factors. For 1960 it is the k-th root of k! · 2ᵏ, for large k. The bound of 2026 is from a preprint.')};t.slider('Set size: 10 to the power',1,9,e,v=>{e=v;go()});out=t.say();go()});
/* 45 random containment */
widget('classes','One petal in each colour class',t=>{const c=t.canvas(160);let [r,q]=(t.arg||'3:20').split(':').map(Number),out;const go=()=>{const g=c.clear(),w=290/r;span(r).forEach(i=>{g.rect(12+i*w,20,w-8,70,SOFT[i%6],HUE[i%6],8);g.text(12+i*w+(w-8)/2,48,'colour '+(i+1),'ink',Math.min(13,w/5));g.text(12+i*w+(w-8)/2,70,'fails: '+q+'%','red',Math.min(13,w/5.4))});g.text(160,116,r+' · '+q+'% = '+r*q+'%',r*q<100?'teal':'red',18);g.text(160,142,r*q<100?'less than 100%':'100% or more',r*q<100?'teal':'red',13.5);out(r*q<100?'The chance that any class fails is at most '+r*q+'%. So sometimes no class fails. Then every colour contains a petal, and these petals are disjoint.':'The estimate is not good enough. It does not exclude that some class fails every time.')};t.slider('Colours r',2,8,r,v=>{r=v;go()});t.slider('Chance of failure in percent',1,60,q,v=>{q=v;go()});out=t.say();go()});
/* 46 price list */
widget('saving','What is paid, what comes back',t=>{const c=t.canvas(170);let k=t.arg===undefined||t.arg===''?0:+t.arg,out;const S=.12,Q=[['common value z',1],['mask of A',-(1-S)/2],['mask of B',-(1-S)/2],['cheap test at a repeated head',-.24]];const go=()=>{const g=c.clear();let x=0;const X=v=>40+v*196;Q.slice(0,k+1).forEach(([s,v],i)=>{const a=x,b=x+v;g.rect(X(Math.min(a,b)),14+i*34,Math.max(2,Math.abs(v)*196),24,v>0?'red':'teal','none',3);g.text(v>0?X(b)+6:X(a)+6,26+i*34,(v>0?'+ ':'− ')+(i===0?'1':i===3?'2s':'(1 − s)/2'),'ink',13,'start');x=b});g.line(X(0),6,X(0),152,'ink',1.4);g.text(X(0),162,'0','muted',12);out(['The correction needs the common value z at all sites. This costs 1 per bit.','Anchor A can compute its own mask from z and send it. That is cheaper than a full mask and gives back w(A) = (1 − s)/2.','The same for anchor B. Now s per bit is still open.','A head with a true repetition gives back 2s through the cheaper test. The total is now negative: each further bit helps.'][k]+' All numbers are per bit of the tail. The picture uses s = 0.12, much larger than in the proof.')};t.slider('Step',1,4,k+1,v=>{k=v-1;go()});out=t.say();go()});
/* 47 slot permutation */
flow('slots','Put the winner first',['Four letters, so four stores. All voters chose letter c. Only this store has lost a lot.','Every site knows the common letter c. So every site can move store c to the front.','Now the result no longer shows which letter won. It is always the same tensor.'],(i,g)=>{const O=i===0?[0,1,2,3]:[2,0,1,3];O.forEach((v,j)=>{const x=22+j*74;g.rect(x,30,60,100,'white','line',4);const h=v===2?34:96;g.rect(x+2,128-h,56,h,v===2?'gold':'teal','none',2);if(i<2)g.text(x+30,146,'abcd'[v],'ink',16);else g.text(x+30,146,'?','muted',16)});if(i===1)g.path('M200 24 Q126 -2 56 24','red',2.4)},164);
/* films */
const CC={teal:'#007769',purple:'#6947ae',gold:'#b95b0a',red:'#b53e4b',line:'#aebec8',mist:'#e9eef3',white:'#ffffff',mint:'#cfeae2',lilac:'#e2dcf5',sand:'#fbe7c6',rose:'#f6d3d3',ink:'#192c43'};
const RO=(g,R,x,y,f,z=34)=>R.forEach((r,i)=>[...r].forEach((s,j)=>{g.box(x+j*(z+6),y+i*(z+6),z,z,f(i,j),CC.line);g.text(x+j*(z+6)+z/2,y+i*(z+6)+z/2,s,16,CC.ink)}));
clip('idea','The proof in one minute',220,[[6,'Write each set as a word. Three words form a sunflower if every column is all equal or all different.',(g,s)=>{RO(g,['aeg','aeh','afi'],100,40,(i,j)=>s<2?CC.mist:j===0?CC.sand:j===2&&s>4?CC.mint:j===1&&s>3?CC.rose:CC.mist);if(s>3)g.text(157,188,'✗',22,CC.red)}],
 [7,'Give each of r groups a free choice of a word. Then test every column. A partly repeated column kills the choice.',(g,s)=>{const k=Math.floor(s*11);span(64).forEach(i=>{const a=i%8,b=Math.floor(i/8),dead=a!==b&&(i*37%64)<k;g.box(110+a*23,16+b*23,20,20,a===b?CC.teal:dead?CC.white:CC.mint,dead?CC.mist:CC.line)})}],
 [6,'Without a sunflower, only the diagonal survives. All groups now share the same word.',(g,s)=>{span(8).forEach(i=>g.box(110+i*23,16+i*23,20,20,CC.teal,CC.teal));if(s>2)g.text(330,110,'one word',17,CC.teal)}],
 [7,'Sharing has a price: ρ times the logarithm of the number of words. The tests can pay only a fixed amount per column.',(g,s)=>{const w=Math.min(1,s/3);g.text(60,60,'price',16,CC.gold);g.box(110,42,240*w,36,CC.gold,CC.gold);if(s>3){g.text(60,140,'tests',16,CC.teal);span(6).forEach(i=>{if(s>3+i*.4)g.box(110+i*42,122,38,36,CC.teal,CC.white)})}}],
 [7,'The hard part: the letters may have very long names. So each test shortens the names and then takes back the mistakes.',(g,s)=>{const n=Math.max(2,12-Math.floor(s*1.6));span(12).forEach(i=>{const on=i<n;g.box(56+i*24,60,21,34,on?CC.lilac:CC.white,on?CC.purple:CC.mist);g.box(56+i*24,120,21,34,on?CC.lilac:CC.white,on?CC.purple:CC.mist)});g.text(200,190,n+' bits left',17,CC.purple)}],
 [6,'The mistakes cost less and less. Their sum stays bounded. So the number of sets is at most a fixed number to the power k.',(g,s)=>{let x=50;span(14).forEach(i=>{const w=110*.68**i;if(s>i*.25){if(w>8)g.box(x,90,w-2,40,i%2?CC.teal:CC.mint,CC.teal)}x+=w});g.line([[50+110/.32,70],[50+110/.32,150]],CC.red,3)}]]);
clip('repair','Shorten, and repair the mistake',220,[[6,'Five letters, written as head and tail. P and R have the same letter. The others are different.',(g,s)=>{NAMES.forEach((n,i)=>{const x=50+i*62,h=[0,1,2,2,3][i],v=[2,1,3,3,2][i];g.text(x+24,24,n,16,CC.ink);g.box(x,40,24,34,[CC.mint,CC.sand,CC.lilac,CC.lilac,CC.mist][i],CC.line);g.text(x+12,57,bin(h,2),13,CC.ink);g.box(x+26,40,24,34,CC.white,CC.line);g.text(x+38,57,bin(v,2),13,CC.ink)})}],
 [7,'Now add a mask to each tail. People with the same head use the same mask. For some masks all tails become equal.',(g,s)=>{NAMES.forEach((n,i)=>{const x=50+i*62,v=[2,1,3,3,2][i],m=v^1;g.text(x+24,24,n,16,CC.ink);g.text(x+24,60,bin(v,2),18,CC.ink);if(s>1+i*.4)g.text(x+24,96,'+ '+bin(m,2),17,CC.purple);if(s>3.4){g.box(x+4,122,42,36,CC.teal,CC.teal);g.text(x+25,140,'01',18,CC.white)}})}],
 [6,'The short test now sees five equal tails. It says yes, although the letters were different. This is a false tie.',(g,s)=>{span(5).forEach(i=>{g.box(54+i*62,60,42,36,CC.teal,CC.teal);g.text(75+i*62,78,'01',18,CC.white)});g.text(200,150,s>2?'false tie':'yes?',26,s>2?CC.red:CC.gold)}],
 [7,'But the masks of a false tie are known exactly: one set of masks for each common value. So one can build the same mistake again and subtract it.',(g,s)=>{const w=Math.max(0,1-Math.max(0,s-3)/2);[0,1,2,3].forEach(z=>{g.box(70+z*68,50,56,36,CC.rose,CC.red);g.text(98+z*68,68,bin(z,2),17,CC.ink);if(s>1.5){g.box(70+z*68,120,56,36,CC.lilac,CC.purple);g.text(98+z*68,138,'− '+bin(z,2),17,CC.ink)}});if(w<.2)g.line([[60,68],[340,68]],CC.red,4)}],
 [5,'What is left is a correct test. It worked with shorter names, so it was cheaper.',(g,s)=>{g.box(120,70,160,60,CC.mint,CC.teal);g.text(200,100,'correct',26,CC.teal)}]]);
window.OTHER13={kind,FAM,isSun,fac,TRI,cols,rain,RUL,semi,supp,SHP,planar,box,nrm,dot,EQ,par,solve,vote,PAIRS,hull,CODE,guard,sum,span,lg};
})();
