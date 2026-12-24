'use strict';
window.paperScenes={
  progression:{title:'Squares among the first twelve terms',last:11,draw(i,g){
    let hits=0;
    for(let j=0;j<12;j++){
      const n=1+24*j,r=Math.sqrt(n),active=j<=i,yes=active&&Number.isInteger(r),x=10+50*(j%6),y=16+65*Math.floor(j/6);
      if(yes)hits++;
      g.rect(x,y,46,55,yes?'mint':'mist',j===i?'gold':'none');
      g.text(x+23,y+17,n,active?'ink':'muted',14);
      if(active)g.text(x+23,y+39,yes?r+'²':'–',yes?'teal':'muted',14);
    }
    g.text(160,162,hits+' squares in '+(i+1)+' terms','ink',16);
    const n=1+i*24,r=Math.floor(Math.sqrt(n));
    return n===r*r?n+' is a square. Its positive root is '+r+'.':n+' falls between '+r+'² and '+(r+1)+'².';
  }},
  angles:{title:'Square the five complex numbers',last:8,draw(i,g){
    const x=30,y=160,R=142,t=i/8;
    g.line(x,8,x,y); g.line(x,y,195,y);
    g.path('M30 18 A142 142 0 0 1 172 160','line',1.5);
    const pairs=[[127,11],[125,25],[115,55],[113,59],[95,85]];
    pairs.forEach(([a,b],j)=>{
      const angle=Math.atan2(b,a)*(1+t),u=x+R*Math.cos(angle),v=y-R*Math.sin(angle);
      g.line(x,y,u,v,j===1?'gold':'teal',1.3);g.circle(u,v,2.7,j===1?'gold':'teal');
    });
    g.text(240,28,i===8?'z²':i?'turning':'z','ink',18);
    g.text(246,80,'(125, 25)','gold');
    g.text(246,105,(Math.atan2(25,125)*(1+t)*180/Math.PI).toFixed(1)+'°','ink',18);
    return i===8?'The orange point has become (15,000, 6,250). Every pair stays in the same angular order.':'Both circles are drawn to the same size. Each angle increases towards twice its initial value.';
  }},
  pairings:{title:'A balanced split on four indices',last:2,draw(i,g){
    const pts=[[95,30],[225,30],[225,126],[95,126]],pairs=[[[0,1],[2,3]],[[0,3],[1,2]],[[0,2],[1,3]]][i];
    pairs.forEach(([a,b])=>g.line(...pts[a],...pts[b],i?'muted':'gold',4));
    pts.forEach(([x,y],j)=>{g.circle(x,y,17,j<2?'teal':'purple');g.text(x,y,j+1,'white',16);});
    g.text(160,166,'Pairing '+(i+1)+'   ·   '+(i?'0 + 0 = 0':'e + e = 2e'),'ink',15);
    return i?'Each pair crosses between colours. This prime contributes no rounded exponent to this pairing.':'Indices 1 and 2 have label zero. Indices 3 and 4 have label one. Matching within colours contributes twice the prime exponent.';
  }},
  cuts:{title:'Across a cut of the five points',last:5,draw(i,g){
    const pts=Array.from({length:5},(_,k)=>[151+86*Math.cos(2*Math.PI*k/5),83+65*Math.sin(2*Math.PI*k/5)]);
    for(let a=0;a<i;a++)for(let b=i;b<5;b++)g.line(...pts[a],...pts[b],'gold',2);
    pts.forEach(([x,y],j)=>{g.circle(x,y,12,j<i?'teal':'purple');g.text(x,y,j+1,'white');});
    g.text(160,175,i+' × '+(5-i)+' = '+i*(5-i)+' separated pairs','ink',14);
    return i===2||i===3?'Six pairs cross. Remove any one point from the larger group to get a two-two split.':i===0||i===5?'One colour occupies every point. No pair is separated.':'The lone point is separated from each of the other four. A balanced split records two more pairs.';
  }},
  residues:{title:'Roots of 1 modulo 24',last:5,draw(i,g){
    const mod=i<2?8:i<4?3:24;
    for(let j=0;j<24;j++){
      const x=6+39*(j%8),y=34+38*Math.floor(j/8),match=(j*j)%mod===1;
      g.rect(x,y,35,31,match&&i%2?'teal':'mist');
      g.text(x+17.5,y+16,j,match&&i%2?'white':'ink',14);
    }
    g.text(160,14,'x² ≡ 1   (mod '+mod+')','ink',16);
    g.text(160,165,i%2?['All odd residues','All residues coprime to 3','Both tests together'][Math.floor(i/2)]:'Which residues pass?','muted',14);
    return ['Test one complete period modulo eight three times.','Every odd square leaves remainder one modulo eight.','Now test the factor three independently.','Only the multiples of three fail here.','Combine the two tests by keeping their intersection.','There are 4 × 2 = 8 roots modulo 24. The pattern repeats every 24 integers.'][i];
  }}
};
// Recalculate every pair on the circle used by the interactive example.
window.paperScenes.factors={title:'Ten pairs on the 16,250 circle',last:9,draw(i,g){
  const pts=[[127,11],[125,25],[115,55],[113,59],[95,85]],pairs=[];
  for(let a=0;a<5;a++)for(let b=a+1;b<5;b++)pairs.push([a,b]);
  const [j,k]=pairs[i],[x,y]=pts[j],[u,v]=pts[k];
  let a=x,b=y,c=u,d=v;
  while(c||d){
    const n=c*c+d*d,r=Math.round((a*c+b*d)/n),s=Math.round((b*c-a*d)/n);
    [a,b,c,d]=[c,d,a-r*c+s*d,b-r*d-s*c];
  }
  const Kp=a*a+b*b,K=16250/Kp,A=x*x-y*y,B=2*x*y,C=u*u-v*v,D=2*u*v;
  const jm=(A*D-B*C)/(24*Kp*Kp),jp=(A*D+B*C)/(24*K*K);
  const show=n=>n.toLocaleString('en-AU');
  g.text(160,14,'Points '+(j+1)+' and '+(k+1),'muted',13);
  [pts[j],pts[k]].forEach(([t,h],e)=>{
    let cx=82+156*e;
    g.rect(cx-69,29,138,34,'mint');g.text(cx,46,t+' + '+h+'i','ink',16);
    g.line(cx,63,160,79,'teal');
  });
  g.text(160,94,'K′ × K = '+show(Kp)+' × '+show(K),'ink',15);
  g.text(160,122,'J⁻ × J⁺ = '+show(jm)+' × '+show(jp),'teal',15);
  g.text(160,154,(A/24)+'² − '+(C/24)+'² = '+show(jm*jp),'ink',16);
  return 'The Gaussian gcd has norm '+show(Kp)+'. Divide D = '+show(A*D-B*C)+' by 24(K′)² and E = '+show(A*D+B*C)+' by 24K². The bottom line checks equation (4).';
}};
window.paperScenes.powers={title:'How much of the fourth power remains?',last:8,draw(i,g){
  const epsilon=i/24,used=3*(1+epsilon),left=4-used;
  g.text(160,21,'ε = '+(i===0?'0':i+'/24'),'ink',16);
  for(let j=0;j<4;j++){
    g.rect(20+j*70,43,68,38,'mint');
    g.text(54+j*70,62,'M','teal',15);
  }
  g.rect(20,98,70*used,28,'purple');
  if(left>0)g.rect(20+70*used,98,70*left,28,'gold');
  g.text(160,151,'4 − '+used.toFixed(3)+' = '+left.toFixed(3),'ink',16);
  return i===8?'At ε = 1/3 the exponent is zero. This estimate can no longer bound M.':(i===0?'Start at the limiting case of zero loss. ':i===6?'This is the exponent used in the Lean reduction. ':'')+'Purple marks the exponent consumed by abc. The gold remainder is the positive exponent of M used to bound the bases.';
}};
