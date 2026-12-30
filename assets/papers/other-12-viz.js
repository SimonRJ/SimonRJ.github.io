'use strict';
window.scenesBefore=window.paperScenes||{};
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
window.paperScenes=Object.assign(window.scenesBefore,window.paperScenes);

// Pictures for the notes. Squares, Gaussian gcds and cuts are computed here; See also checks/other-12.js.
(()=>{
'use strict';
const {steps,widget}=W;
const mn=v=>String(v).replace(/-/g,'−'),cl=(v,a,b)=>Math.max(a,Math.min(b,v)),args=(t,d)=>{const a=t.arg==null||t.arg===''?[]:String(t.arg).split(',').map(Number);return d.map((v,i)=>i<a.length&&!isNaN(a[i])?a[i]:v)},sup=n=>String(n).replace(/\d/g,q=>'⁰¹²³⁴⁵⁶⁷⁸⁹'[q]),sub=n=>String(n).replace(/\d/g,q=>'₀₁₂₃₄₅₆₇₈₉'[q]);
const memo=f=>{const m=new Map();return(...a)=>{const k=a.join();if(!m.has(k))m.set(k,f(...a));return m.get(k)}},sel=(t,l,o,v,f)=>{const s=t.pick(l,o,x=>f(+x));s.value=String(v);return s};
const range=n=>Array.from({length:Math.max(0,n)},(_,i)=>i),sum=a=>a.reduce((x,y)=>x+y,0),prod=a=>a.reduce((x,y)=>x*y,1);
const nd=(g,x,y,s,f='white',r=12)=>g.node(x,y,s,f,r,['gold','teal','purple','ink','red'].includes(f)?'white':'ink','line');
const f2=v=>mn((+v).toFixed(2)),f3=v=>mn((+v).toFixed(3)),sci=v=>{if(!v)return'0';const e=Math.floor(Math.log10(Math.abs(v)));if(e>-4&&e<5)return mn(+v.toPrecision(3));return mn((v/10**e).toFixed(2))+' · 10'+(e<0?'⁻':'')+sup(Math.abs(e))};
const curve=(g,f,a,b,X,Y,c='teal',w=2.5,N=80)=>{let d='',pen=0;for(let i=0;i<=N;i++){const x=a+(b-a)*i/N,y=f(x);if(!isFinite(y)){pen=0;continue}d+=(pen?'L':'M')+X(x).toFixed(1)+' '+Y(y).toFixed(1);pen=1}g.path(d,c,w)};
const gcd=(a,b)=>b?gcd(b,a%b):Math.abs(a),dist=x=>Math.abs(x-Math.round(x));

const isSq=v=>{const r=Math.round(Math.sqrt(v));return v>=0&&r*r===v},PR=[[1,1,'1, 2, 3, …'],[1,24,'1, 25, 49, …'],[1,120,'1, 121, 241, …'],[1,5,'1, 6, 11, …'],[3,7,'3, 10, 17, …']];
const radOf=n=>{let r=1,x=n;for(let p=2;p*p<=x;p++)if(x%p===0){r*=p;while(x%p===0)x/=p}return x>1?r*x:r},fac=n=>{const f=[];let x=n;for(let p=2;p*p<=x;p++)if(x%p===0){let e=0;while(x%p===0){x/=p;e++}f.push([p,e])}if(x>1)f.push([x,1]);return f};
const facS=n=>fac(n).map(([p,e])=>p+(e>1?sup(e):'')).join(' · ');
const G16=[[127,11],[125,25],[115,55],[113,59],[95,85]],Sx=16250,D16=G16.map(([x,y])=>(x*x-y*y)/24);
const gm=(a,b)=>[a[0]*b[0]-a[1]*b[1],a[0]*b[1]+a[1]*b[0]],gdv=(a,b)=>{const n=b[0]*b[0]+b[1]*b[1];return[Math.round((a[0]*b[0]+a[1]*b[1])/n),Math.round((a[1]*b[0]-a[0]*b[1])/n)]},ggd=(a,b)=>{while(b[0]||b[1]){const q=gdv(a,b),m=gm(q,b),r=[a[0]-m[0],a[1]-m[1]];a=b;b=r}return a};
const vpi=(z,pi)=>{let v=0;for(;;){const q=gdv(z,pi),m=gm(q,pi);if(m[0]!==z[0]||m[1]!==z[1])return v;z=q;v++}};
widget('howmany','Squares in a progression',t=>{const c=t.canvas(170);let [k,L]=args(t,[1,100]),out;const go=()=>{const g=c.clear(),[a,q]=PR[k],X=v=>30+272*v/L,Ns=[];let m=0;for(let n=0;n<L;n++){if(isSq(a+q*n))m++;Ns.push(m)}g.line(30,150,302,150);curve(g,v=>Math.sqrt(v),0,L,X,v=>150-130*v/Math.max(Ns[L-1],Math.sqrt(L))/1.05,'gold',1.8);let d='';Ns.forEach((v,n)=>d+=(n?'L':'M')+X(n+1).toFixed(1)+' '+(150-130*v/Math.max(Ns[L-1],Math.sqrt(L))/1.05).toFixed(1));g.path(d,'teal',2.4);g.text(300,164,'N','muted',12,'end');g.text(36,18,'squares so far','teal',12,'start');g.text(36,34,'√N','gold',12,'start');out(`${PR[k][2]}: among the first ${L} terms there are ${m} squares. √${L} ≈ ${Math.sqrt(L).toFixed(1)}. The ratio is ${(m/Math.sqrt(L)).toFixed(2)}.`)};sel(t,'Progression',PR.map((p,i)=>[i,p[2]]),k,v=>{k=v;go()});t.slider('N =',10,2000,L,v=>{L=v;go()},10);out=t.say();go()});
widget('rad','The radical of a number',t=>{const c=t.canvas(120);const L=[12,72,1000,16250,4374,1024,30030];let [k]=args(t,[3]),out;const go=()=>{const g=c.clear(),n=L[k],F=fac(n),w=280/F.length;F.forEach(([p,e],i)=>{g.cell(20+i*w,14,w-6,40,p+(e>1?sup(e):''),'mint','ink',18);g.cell(20+i*w,66,w-6,40,p,'sand','ink',18)});out(`${n} = ${facS(n)}. Keep each prime once: rad(${n}) = ${radOf(n)}.`)};sel(t,'Number',L.map((n,i)=>[i,n]),k,v=>{k=v;go()});out=t.say();go()});
const ABC=[[1,2,3],[1,8,9],[5,27,32],[1,48,49],[1,63,64],[1,80,81],[32,49,81],[1,4374,4375],[2,6436341,6436343],[3,125,128]];
widget('abc','Large sums with small radicals',t=>{const c=t.canvas(140);let [k]=args(t,[7]),out;const go=()=>{const g=c.clear(),[U,V,W]=ABC[k],r=radOf(U*V*W),lw=Math.log(W),lr=Math.log(r);g.text(160,22,`${U} + ${V} = ${W}`,'ink',17);g.rect(20,46,280*lr/Math.max(lw,lr),22,'sand','none',3);g.text(26,57,'log rad = '+lr.toFixed(2),'ink',13,'start');g.rect(20,80,280*lw/Math.max(lw,lr),22,'mint','none',3);g.text(26,91,'log W = '+lw.toFixed(2),'ink',13,'start');out(`rad(${U} · ${V} · ${W}) = ${r}. W is about rad to the power ${(lw/lr).toFixed(3)}. abc says: for each ε > 0, powers above 1 + ε happen only finitely often.`)};sel(t,'Example',ABC.map((x,i)=>[i,x.join(' ')]),k,v=>{k=v;go()});out=t.say();go()});
steps('norm','Make the start and the step coprime',['The progression 24, 32, 40, … has a = 24 and q = 8. Their gcd is 8 = 2² · 2.','A square term 8(3 + n) needs 3 + n = 2k². So only odd n can give squares.','Take n = 1, 3, 5, … and divide by 16. This gives 2, 3, 4, 5, …','The squares 64, 144 and 256 become 4, 9 and 16. Now the start 2 and the step 1 are coprime.'],(i,g)=>{const T=range(16).map(n=>24+8*n);T.forEach((v,n)=>{const on=i>0&&n%2===1,sq=isSq(v);g.cell(8+(n%8)*38,10+Math.floor(n/8)*34,35,30,v,sq?'gold':on?'mint':'mist',sq?'white':'ink',12)});if(i>1)range(8).forEach(k=>{const v=(24+8*(2*k+1))/16;g.cell(8+k*38,92,35,30,v,isSq(v)?'gold':'sky',isSq(v)?'white':'ink',13)});if(i>2)g.text(160,140,'64 → 4,   144 → 9,   256 → 16','ink',14)},152);
widget('sums','Pairs with the same index sum',t=>{const c=t.canvas(170);let [L]=args(t,[700]),out;const go=()=>{const g=c.clear(),I=[];for(let n=0;n<L;n++)if(isSq(1+24*n))I.push(n);const by={};I.forEach((u,i)=>I.slice(0,i).forEach(v=>{by[u+v]=(by[u+v]||0)+1}));const H=[0,0,0,0,0,0,0,0];Object.values(by).forEach(v=>H[Math.min(7,v)]++);const M=Math.max(...H.slice(1));H.slice(1).forEach((v,i)=>{g.rect(26+i*40,140-110*v/M,32,Math.max(1,110*v/M),i>=4?'gold':'teal','none',2);g.text(42+i*40,130-110*v/M,v,'ink',12);g.text(42+i*40,154,i+1+(i===6?'+':''),'muted',12)});const best=Object.entries(by).sort((a,b)=>b[1]-a[1])[0];out(`1, 25, 49, …, first ${L} terms: ${I.length} squares and ${I.length*(I.length-1)/2} pairs. Bars: how many index sums occur once, twice, and so on. The most common sum is ${best[0]}, with ${best[1]} pairs.`)};t.slider('N =',50,3000,L,v=>{L=v;go()},50);out=t.say();go()});
widget('circle','Five points on one circle',t=>{const c=t.canvas(200);let [k]=args(t,[2]),out;const go=()=>{const g=c.clear(),r=Math.sqrt(Sx),s=170/r,O=[30,186],to=([x,y])=>[O[0]+x*s,O[1]-y*s];g.path(`M${O[0]+170} ${O[1]}A170 170 0 0 0 ${O[0]} ${O[1]-170}`,'line',1.5);g.line(...O,O[0]+170,O[1]-170,'line',1,1);G16.forEach((p,i)=>{g.line(...O,...to(p),i===k?'gold':'mist',i===k?2:1);g.circle(...to(p),i===k?7:5,i===k?'gold':'teal','white');g.text(to(p)[0]+(i===2?-12:10),to(p)[1]+(i===2?10:-4),'z'+sub(i+1),'ink',12,i===2?'end':'start')});const [x,y]=G16[k];g.text(300,40,`${x}² + ${y}²`,'ink',14,'end');g.text(300,62,'= 16250','ink',14,'end');g.text(300,96,'d = '+D16[k],'teal',15,'end');out(`z${sub(k+1)} = ${x} + ${y}i. ${x}² − ${y}² = ${x*x-y*y} = 24 · ${D16[k]}. The angle grows from z₁ to z₅, and d falls.`)};t.slider('Point:',1,5,k+1,v=>{k=v-1;go()});out=t.say();go()});
steps('minor','A minor is an area',['Two vectors (aᵢ, bᵢ) and (aⱼ, bⱼ). Here they are the squares of z₁ and z₃.','The parallelogram spanned by them has the area aᵢbⱼ − bᵢaⱼ. This is D.','E = aᵢbⱼ + bᵢaⱼ is the area after one vector is reflected at the first axis.'],(i,g)=>{const z=p=>[p[0]*p[0]-p[1]*p[1],2*p[0]*p[1]],u=z(G16[0]),v=z(G16[2]),s=150/Sx,O=[60,150],to=p=>[O[0]+p[0]*s,O[1]-p[1]*s];if(i>0)g.poly([O,to(u),to([u[0]+v[0],u[1]+v[1]]),to(v)],'mint','teal',1.5);if(i>1){const w=[v[0],-v[1]];g.poly([O,to(w),to([u[0]+w[0],u[1]+w[1]]),to(u)],'lilac','purple',1.2)}g.arrow(...O,...to(u),'teal',2.8);g.arrow(...O,...to(v),'gold',2.8);g.text(to(u)[0]+6,to(u)[1],'z₁²','teal',13,'start');g.text(to(v)[0]+6,to(v)[1]-4,'z₃²','gold',13,'start');const D=u[0]*v[1]-u[1]*v[0],E=u[0]*v[1]+u[1]*v[0];if(i)g.text(14,16,'D = '+D.toLocaleString('en'),'teal',12,'start');if(i>1)g.text(14,34,'E = '+E.toLocaleString('en'),'purple',12,'start')},170);
const PAIRS=[];for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)PAIRS.push([i,j]);
const PD=memo(k=>{const [i,j]=PAIRS[k],gg=ggd(G16[i].slice(),G16[j].slice()),Kp=gg[0]**2+gg[1]**2,K=Sx/Kp,z=p=>[p[0]*p[0]-p[1]*p[1],2*p[0]*p[1]],u=z(G16[i]),v=z(G16[j]),D=u[0]*v[1]-u[1]*v[0],E=u[0]*v[1]+u[1]*v[0];return{i,j,gg,Kp,K,D,E,Jm:D/24/Kp/Kp,Jp:E/24/K/K}});
widget('gcdz','The common factor of two points',t=>{const c=t.canvas(150);let [k]=args(t,[0]),out;const go=()=>{const g=c.clear(),P=PD(k);[[`z${sub(P.i+1)} = ${G16[P.i][0]} + ${G16[P.i][1]}i`,'mist'],[`z${sub(P.j+1)} = ${G16[P.j][0]} + ${G16[P.j][1]}i`,'mist'],[`gcd = ${P.gg[0]} ${P.gg[1]<0?'−':'+'} ${Math.abs(P.gg[1])}i`,'sand']].forEach(([s,f],r)=>g.cell(14,8+r*34,180,28,s,f,'ink',13));g.cell(206,8,100,28,"K' = "+P.Kp,'mint','ink',13);g.cell(206,42,100,28,'K = '+P.K,'lilac','ink',13);g.cell(206,76,100,28,'K · K\' = '+Sx,'mist','ink',12);g.text(160,132,'J⁻ = '+P.Jm+',   J⁺ = '+P.Jp+',   J⁻ · J⁺ = '+P.Jm*P.Jp,'ink',13);out(`d${sub(P.i+1)}² − d${sub(P.j+1)}² = ${D16[P.i]}² − ${D16[P.j]}² = ${D16[P.i]**2-D16[P.j]**2}. That is exactly J⁻ · J⁺.`)};sel(t,'Pair',PAIRS.map((p,i)=>[i,(p[0]+1)+' and '+(p[1]+1)]),k,v=>{k=v;go()});out=t.say();go()});
widget('pluck','Three products, one equation',t=>{const c=t.canvas(150);const Q=[[0,1,2,3],[0,1,2,4],[0,1,3,4],[0,2,3,4],[1,2,3,4]];let [k]=args(t,[0]),out;const go=()=>{const g=c.clear(),q=Q[k],z=p=>[p[0]*p[0]-p[1]*p[1],2*p[0]*p[1]],V=q.map(i=>z(G16[i])),D=(a,b)=>BigInt(V[a][0])*BigInt(V[b][1])-BigInt(V[a][1])*BigInt(V[b][0]),T=[D(0,1)*D(2,3),D(0,3)*D(1,2),D(0,2)*D(1,3)],M=Number(T[2]);[['D₁₂D₃₄',T[0],'teal',0,14],['D₁₄D₂₃',T[1],'gold',Number(T[0]),30],['D₁₃D₂₄',T[2],'purple',0,90]].forEach(([s,v,f,o,ly],r)=>{const y=r<2?40:100,w=Number(v)/M*270;g.rect(24+270*o/M,y,Math.max(2,w),24,f,'none',2);g.text(24,ly,s+' = '+v.toLocaleString('en'),f,12,'start')});out(`Points ${q.map(i=>i+1).join(', ')}: the first two products together are exactly the third. ${T[0]+T[1]===T[2]?'Checked with whole numbers.':''}`)};sel(t,'Four points',Q.map((q,i)=>[i,q.map(x=>x+1).join(', ')]),k,v=>{k=v;go()});out=t.say();go()});
const PI5=[2,1],PI13=[3,2];
widget('labels','How each point divides at a prime',t=>{const c=t.canvas(170);let [k]=args(t,[0]),out;const go=()=>{const g=c.clear(),pr=[[5,4,PI5],[13,1,PI13]][k],[p,e,pi]=pr;g.text(70,18,'α','muted',13);g.text(130,18,'e − α','muted',13);g.text(200,18,'β','muted',13);g.text(251,18,'|α−eβ|','muted',11);g.text(291,18,'vₚ(d)','muted',11);G16.forEach((zz,i)=>{const a=vpi(zz.slice(),pi),b=2*a>e?1:0,y=34+i*26;g.text(26,y+10,'z'+sub(i+1),'ink',13);g.cell(52,y,36,22,a,'mint','ink',13);g.cell(112,y,36,22,e-a,'lilac','ink',13);g.cell(182,y,36,22,b,b?'gold':'sky',b?'white':'ink',13);g.cell(236,y,30,22,Math.abs(a-e*b),'mist','ink',13);g.cell(276,y,30,22,fac(D16[i]).filter(f=>f[0]===p).map(f=>f[1]).concat([0])[0],'mist','ink',13)});out(`The prime ${p} divides 16250 exactly ${e} time${e>1?'s':''}. It splits into π = ${pi[0]} + ${pi[1]}i and its mirror image. α counts how often π divides each point. β rounds α/e to 0 or 1.`)};sel(t,'Prime',[[0,'5'],[1,'13']],k,v=>{k=v;go()});out=t.say();go()});
widget('round','Round to the nearer end',t=>{const c=t.canvas(120);let [e,a]=args(t,[4,1]),out;const go=()=>{a=Math.min(a,e);const g=c.clear(),X=v=>30+260*v/e,b=2*a>e?1:0;g.line(30,60,290,60,'ink',2);range(e+1).forEach(v=>{g.line(X(v),52,X(v),68,'ink',1.5);g.text(X(v),84,v,'muted',12)});g.circle(X(a),60,8,'teal','ink');g.circle(X(e*b),60,6,'gold','ink');g.line(X(a),36,X(e*b),36,'red',3);g.text(X(0),30,'β = 0','muted',12);g.text(X(e),30,'β = 1','muted',12);out(`α = ${a}, e = ${e}: the nearer end is ${e*b}. The error ${Math.abs(a-e*b)} is min(α, e − α). It is at most half of vₚ(d).`)};t.slider('e =',1,8,e,v=>{e=v;go()});t.slider('α =',0,8,a,v=>{a=v;go()});out=t.say();go()});
widget('split22','Which pairing gets the prime?',t=>{const c=t.canvas(150);const L=[[0,0,1,1],[0,1,0,1],[0,1,1,0],[0,0,0,1],[0,0,0,0]];let [k]=args(t,[0]),out;const go=()=>{const g=c.clear(),b=L[k],P=[[[0,1],[2,3]],[[0,3],[1,2]],[[0,2],[1,3]]];b.forEach((v,i)=>nd(g,40+i*40,30,i+1,v?'gold':'sky',14));P.forEach(([u,w],r)=>{const val=(b[u[0]]===b[u[1]])+(b[w[0]]===b[w[1]]);g.text(40,74+r*28,`ν = ${r+1}: ${u.map(x=>x+1).join('')} · ${w.map(x=>x+1).join('')}`,'ink',13,'start');g.cell(200,62+r*28,80,24,val?val+'e':'0',val===2&&b.filter(x=>x).length===2?'gold':'mint','ink',13)});out(b.filter(x=>x).length===2?'A 2 + 2 split: one pairing gets 2e, the others 0. The prime goes into P of this pairing.':'No 2 + 2 split: the three values agree. The prime cancels from all three terms.')};sel(t,'Labels',L.map((l,i)=>[i,l.join(' ')]),k,v=>{k=v;go()});out=t.say();go()});
widget('expo','The price of the small epsilon',t=>{const c=t.canvas(160);let [p]=args(t,[25]),out;const go=()=>{const g=c.clear(),e=p/100,f=x=>(120+60*x)/(1-3*x),X=x=>34+264*x/(1/3),Y=v=>146-126*Math.min(v,3000)/3000;g.line(34,146,302,146);curve(g,f,0,.325,X,Y,'teal',2.4,200);g.line(X(1/3),14,X(1/3),146,'red',1.5,1);g.text(X(1/3)-4,20,'ε = 1/3','red',12,'end');g.circle(X(e),Y(f(e)),5,'purple','ink');out(`ε = ${e}: M is at most a constant times N to the power ${f(e).toFixed(0)}. A huge power, but a fixed one. Close to ε = 1/3 the power grows without limit.`)};t.slider('100ε =',1,32,p,v=>{p=v;go()});out=t.say();go()});
widget('cut','Cut five points into two groups',t=>{const c=t.canvas(170);const L=[[1,1,0,0,0],[1,0,0,0,0],[0,0,0,0,0],[1,0,1,0,0]];let [k]=args(t,[0]),out;const go=()=>{const g=c.clear(),b=L[k],P=range(5).map(i=>[160+66*Math.sin(i*1.2566),88-66*Math.cos(i*1.2566)]);let n=0;for(let i=0;i<5;i++)for(let j=i+1;j<5;j++){const s=b[i]!==b[j];n+=s;g.line(...P[i],...P[j],s?'red':'line',s?2:1)}P.forEach((p,i)=>nd(g,...p,i+1,b[i]?'gold':'sky',13));out(`Groups of ${b.filter(x=>x).length} and ${b.filter(x=>!x).length}: ${n} of the 10 pairs are separated (red). Sizes 2 and 3 separate the most.`)};sel(t,'Labels',L.map((l,i)=>[i,l.join(' ')]),k,v=>{k=v;go()});out=t.say();go()});
steps('drop','From five points to four',['A cut with groups of sizes 2 and 3.','Leave out one point of the larger group.','The four that remain are split 2 + 2. So this prime appears in one of the P of this quadruple.'],(i,g)=>{const b=[1,1,0,0,0];b.forEach((v,j)=>{const out=i>0&&j===4;nd(g,40+j*60,60,j+1,out?'white':v?'gold':'sky',16);if(out)g.text(40+j*60,92,'left out','muted',12)});if(i>1)g.text(130,120,'2 + 2','gold',18)},140);
const OM=q=>fac(q).length,roots=(a,q)=>range(q).filter(x=>(x*x-a)%q===0);
widget('roots','Square roots in clock arithmetic',t=>{const c=t.canvas(190);let [q,a]=args(t,[24,1]),out;const go=()=>{const g=c.clear(),R=roots(a,q),ok_=gcd(a,q)===1;g.circle(110,95,72,'none','line',2);range(q).forEach(x=>{const an=x/q*6.2832,p=[110+72*Math.sin(an),95-72*Math.cos(an)];const h=R.includes(x);g.circle(...p,h?6:2.5,h?'gold':'muted');if(h)g.text(110+88*Math.sin(an),95-88*Math.cos(an),x,'ink',11)});g.text(250,60,'q = '+q,'ink',14);g.text(250,84,'ω(q) = '+OM(q),'muted',13);g.text(250,108,R.length+' roots','gold',14);out(ok_?`x² ≡ ${a} (mod ${q}): the roots are ${R.join(', ')||'none'}. ${q} = ${facS(q)}, so at most ${2**fac(q).filter(f=>f[0]>2).length*(q%8===0?4:q%4===0?2:1)} roots are possible.`:`${a} and ${q} have a common factor. The paper first removes this case.`)};t.slider('q =',3,60,q,v=>{q=v;go()});t.slider('a =',1,59,a,v=>{a=v%q||1;go()});out=t.say();go()});
widget('window','Roots in a short window',t=>{const c=t.canvas(120);let [L]=args(t,[60]),out;const go=()=>{const g=c.clear(),q=24,R=roots(1,q),x0=40,s=280/L;g.line(14,50,306,50,'line',2);let n=0;range(L+1).forEach(k=>{const x=x0+k;if(R.includes(x%q)){n++;g.circle(14+k*s,50,4.5,'gold')}});g.rect(14,64,L*s,12,'mist','none',2);out(`Numbers from ${x0} to ${x0+L} whose square is 1 more than a multiple of 24: ${n}. Each block of 24 numbers holds 4 of them, so about 4 · (1 + ${L}/24).`)};t.slider('Length:',10,240,L,v=>{L=v;go()},10);out=t.say();go()});
widget('omega','Few prime factors',t=>{const c=t.canvas(160);let [h]=args(t,[0]),out;const go=()=>{const g=c.clear(),M=3000,X=v=>30+272*v/M,eta=[.5,.25,.15][h],Y=v=>146-126*Math.log2(v)/6.5;g.line(30,146,302,146);let C=0;for(let q=2;q<=M;q++){const v=2**OM(q);C=Math.max(C,v/q**eta);if(v>2||q%5===0)g.circle(X(q),Y(v),1.7,v>q**eta?'red':'teal')}curve(g,x=>x**eta,2,M,X,v=>Y(Math.max(1,v)),'gold',2);[2,8,32].forEach(v=>g.text(26,Y(v),v,'muted',11,'end'));out(`Dots: 2 to the power ω(q) for q up to 3000. Curve: q to the power ${eta}. ${C<=1?'All dots lie below it.':`Red dots lie above it. Up to 3000 a factor ${C.toFixed(1)} in front of the curve is enough.`} For every fixed η some factor works for all q.`)};sel(t,'Compare with',[[0,'√q'],[1,'q^0.25'],[2,'q^0.15']],h,v=>{h=v;go()});out=t.say();go()});
widget('history','How many squares at most?',t=>{const c=t.canvas(150);const H=[['2/3','Bombieri, Granville, Pintz',2/3,0],['3/5','Bombieri, Zannier',3/5,0],['1/2 + η','Novaković, small steps',.5,1],['1/2','this paper, if abc holds',.5,2]];let [k]=args(t,[3]),out;const go=()=>{const g=c.clear();H.forEach(([s,w,v,f],i)=>{g.text(100,22+i*32,s,'ink',14,'end');g.rect(110,10+i*32,280*(v-.4)/.3,24,i===k?'gold':['teal','teal','mint','lilac'][i],'none',3)});out(`N to the power ${H[k][0]}: ${H[k][1]}. ${k===2?'Only for steps that do not grow too fast.':k===3?'The paper assumes abc. See the problem page for the later proof of abc.':'Without any extra assumption.'}`)};sel(t,'Bound',H.map((h,i)=>[i,h[0]]),k,v=>{k=v;go()});out=t.say();go()});
})();
// Formulas in the headings of "The thread of the argument" keep their own layout: the page style meant for the small label also caught their inner spans.
for(const s of document.styleSheets)try{for(const r of s.cssRules)if(r.selectorText==='.p-flow li span:first-child')r.selectorText='.p-flow li>span:first-child'}catch(e){}
