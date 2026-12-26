'use strict';
(() => {
  const dist=x=>Math.abs(x-Math.round(x));
  const seq=(a,b)=>Array.from({length:b-a+1},(_,j)=>a+j);
  const primes=(a,b)=>seq(a,b).filter(p=>seq(2,Math.floor(Math.sqrt(p))).every(q=>p%q));
  const p13=[83,139,167,181,191,...primes(199,479),487,491,499,503,509,521,523,541,547];
  const p14=[89,131,149,157,163,167,173,179,181,191,193,197,199,211,223,227,229,233,241,...primes(239,569).filter(p=>p!==241)];
  const polar=(x,y,r,t)=>[x+r*Math.sin(2*Math.PI*t),y-r*Math.cos(2*Math.PI*t)];
  function arc(g,x,y,r,t,colour) {
    const a=polar(x,y,r,-t),b=polar(x,y,r,t);
    g.path('M'+a.join(' ')+' A'+r+' '+r+' 0 0 1 '+b.join(' '),colour,6);
  }
  function bar(g,y,label,num,max,x=87,w=178,colour='teal',l='') {
    g.text(x-7,y+10,label,'ink',12,'end');g.rect(x,y,w,20,'mist');
    if(num>0)g.rect(x,y,w*num/max,20,colour);
    if(l)g.text(x+w+4,y+10,l,'ink',12,'start');
  }
  const gcd=(a,b)=>b?gcd(b,a%b):a;
  const own={
    track:{title:'Find a lonely moment',last:16,draw(i,g){
      const u=i/16,d=[1,2,3].map(k=>dist(k*u));
      for(let j=0;j<3;j++){
        const r=39+j*18;
        g.circle(94,93,r,'none','line',3);arc(g,94,93,r,.25,'sand');
        g.circle(...polar(94,93,r,0),3,'ink');
        g.circle(...polar(94,93,r,(j+1)*u),7,d[j]>=.25?'teal':'red','white',1);
        g.text(246,60+28*j,'v = '+(j+1)+'     '+d[j].toFixed(4),d[j]>=.25?'teal':'red',14);
      }
      g.text(246,21,'Time '+i+'/16','ink',15);
      g.text(246,157,Math.min(...d)>=.25?'All safe':'Too close',Math.min(...d)>=.25?'teal':'red',15);
      return 'Three speeds share a track, shown on separate rings. The start is at the top. '+(Math.min(...d)>=.25?'All are at least a quarter lap from it.':'A red dot is less than a quarter lap away.');
    }},
    targets:{title:'How far must the prime sum climb?',last:5,draw(i,g){
      const n=i<3?13:14,j=i%3,values=n===13?[670.35,470.18,341.03]:[810.07,570.46,414.78];
      g.text(160,18,n+' moving speeds','ink',15);
      values.forEach((v,k)=>bar(g,46+k*40,['Earlier','Minima','Flag'][k],v,820,67,191,k===j?'teal':'line',v.toFixed(2)));
      const x=67+191*values[j]/820;g.line(x,33,x,160,'gold',2,true);
      return ['The earlier estimate uses a bound on the sum of speeds.','Prefix inequalities already reduce the ceiling by '+(values[0]-values[1]).toFixed(2)+'.','Orthogonality and the adapted shape factor reduce it by another '+(values[1]-values[2]).toFixed(2)+'.'][j];
    }},
    primes:{title:'Rebuild both logarithmic sums',last:28,draw(i,g){
      const a=Math.min(61,5*i),b=Math.min(71,5*Math.max(0,i-13));
      const count=(L,n)=>L.slice(0,n).reduce((s,p)=>s+Math.log(p),0);
      const x=count(p13,a),y=count(p14,b);
      [[13,a,x,341.031991],[14,b,y,401.9846]].forEach(([k,n,total,limit],j)=>{
        const Y=14+86*j;
        g.text(10,Y,k+' speeds · '+n+' primes','ink',13,'start');
        g.text(308,Y,total.toFixed(4),total>limit?'teal':'ink',14,'end');
        g.rect(10,Y+14,298,19,'mist');if(total)g.rect(10,Y+14,298*total/420,19,total>limit?'teal':'gold');
        const edge=10+298*limit/420;g.line(edge,Y+8,edge,Y+39,'ink',2);
        g.text(307,Y+55,'Target '+limit,'muted',12,'end');
      });
      return i===0?'Each prime adds its natural logarithm. The lower bar already allows for the small forced divisor.':(i<=13?'Thirteen speeds. Latest prime '+p13[a-1]+'. ':'Fourteen speeds. Latest prime '+p14[b-1]+'. ')+(i===28?'Both targets are exceeded.':'The black ticks are the required thresholds.');
    }},
    divisor:{title:'Build the forced divisor',last:13,draw(i,g){
      let v=1;const d=i+2;
      for(let k=2;k<=15;k++){
        const x=12+43*((k-2)%7),y=14+43*Math.floor((k-2)/7),extra=k<=d&&v%k!==0;
        if(extra)v*=k/gcd(k,v);
        g.rect(x,y,37,35,k>d?'mist':extra?'teal':'mint',k===d?'ink':'none');
        g.text(x+18.5,y+18,k,extra?'white':'ink',15);
      }
      g.text(160,117,'LCM through '+d,'muted');g.text(160,146,String(v),'ink',25);
      return 'Time 1/'+d+' forces some speed to be divisible by '+d+'. Dark tiles increase the least common multiple. Pale green tiles were already covered.';
    }},
    lifts:{title:'Double a modulus without losing a child',last:4,draw(i,g){
      const parent=[1,2],children=[[1,2],[1,7],[6,2],[6,7]];
      g.text(160,13,'Base tuple modulo 5');g.rect(119,28,82,32,'ink');g.text(160,44,'(1, 2)','white',16);
      children.forEach(([a,b],j)=>{const x=43+j*78,active=j+1===i;
        g.line(160,60,x,114,active?'teal':'line',active?3:1.5);
        g.rect(x-34,114,68,32,active?'teal':'mist');g.text(x,130,'('+a+', '+b+')',active?'white':'ink',15);
      });
      g.text(160,169,'All four lifts modulo 10','muted');
      return !i?'Start at (1, 2). Choose a binary digit separately for each speed.':'Add '+children[i-1].map((v,j)=>v-parent[j]).join(' and ')+' respectively. Reducing the new pair modulo five returns (1, 2).';
    }},
    shift:{title:'Four exceptions, five possible shifts',last:4,draw(i,g){
      // Each exceptional speed rules out a different shift q = 0 through 3.
      const speeds=[1,4,13,3],t=1/16+i/5,threshold=1/15;
      const x0=78,w=220;
      g.text(160,14,'Time 1/16 + '+i+'/5','ink',14);
      for(const [j,s] of [5,...speeds].entries()){
        const y=44+28*j,pos=(s*t)%1;
        g.text(65,y,'v = '+s,'ink',13,'end');
        g.line(x0,y,x0+w,y,'line',2);
        g.rect(x0,y-6,w*threshold,12,'sand');g.rect(x0+w*(1-threshold),y-6,w*threshold,12,'sand');
        g.circle(x0+w*pos,y,7,dist(pos)<threshold?'red':'teal','white');
      }
      const forbidden=speeds.filter(s=>dist(s*t)<threshold);
      return 'Speed 5 stays fixed at 5/16 lap. '+(forbidden.length?'The red speed forbids this shift.':'Every displayed speed is safe for the 1/15 target.')+' The four exceptional rows illustrate the shift test.';
    }},
    project:{title:'Project away the speed vector',last:4,draw(i,g){
      const to=(a,b)=>[150+40*a,94-40*b],v=[1,2],A=[1,0],B=[.8,-.4];
      for(let j=-2;j<=2;j++)for(let k=-3;k<=3;k++)g.circle(...to(k,j),2.7,'line');
      g.line(...to(-3,1.5),...to(3,-1.5),'teal',2);g.arrow(...to(0,0),...to(...v),'gold');
      g.text(208,15,'v','gold',16);g.text(46,23,'H','teal',17);
      const cur=to(1-i*.05,-i*.1);
      g.line(...to(...A),...to(...B),'ink',2,true);g.circle(...to(...B),5,'mint','teal');g.circle(...cur,5,'ink');
      g.text(215,85,'(1, 0)','ink',13);g.text(236,139,'(4/5, −2/5)','teal',13);
      return 'For speeds (1, 2), subtract one fifth of the speed vector from (1, 0). The final point has dot product zero with the speed vector, so it lies in H.';
    }},
    angle:{title:'Why the sum is a new direction',last:3,draw(i,g){
      const O=[104,141],A=[212,141],B=[158,47],H=[266,47];
      g.arrow(...O,...A,'teal');g.arrow(...O,...B,'teal');
      g.text(227,141,'aᵢ');g.text(146,35,'aⱼ');
      if(i>=1){g.line(...A,...H,'line',2,true);g.line(...B,...H,'line',2,true);}
      if(i>=2){g.arrow(...O,...H,'gold',3);g.text(251,28,'aᵢ + aⱼ','gold',13);}
      if(i===3){g.line(34,20,127,181,'purple',2);g.text(55,144,'h⊥','purple',16);}
      g.circle(...O,4,'ink');
      return ['Start with the closest distinct pair of coordinate lines. Choose signs making the angle acute or right.','Copy each vector to the tip of the other.','Their sum lies strictly between them. If it were a coordinate line it would give a closer pair.','On the purple line the sum vanishes. The two selected coordinates cancel each other.'][i];
    }},
    round:{title:'Nearest-plane rounding in two dimensions',last:3,draw(i,g){
      const to=(a,b)=>[53+70*a,151-55*b];
      for(let r=0;r<3;r++)for(let j=0;j<3;j++)g.circle(...to(j+.4*r,r),4,'muted');
      const O=to(0,0),A=to(1,0),B=to(.4,1),target=to(1.76,1.4),first=to(1.76,1),final=to(1.4,1);
      g.arrow(...O,...A,'teal');g.arrow(...O,...B,'teal');
      g.text(111,167,'b₁','teal');g.text(45,97,'b₂','teal');
      g.circle(...target,6,'gold');g.text(212,69,'Point','ink',13);
      if(i>=1){g.line(36,96,298,96,'line',1,true);g.arrow(...target,...first,'purple');}
      if(i>=2)g.arrow(...first,...final,'purple');
      if(i===3){g.line(...target,...final,'teal',2);g.circle(...final,6,'teal');}
      return ['Choose a point in the plane of a slanted lattice.','Round the height first. It falls by 0.4 of the separation between horizontal lattice rows.','Then round along the chosen row by 0.36 of its spacing. This preserves the height.','The teal error is the diagonal of a right triangle. Both orthogonal movements used less than half a step.'][i];
    }},
    prefix:{title:'Read the prefix constraints',last:12,draw(i,g){
      const n=14,b=i=>Math.pow(2*i/((n+1)*(n+1-i)),2);
      const x=k=>20+22*(k-1),y=v=>149-138*Math.sqrt(v/b(13));
      for(let k=1;k<=13;k++){
        const h=149-y(b(k));
        g.rect(x(k)-7,y(b(k)),14,h,k===i+1?'teal':k<i+1?'mint':'mist');
        g.text(x(k),166,k,'ink',11);
      }
      g.text(14,21,'r = '+(i+1),'teal',14,'start');
      g.text(14,44,'Bᵣ = '+b(i+1).toFixed(6),'ink',14,'start');
      return 'Fourteen moving speeds. The first '+(i+1)+' squared lengths must sum to more than '+b(i+1).toFixed(6)+' (rounded). Bar heights show square roots of the bounds.';
    }},
    major:{title:'Equal sums, unequal products',last:2,draw(i,g){
      const a=[61,31,19],b=[48,36,27],sum=(v,k)=>v.slice(0,k+1).reduce((s,x)=>s+x,0);
      g.text(160,16,'First '+(i+1)+' entries','ink',15);
      for(const [j,v] of [a,b].entries()){
        const y=49+56*j;
        v.forEach((w,k)=>{const x=12+2*sum(v,k-1);g.rect(x,y,w*2-2,34,k<=i?(j?'teal':'purple'):'mist');g.text(x+w,y+17,w,k<=i?'white':'ink',14)});
        g.text(276,y+17,sum(v,i),j?'teal':'purple',16);
      }
      g.text(160,166,'Both totals are 111','muted',13);
      return 'The lower list decreases by the ratio 3/4. The upper list falls faster. '+(i===2?'Its product is 35,929 versus 46,656 for the lower list.':'Its leading sum is larger.');
    }},
    shape:{title:'Find the minimum for fourteen speeds',last:12,draw(i,g){
      const h=t=>(1+2*t+25*t*t)*(1+2*t-t*t)**12/t**(13/7);
      const x=t=>26+(t-.06625)*264/.024,y=m=>149-(m-784)*3.5;
      const t=.06625+.002*i;
      g.line(26,149,290,149,'red',2,true);
      let a=.06625;
      for(let k=1;k<=96;k++){const b=.06625+.024*k/96;g.line(x(a),y(h(a)),x(b),y(h(b)),'teal',2.5);a=b;}
      g.circle(x(t),y(h(t)),6,'gold','white');g.text(160,14,'t = '+t.toFixed(5)+'    H = '+h(t).toFixed(2),'ink',14);
      g.text(160,168,'Threshold 784','red',13);
      return 'Inspect the one-maximum formula near its minimum. The proof encloses the true minimiser between 0.0782 and 0.0783 using the derivative.';
    }},
    cover:{title:'A cover modulo thirteen',last:4,draw(i,g){
      const speeds=[1,2,3,5],times=seq(1,6),counts=times.map(()=>0);
      const x=a=>47+39*a;
      for(const a of times)g.text(x(a),16,'a'+a,'muted',12);
      for(const [j,s] of speeds.entries()){
        const y=45+31*j;g.text(50,y,'v = '+s,'ink',13,'end');
        for(const a of times){
          const r=a*s%13,hit=j<i&&5*Math.min(r,13-r)<13;
          if(hit)counts[a-1]++;
          g.rect(x(a)-16,y-13,32,26,hit?'teal':'mist');
          if(j<i)g.text(x(a),y,Math.min(r,13-r),hit?'white':'ink',14);
        }
      }
      g.text(52,170,'Hits','muted',12,'end');counts.forEach((z,k)=>g.text(x(k+1),170,z,z===0?'red':z===1?'teal':'purple',14));
      return 'Small case with k = 4. A folded distance of 1 or 2 blocks a time. '+(i===4?'Every time is covered. Columns with one hit are private.':counts.filter(z=>z===0).length+' times remain uncovered.');
    }},
    crt:{title:'Reconstruct the level-15 digit',last:4,draw(i,g){
      const b=i%5,a=2,w=seq(0,14).find(x=>x%3===a&&x%5===b);
      g.text(160,15,'Remainders 2 mod 3 and '+b+' mod 5','ink',14);
      for(let j=0;j<15;j++){
        const x=35+51*(j%5),y=36+36*Math.floor(j/5),hit=j===w;
        g.rect(x,y,45,30,hit?'teal':j%3===a?'mint':j%5===b?'sand':'mist');
        g.text(x+22.5,y+15,j,hit?'white':'ink',14);
      }
      g.text(160,166,'Unique digit '+w,'teal',15);
      return 'Pale green cells have remainder 2 modulo 3. Amber cells share the requested remainder modulo 5. Only '+w+' meets both conditions.';
    }},
    tight:{title:'A tight tuple on a fine grid',last:14,draw(i,g){
      const x=t=>15+290*t,t=i/14;
      for(let j=1;j<=13;j++){
        const y=16+(j-1)*12.2,p=(t*j)%1;
        g.line(x(0),y,x(1),y,'line',1);
        g.line(x(0),y,x(1/14),y,'sand',5);g.line(x(13/14),y,x(1),y,'sand',5);
        g.circle(x(p),y,5,dist(p)+1e-12>=1/14?'teal':'red');
      }
      g.text(160,178,'Time '+i+'/14','ink',13);
      return 'Speeds 1 through 13, one per row. '+(gcd(i,14)===1?'All thirteen nonzero positions occur. The nearest distance is exactly 1/14.':'A moving runner meets the stationary one.')+' Amber marks the ends of the track.';
    }}
  };
  window.paperScenes=Object.assign(window.paperScenes||{},own);
})();

// Pictures for the notes. Distances, covers and bounds are computed here; See also checks/other-08.js.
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

const RUN=[['1, 2, 3',[1,2,3]],['1, 3, 4, 7',[1,3,4,7]],['2, 5, 7, 9, 13',[2,5,7,9,13]],['1 to 13',range(13).map(i=>i+1)],['1 to 11, 13, 24',[1,2,3,4,5,6,7,8,9,10,11,13,24]]];
widget('race','Where are the runners?',t=>{const c=t.canvas(180);let [k,p]=args(t,[1,20]),out;const go=()=>{const g=c.clear(),v=RUN[k][1],T=p/100,L=1/(v.length+1);g.circle(84,90,66,'none','line',10);const A=a=>[84+66*Math.sin(a*6.28319),90-66*Math.cos(a*6.28319)],P=A(-L),Q=A(L);g.path(`M${P[0].toFixed(1)} ${P[1].toFixed(1)}A66 66 0 0 1 ${Q[0].toFixed(1)} ${Q[1].toFixed(1)}`,'rose',10);v.forEach((s,i)=>{const a=A(T*s),far=dist(T*s)>=L-1e-9;g.circle(a[0],a[1],v.length>6?6:9,far?'teal':'red','white');if(v.length<7)g.text(a[0],a[1]+.5,s,'white',10)});g.circle(84,24,5,'ink');const w=136/v.length,H=v=>250*v;v.forEach((s,i)=>{const d=dist(T*s);g.rect(170+i*w+1,150-H(d),w-2,Math.max(1,H(d)),d>=L-1e-9?'teal':'red','none',1);if(v.length<7)g.text(170+i*w+w/2,162,s,'muted',12)});g.line(166,150-H(L),310,150-H(L),'gold',2,1);g.text(312,8,'line: 1/'+(v.length+1),'gold',13,'end');const n=v.filter(s=>dist(T*s)>=L-1e-9).length;out(`Time ${T}: ${n} of ${v.length} runners are at least 1/${v.length+1} of the track away from the start. `+(n===v.length?'The runner at the start is lonely.':'Red ones are too close.'))};sel(t,'Speeds',RUN.map((r,i)=>[i,r[0]]),k,v=>{k=v;go()});t.slider('100 · time =',0,100,p,v=>{p=v;go()});out=t.say();go()});
const minAt=(v,x)=>Math.min(...v.map(s=>dist(s*x))),BEST=memo(k=>{const v=RUN[k][1],D=new Set();v.forEach(a=>v.forEach(b=>D.add(a+b)));let m=[0,0];D.forEach(d=>{for(let a=1;a<=d/2;a++){const q=minAt(v,a/d);if(q>m[0]+1e-12)m=[q,a/d,a,d]}});return m});
widget('best','The loneliest moment',t=>{const c=t.canvas(160);let [k]=args(t,[0]),out;const go=()=>{const g=c.clear(),v=RUN[k][1],m=BEST(k),L=1/(v.length+1),top=Math.max(m[0],L)*1.15,X=x=>24+280*x/.5,Y=y=>140-116*y/top;g.line(24,140,306,140);curve(g,x=>minAt(v,x),0,.5,X,Y,'teal',1.8,900);g.line(24,Y(L),306,Y(L),'gold',1.8,1);g.text(26,Y(L)-9,'1/'+(v.length+1),'gold',13,'start');g.circle(X(m[1]),Y(m[0]),5,'purple','ink');g.text(306,154,'time up to ½','muted',12,'end');out(`The curve shows the distance of the nearest runner. Its top is ${m[0].toFixed(4)} at time ${m[2]}/${m[3]}. `+(Math.abs(m[0]-L)<1e-9?'It only just touches the line: this set of speeds is tight.':'It is above the line.'))};sel(t,'Speeds',RUN.map((r,i)=>[i,r[0]]),k,v=>{k=v;go()});out=t.say();go()});
const HIS=[['up to 7','known before the recent work',7],['8','Rosenfeld, 2025',8],['9 and 10','Trakulthongchai; 9 also Rosenfeld',10],['11 to 13','Sungkawichai and Trakulthongchai',13],['14 and 15','this paper',15]];
widget('who','Who settled how many runners?',t=>{const c=t.canvas(104);let [k]=args(t,[4]),out;const go=()=>{const g=c.clear(),F=['mist','sky','mint','lilac','sand'];range(14).forEach(i=>{const n=i+2,j=HIS.findIndex(h=>n<=h[2]),x=10+(i%7)*43,y=8+Math.floor(i/7)*46;g.cell(x,y,40,40,n,F[j],'ink',16,j===k?'gold':'none')});out(`${HIS[k][0]} runners: ${HIS[k][1]}. The letter k counts one runner less, because one stands still.`)};sel(t,'Runners',HIS.map((h,i)=>[i,h[0]]),k,v=>{k=v;go()});out=t.say();go()});
steps('squeeze','Two bounds against each other',['Suppose that a counterexample exists. Multiply its speeds.','Geometry says: the product is not larger than a certain bound.','A computer shows: each prime of a list must divide the product.','So the product is at least the product of these primes. That is above the bound. There is no counterexample.'],(i,g)=>{g.line(20,90,306,90,'ink',2);if(i<1)nd(g,120,90,'P','teal',14);if(i>0){g.rect(20,78,130,24,'mint','none',3);g.line(150,62,150,118,'gold',3);g.text(150,48,'upper bound','gold',14)}if(i>1)range(6).forEach(j=>g.cell(30+j*44,8,40,22,['83','139','167','181','191','…'][j],'lilac','ink',13));if(i>2){g.rect(196,78,110,24,'lilac','none',3);g.line(196,62,196,118,'purple',3);g.text(216,134,'product of the primes','purple',13)}if(i>2)g.text(173,90,'✗','red',18);g.text(24,134,'small','muted',12,'start')},148);
widget('sizes','How many cases?',t=>{const c=t.canvas(150);const V=[['covers, p = 199',3517322746798575],['3¹⁴',3**14],['5¹⁴',5**14],['7¹³',7**13],['15¹⁴',15**14]];let [k]=args(t,[0]),out;const go=()=>{const g=c.clear();V.forEach(([s,v],i)=>{const w=190*Math.log10(v)/17;g.rect(110,8+i*28,w,22,i===k?'gold':'teal','none',3);g.text(104,19+i*28,s,'ink',12,'end');g.text(114+w,19+i*28,'10^'.replace('^','')+sup(Math.floor(Math.log10(v))),'muted',12,'start')});out(`${V[k][0]}: ${V[k][1].toLocaleString('en')}. (The bars show the number of digits.)`)};sel(t,'Case',V.map((v,i)=>[i,v[0]]),k,v=>{k=v;go()});out=t.say();go()});
const HEXV=[[1,1,1],[1,2,3],[1,3,4],[2,3,7],[1,1,5]],qq=u=>1+2*u-u*u;
widget('hexagon','The cube seen along the speeds',t=>{const c=t.canvas(200);let [k]=args(t,[1]),out;const go=()=>{const g=c.clear(),v=HEXV[k],nr=Math.hypot(...v),e3=v.map(x=>x/nr);let a=[1,0,0];if(Math.abs(e3[0])>.8)a=[0,1,0];const da=sum(a.map((x,i)=>x*e3[i])),e1=a.map((x,i)=>x-da*e3[i]),n1=Math.hypot(...e1).valueOf(),u=e1.map(x=>x/n1),w=[e3[1]*u[2]-e3[2]*u[1],e3[2]*u[0]-e3[0]*u[2],e3[0]*u[1]-e3[1]*u[0]],pr=z=>[sum(z.map((x,i)=>x*u[i])),sum(z.map((x,i)=>x*w[i]))],s=52,to=p=>[112+s*p[0],100-s*p[1]];const C=range(8).map(m=>pr([m&1?1:-1,m&2?1:-1,m&4?1:-1]));const H=C.slice().sort((p,q)=>p[0]-q[0]||p[1]-q[1]),cr=(o,p,q)=>(p[0]-o[0])*(q[1]-o[1])-(p[1]-o[1])*(q[0]-o[0]),half=P=>{const r=[];P.forEach(p=>{while(r.length>1&&cr(r[r.length-2],r[r.length-1],p)<=1e-9)r.pop();r.push(p)});r.pop();return r},hull=[...half(H),...half(H.slice().reverse())];g.poly(hull.map(to),'mint','teal',2);const M=Math.max(...v),Q=v.map(x=>Math.sqrt(qq(x/M))),h=t=>{const y=u.map((x,i)=>x*Math.cos(t)+w[i]*Math.sin(t));return Math.hypot(...y.map((x,i)=>x*Q[i]))};const pts=range(72).map(i=>{const t=i*Math.PI/36,dt=1e-4,H0=h(t),H1=(h(t+dt)-h(t-dt))/2/dt;return to([H0*Math.cos(t)-H1*Math.sin(t),H0*Math.sin(t)+H1*Math.cos(t)])});g.poly(pts,'lilac','purple',2);const seen=new Set();for(let x=-3;x<4;x++)for(let y=-3;y<4;y++)for(let z=-3;z<4;z++){const p=to(pr([x,y,z])),key=p.map(q=>q.toFixed(1)).join();if(p[0]<4||p[0]>220||p[1]<4||p[1]>196||seen.has(key))continue;seen.add(key);g.circle(p[0],p[1],2.6,'ink')}g.circle(112,100,4.5,'gold');g.text(270,50,'D: cube','teal',14);g.text(270,68,'projected','teal',13);g.text(270,104,'E: ellipse','purple',14);g.text(270,140,'dots: lattice','ink',13);out(`Speeds ${v.join(', ')}. The plane is perpendicular to them. The ellipse lies inside of the hexagon. The larger the speeds, the denser the dots.`)};sel(t,'Speeds',HEXV.map((v,i)=>[i,v.join(', ')]),k,v=>{k=v;go()});out=t.say();go()});
steps('gs','Lengths at right angles',['Two basis vectors b₁ and b₂.','Drop the part of b₂ that runs along b₁. What is left is b₂*, at a right angle to b₁.','t₁ and t₂ are the squared lengths of b₁ and b₂*. The area of the cell is their product of lengths.','So t₁ · t₂ is the squared area. It does not depend on the choice of the basis.'],(i,g)=>{const O=[60,140],A=[200,140],B=[120,50],C=[260,50];if(i>1)g.poly(i===2?[O,A,[200,50],[60,50]]:[O,A,C,B],'mint','none',0);[[O,A],[O,B]].forEach(([p,q])=>g.line(...p,...q,'line',1));g.arrow(...O,...A,'teal',3);g.arrow(...O,...B,i?'line':'purple',i?2:3);if(i>0){g.arrow(120,140,120,52,'purple',3);g.text(136,96,'b₂*','purple',15,'start')}g.text(150,158,'b₁','teal',15);g.text(82,84,'b₂',i?'muted':'purple',15,'end')},170);
widget('corner','One product decides',t=>{const c=t.canvas(176);let [a,b]=args(t,[30,60]),out;const go=()=>{const g=c.clear(),u=a/100,v=b/100;g.rect(30,14,140,140,'mist','line',0);g.rect(30+140*u,14,140*(1-u),140*(1-v),'sand','none',0);g.line(30+140*u,14,30+140*u,154,'teal',2);g.line(30,154-140*v,170,154-140*v,'purple',2);g.text(30+140*u,166,'uᵢ','teal',13);g.text(16,154-140*v,'uⱼ','purple',13);const L=v*(2-u)+u*(2-v);g.text(248,56,'left side','muted',13);g.text(248,76,L.toFixed(3),'ink',18);g.text(248,108,'2 − 2(1−uᵢ)(1−uⱼ)','muted',12);g.text(248,128,'≤ 2','gold',18);out(`The yellow area is (1 − ${u})(1 − ${v}) = ${((1-u)*(1-v)).toFixed(3)}. It is never negative. So the left side ${L.toFixed(3)} is at most 2.`)};t.slider('100uᵢ =',1,100,a,v=>{a=v;go()});t.slider('100uⱼ =',1,100,b,v=>{b=v;go()});out=t.say();go()});
const Br=(n,r)=>(2*r/((n+1)*(n+1-r)))**2,CI=n=>range(n-1).map(i=>Br(n,i+1)-Br(n,i));
widget('stairs','Lower bounds that grow',t=>{const c=t.canvas(180);let [n,r]=args(t,[14,5]),out;const go=()=>{r=Math.min(r,n-1);const g=c.clear(),C=CI(n),w=276/(n-1),l=v=>150*(Math.log10(v)+4.2)/4.3;C.forEach((v,i)=>{g.rect(24+i*w+2,152-l(v),w-4,l(v),i<r?'teal':'mint','none',2);g.text(24+i*w+w/2,164,i+1,'muted',11)});out(`n = ${n}: the first ${r} lengths together must be above B${sub(r)} = ${sci(Br(n,r))}. The step number ${r} adds c${sub(r)} = ${sci(C[r-1])}`+(r>1?`, which is ${(C[r-1]/C[r-2]).toFixed(2)} times the step before.`:'.')+' (Heights: logarithms.)')};t.slider('n =',4,14,n,v=>{n=v;go()});t.slider('r =',1,13,r,v=>{r=v;go()});out=t.say();go()});
widget('least','The smallest product',t=>{const c=t.canvas(176);let [k]=args(t,[0]),out;const n=8,C=CI(n),d=n-1;const mk=[()=>C,()=>C.map((v,i)=>i===0?3*v:v),()=>{const T=[],s=C[3]+C[4]+C[5]+C[6],w=[1,.75,.5625,.421875];return[C[0],C[1],C[2],...w.map(x=>s*x/sum(w))]},()=>C.map(v=>v*1.3)];const go=()=>{const g=c.clear(),T=mk[k](),m=Math.max(...T),w=276/d;T.forEach((v,i)=>{g.rect(24+i*w+3,140-116*v/m,w-6,Math.max(1.5,116*v/m),k&&Math.abs(v-C[i])>1e-12?'gold':'teal','none',2);g.text(24+i*w+w/2,153,'t'+sub(i+1),'muted',12)});out(`${['All conditions are met exactly.','The first length is larger than needed.','The last four numbers fall by the factor ¾, with the same total.','Everything is 1.3 times as large.'][k]} Product: ${(prod(T)/prod(C)).toFixed(2)} times the smallest one.`)};sel(t,'Lengths',[[0,'exact'],[1,'first one larger'],[2,'last four falling'],[3,'all larger']],k,v=>{k=v;go()});out=t.say();go()});
widget('plane','A point far from all whole numbers',t=>{const c=t.canvas(190);const P=[[[1,2,3],[0,1,1]],[[1,1,2],[1,-1,0]],[[2,1,1],[1,3,-1]]];let [k]=args(t,[0]),out;const N=36,go=()=>{const g=c.clear(),[a,b]=P[k];let m=[0,0,0];range(N).forEach(i=>range(N).forEach(j=>{const v=Math.min(...a.map((x,q)=>dist((x*i+b[q]*j)/N)));if(v>m[0])m=[v,i,j];g.rect(16+i*4.6,166-j*4.6,4.6,4.6,v>=1/3-1e-9?'#0f8f7f':v>=.25?'#8fd0bf':v>.12?'#dcefe9':'mist','none',0)}));g.circle(18+m[1]*4.6,168-m[2]*4.6,5,'gold','ink');g.text(258,50,'dark: all three','teal',13);g.text(258,68,'at least 1/3','teal',13);g.text(258,100,'light: 1/4','muted',13);g.text(98,184,'first direction','muted',12);out(`The plane is spanned by (${a.map(mn).join(', ')}) and (${b.map(mn).join(', ')}). The gold point has all coordinates at least ${m[0].toFixed(3)} from whole numbers. The lemma promises 1/3 for a plane, but only 1/4 for a line.`)};sel(t,'Plane',[[0,'first'],[1,'second'],[2,'third']],k,v=>{k=v;go()});out=t.say();go()});
widget('nudge','A small push costs little',t=>{const c=t.canvas(120);let [s,e]=args(t,[30,8]),out;const go=()=>{const g=c.clear(),X=v=>30+260*v;g.line(20,60,300,60,'ink',2);[0,1].forEach(v=>{g.line(X(v),50,X(v),70,'ink',2.5);g.text(X(v),86,v,'ink',15)});const a=s/100,d=e/100;g.rect(X(a-d),52,X(a+d)-X(a-d),16,'sand','none',4);g.circle(X(a),60,6,'teal','ink');g.circle(X(a-d),60,5,'purple','ink');g.text(X(a),34,'s','teal',15);g.text(X(a-d),104,'s − y','purple',14);out(`s is ${dist(a).toFixed(2)} away from the nearest whole number. After a push of at most ${d} it is still at least ${Math.max(0,dist(a)-d).toFixed(2)} away.`)};t.slider('100s =',5,95,s,v=>{s=v;go()});t.slider('100y =',0,20,e,v=>{e=v;go()});out=t.say();go()});
const RN=(n,t)=>{const x=[1,...Array(n-1).fill(t)],S=sum(x),Q=x.map(qq);return n*Math.exp(sum(x.map(y=>Math.log(y/S)))/n)/Math.sqrt(prod(Q)*sum(x.map((y,i)=>(y/S)**2/Q[i])))};
widget('shape2','One fast speed, the others equal',t=>{const c=t.canvas(170);let [n,p]=args(t,[13,85]),out;const go=()=>{const g=c.clear(),X=x=>34+264*x,Y=v=>146-124*v/.55,r=n===13?.505:.5,x=p/1000;g.line(34,146,302,146);curve(g,t=>t<=0?0:RN(n,t),0.0005,1,X,Y,'teal',2.5,300);g.line(34,Y(r),302,Y(r),'gold',1.8,1);g.text(302,Y(r)-9,n===13?'101/200':'1/2','gold',13,'end');g.circle(X(x),Y(RN(n,x)),5,'purple','ink');g.text(298,160,'t','muted',13);out(`n = ${n}, t = ${x}: R = ${RN(n,x).toFixed(5)}. The largest value is ${n===13?'0.50415, near t = 0.085':'0.49550, near t = 0.078'}. It stays below the line.`)};sel(t,'n =',[[13,13],[14,14]],n,v=>{n=v;go()});t.slider('1000t =',5,1000,p,v=>{p=v;go()},5);out=t.say();go()});
widget('afun','The factor for one speed',t=>{const c=t.canvas(160);let [p]=args(t,[93]),out;const go=()=>{const g=c.clear(),f=u=>qq(u)/u**(1/7),X=x=>34+264*x,Y=v=>142-118*(v-1.4)/1,u=p/1000;g.line(34,142,302,142);curve(g,u=>f(u)>2.45?NaN:f(u),.002,1,X,Y,'teal',2.5,300);g.line(34,Y(1.6),302,Y(1.6),'gold',1.8,1);g.text(302,Y(1.6)+11,'8/5','gold',13,'end');g.circle(X(u),Math.max(8,Y(f(u))),5,'purple','ink');g.text(298,154,'u','muted',13);out(`a(${u}) = ${f(u).toFixed(4)}. The lowest value is about 1.652 at u ≈ 0.0926. At u = 1 it is 2.`)};t.slider('1000u =',5,1000,p,v=>{p=v;go()});out=t.say();go()});
widget('beta','One sign change',t=>{const c=t.canvas(160);let [C,z]=args(t,[8,0]),out;const go=()=>{const g=c.clear(),K=C/10,f=u=>K*(13*u*u-12*u+1)-13*u*u,X=x=>34+264*x,M=Math.max(...range(21).map(i=>Math.abs(f(i/20)))),Y=v=>76-64*v/M;g.line(34,76,302,76,'ink',1.6);curve(g,f,0,1,X,Y);let a=0,b=.0926;for(let i=0;i<40;i++){const m=(a+b)/2;f(m)>0?a=m:b=m}g.line(X(.0926),12,X(.0926),140,'gold',1.8,1);g.text(X(.0926)+6,148,'α = 0.0926','gold',12,'start');g.circle(X(a),76,5,'purple','ink');out(`C = ${K}: β changes from plus to minus at u₀ = ${a.toFixed(4)}, which is below α. After that it stays negative up to u = 1.`)};t.slider('10C =',1,65,C,v=>{C=v;go()});out=t.say();go()});
const FO=(x,p)=>{const r=(x%p+p)%p;return Math.min(r,p-r)};
widget('covmap','Which speeds block which times?',t=>{const c=t.canvas(210);let [p,k,v]=args(t,[29,4,3]),out;const go=()=>{const n=(p-1)/2,g=c.clear(),s=Math.min(13,180/n);v=Math.min(v,n);range(n).forEach(i=>range(n).forEach(j=>{const cov=(k+1)*FO((i+1)*(j+1),p)<p;g.rect(40+j*s,14+i*s,s-1,s-1,cov?(i+1===v?'gold':'teal'):(i+1===v?'sand':'mist'),'none',1)}));g.text(22,14+(v-.5)*s,v,'gold',13);g.text(40+n*s/2,8,'times 1 to '+n,'muted',11);const L=range(n).filter(j=>(k+1)*FO(v*(j+1),p)<p).map(j=>j+1);out(`p = ${p}, k = ${k}: speed class ${v} blocks the times ${L.join(', ')}. Every class blocks exactly ${Math.floor((p-1)/(k+1))} times.`)};sel(t,'p =',[13,17,19,23,29,31].map(x=>[x,x]),p,x=>{p=x;go()});t.slider('k =',3,6,k,x=>{k=x;go()});t.slider('Speed class:',1,15,v,x=>{v=x;go()});out=t.say();go()});
const covs=(k,p)=>{const n=(p-1)/2;return range(n).map(i=>range(n).filter(j=>(k+1)*FO((i+1)*(j+1),p)<p))};
const CEX=[[4,17,[1,2,3,4]],[4,17,[1,2,3,6]],[3,13,[1,2,3]],[5,23,[1,2,3,4,5]]];
widget('private','Times that only one class blocks',t=>{const c=t.canvas(186);let [e]=args(t,[0]),out;const go=()=>{const g=c.clear(),[k,p,S]=CEX[e],C=covs(k,p),n=(p-1)/2,s=230/n,cnt=range(n).map(a=>S.filter(v=>C[v-1].includes(a)).length);S.forEach((v,i)=>{g.text(22,24+i*28,v,'ink',14);range(n).forEach(a=>{const h=C[v-1].includes(a);g.rect(44+a*s,12+i*28,s-2,24,h?(cnt[a]===1?'gold':'teal'):'mist','none',2)})});const y=16+S.length*28;range(n).forEach(a=>g.text(44+a*s+s/2-1,y+8,cnt[a],cnt[a]?'ink':'red',13));const pv=S.map(v=>C[v-1].filter(a=>cnt[a]===1).length),m=Math.floor((p-1)/(k+1)),q=Math.ceil(Math.max(0,2*n-S.length*m)/S.length);out(`p = ${p}, k = ${k}, speed classes ${S.join(', ')}. `+(cnt.every(x=>x)?`All times are blocked. Private times (gold): ${pv.join(', ')}. The lemma promises one class with at least ${q}.`:'Some times are free (0): there is a witness.'))};sel(t,'Example',CEX.map((x,i)=>[i,x[2].join(', ')+' mod '+x[1]]),e,v=>{e=v;go()});out=t.say();go()});
widget('orbit','Multiply all speeds',t=>{const c=t.canvas(140);let [a]=args(t,[3]),out;const go=()=>{const p=23,g=c.clear(),S=[1,2,3,4,5],T=S.map(x=>FO(a*x,p)).sort((x,y)=>x-y);range(11).forEach(i=>{const x=22+i*27.6;nd(g,x,36,i+1,S.includes(i+1)?'teal':'white',12);nd(g,x,104,i+1,T.includes(i+1)?'gold':'white',12)});S.forEach(x=>g.line(22+(x-1)*27.6,49,22+(FO(a*x,p)-1)*27.6,91,'line',1.8));out(`Modulo 23, multiply 1, 2, 3, 4, 5 by ${a} and fold: ${T.join(', ')}. Blocked times are only renamed. So one member of each family is enough.`)};t.slider('Factor:',1,22,a,v=>{a=v;go()});out=t.say();go()});
widget('gridarc','Can all points hide in the arc?',t=>{const c=t.canvas(176);let [d,s,w]=args(t,[2,10,14]),out;const go=()=>{const g=c.clear(),A=a=>[100+66*Math.sin(a*6.28319),88-66*Math.cos(a*6.28319)],L=1/w;g.circle(100,88,66,'none','line',9);const P=A(-L),Q=A(L);g.path(`M${P[0].toFixed(1)} ${P[1].toFixed(1)}A66 66 0 0 1 ${Q[0].toFixed(1)} ${Q[1].toFixed(1)}`,'rose',9);let b=0;range(d).forEach(i=>{const x=s/100+i/d,in_=dist(x)<L-1e-9;b+=in_;const q=A(x);g.circle(q[0],q[1],7,in_?'red':'teal','white')});g.text(250,60,'red arc: 2/'+w,'red',14);g.text(250,90,d+' points','teal',14);out(`${d} shifts, equally spaced: ${b} fall into the red arc. At most ${Math.ceil(2*d/w)} can. `+(b<d?'So a good shift is left.':''))};t.slider('Points:',2,11,d,v=>{d=v;go()});t.slider('Turn, in hundredths:',0,99,s,v=>{s=v;go()});out=t.say();go()});
steps('kinds','Two kinds of covers',['Rows are speed classes. Coloured cells are times that they block.','First kind: every row is needed. Without the third row, a time would be free.','Second kind: a row can be left out, and all times are still blocked.','So the second kind comes from a smaller cover plus one more class.'],(i,g)=>{const A=[[1,1,0,0,0,0],[0,1,1,0,0,0],[0,0,0,1,1,1]],B=[[1,1,1,0,0,0],[0,1,1,1,0,0],[0,0,0,1,1,1]],M=i<2?A:B;M.forEach((r,a)=>r.forEach((v,b)=>{const dim=i===1&&a===2||i>1&&a===1;g.rect(60+b*34,14+a*36,31,31,v?(dim?(i===3?'sand':'gold'):'teal'):'mist','none',3)}));range(6).forEach(b=>{const n=sum(M.filter((_,a)=>!(i===1&&a===2||i===3&&a===1)).map(r=>r[b]));g.text(75+b*34,138,n||'0',n?'ink':'red',15)});if(i===3)g.text(290,66,'extra','gold',14)},154);
steps('tree','Search without missing anything',['Some time is still free. Choose the one that the fewest classes can block.','Each solution must use one of these classes. So make one branch for each.','In a branch count: free times, and how many the remaining classes can block at most.','If this is not enough, cut the branch. No solution is lost.'],(i,g)=>{nd(g,160,24,'?','gold',15);const X=[70,160,250];if(i>0)X.forEach((x,j)=>{const cut=i===3&&j===0;g.line(160,40,x,74,cut?'line':'teal',2.4,cut);nd(g,x,88,['3','7','9'][j],cut?'white':'mint',14)});if(i>1){g.text(70,116,'free 9','muted',13);g.text(70,134,'possible 7',i>2?'red':'muted',13);g.text(160,116,'free 5','muted',13);g.text(160,134,'possible 8','muted',13);g.text(250,116,'free 6','muted',13);g.text(250,134,'possible 6','muted',13)}if(i===3)g.text(70,88,'✗','red',26)},150);
steps('levels','Refine the time grid',['Level 1: only the times a/p are tested. Many families of speeds remain.','Double the level: twice as many times. Each family splits into children, and most are done.','Levels 4, 8, 16, 32: almost nothing is left.','For k = 13 two families remain. Level 14 finishes them.','For k = 14 the last ones are finished at level 15 = 3 · 5.'],(i,g)=>{const L=[['1',200],['2',120],['4 to 32',34],['14',0],['15',0]];const y=j=>8+j*30;range(Math.min(i+1,3)).forEach(j=>{g.text(64,y(j)+12,'level '+L[j][0],'ink',13);g.rect(108,y(j),L[j][1],24,j===Math.min(i,2)?'gold':'teal','none',3)});if(i>2){g.text(64,y(3)+12,'level '+(i===3?14:15),'ink',13);g.text(116,y(3)+12,'nothing left','teal',15,'start')}g.text(160,146,'the bars are only a sketch','muted',11)},156);
widget('enough','Can the rest be blocked?',t=>{const c=t.canvas(150);let [n,k]=args(t,[20,4]),out;const go=()=>{const g=c.clear(),b=[6,5,5,4,4,3].slice(0,k),s=sum(b),m=Math.max(n,s,26);g.text(14,20,'free times','muted',12,'start');g.rect(14,30,290*n/m,24,'gold','none',3);g.text(20,42,n,'white',14,'start');g.text(14,80,'most that the open places can block','muted',12,'start');let x=14;b.forEach((v,i)=>{g.cell(x,90,290*v/m-2,24,v,i%2?'mint':'lilac','ink',14);x+=290*v/m});out(s<n?`${b.join(' + ')} = ${s} is below ${n}. This branch can be cut.`:`${b.join(' + ')} = ${s} is at least ${n}. The branch must be followed.`)};t.slider('Free times:',5,26,n,v=>{n=v;go()});t.slider('Open places:',1,6,k,v=>{k=v;go()});out=t.say();go()});
widget('except','How many exceptions are allowed?',t=>{const c=t.canvas(140);let [d,e]=args(t,[5,4]),out;const go=()=>{const g=c.clear(),m=Math.ceil(2*d/15),w=Math.min(50,280/d);range(d).forEach(i=>{const j=Math.floor(i/m),bad=i<e*m;g.cell(20+i*w,34,w-4,40,bad?'✗':'✓',bad?'rose':'mint',bad?'red':'teal',18)});g.text(20,18,d+' shifts','muted',13,'start');out(`d = ${d}: each exceptional speed forbids at most ${m} shift${m>1?'s':''}. With ${e} exceptions at most ${Math.min(d,e*m)} of ${d} are forbidden. `+(e*m<d?'A good shift is left.':'Here the count proves nothing.'))};sel(t,'d =',[3,5,7,11].map(x=>[x,x]),d,v=>{d=v;go()});t.slider('Exceptions:',2,6,e,v=>{e=v;go()});out=t.say();go()});
steps('pass','A witness for the small one works for the big one',['Speed 4 at time 1/3 · 1/7 = 1/21, and the finer speed 4 + 21 = 25.','25/21 is 4/21 plus 1. Both points are at the same place of the circle.','So testing modulo 3 · 7 is enough to find this witness. The same works with 5 in place of 3.'],(i,g)=>{g.circle(90,80,58,'none','line',8);const a=4/21*6.28319,p=[90+58*Math.sin(a),80-58*Math.cos(a)];nd(g,...p,'','teal',9);g.text(220,40,'4 · 1/21 = 4/21','teal',15);if(i>0){g.text(220,72,'25 · 1/21 = 4/21 + 1','purple',14);g.circle(...p,13,'none','purple',2.5)}if(i>1)g.text(220,110,'same place','gold',16);g.circle(90,22,4,'ink')},156);
steps('subset','Compare the sums from the front',['Two rows of numbers with the same total. Upper: the steps, largest first. Lower: falling by ¾.','The first number of the upper row is larger.','The first two together are larger as well, and so on.','So the upper row is more uneven. Its product is smaller.'],(i,g)=>{const c=[8,4,2,1],s=sum(c),w=[1,.75,.5625,.421875],q=w.map(x=>x*s/sum(w)),k=17;[c,q].forEach((r,j)=>{let x=24;r.forEach((v,a)=>{g.cell(x,22+j*52,v*k-2,34,v>=1.5?(+v.toFixed(1)):'',i>0&&a<Math.min(i,2)?(j?'lilac':'mint'):'mist','ink',13);x+=v*k})});if(i===1||i===2){const a=24+k*sum(c.slice(0,i)),b=24+k*sum(q.slice(0,i));g.line(a,14,a,62,'teal',3);g.line(b,68,b,116,'purple',3)}if(i===3){g.text(160,136,'products: '+prod(c)+' and '+prod(q).toFixed(0),'gold',15)}},150);
})();
if(window.katex?.__defineMacro)katex.__defineMacro('\\covol','\\operatorname{covol}');
if(window.katex?.__defineMacro)katex.__defineMacro('\\spn','\\operatorname{span}');
if(window.katex?.__defineMacro)katex.__defineMacro('\\lcm','\\operatorname{lcm}');
// Formulas in the headings of "The thread of the argument" keep their own layout: the page style meant for the small label also caught their inner spans.
for(const s of document.styleSheets)try{for(const r of s.cssRules)if(r.selectorText==='.p-flow li span:first-child')r.selectorText='.p-flow li>span:first-child'}catch(e){}
