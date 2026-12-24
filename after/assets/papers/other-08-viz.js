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
  window.paperScenes={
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
})();
