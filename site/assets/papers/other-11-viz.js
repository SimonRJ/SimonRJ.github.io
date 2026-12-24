'use strict';
(() => {
  // Orbit representatives from Prellberg, Table 1. All extensions and checks run locally.
  const seeds={"47":[[0,17],[0,21],[1,12],[3,8],[4,19],[5,9],[5,21],[6,22],[7,4],[7,16],[8,8],[10,2],[10,12],[11,3],[11,15],[13,2],[14,19],[15,9],[16,18],[17,14],[18,6],[20,1],[20,13],[23,22]],"49":[[0,13],[1,18],[2,9],[3,5],[4,2],[5,20],[6,16],[6,18],[10,4],[10,7],[11,15],[11,19],[12,9],[13,14],[15,15],[16,7],[17,0],[17,21],[19,14],[20,8],[21,22],[22,3],[23,1],[23,12],[24,8]],"51":[[0,0],[0,20],[2,13],[4,14],[4,23],[5,9],[6,5],[7,18],[10,9],[10,12],[11,8],[13,22],[14,6],[15,1],[15,22],[16,2],[16,8],[17,12],[18,23],[19,3],[20,17],[21,3],[21,11],[24,1],[24,7],[25,19]],"53":[[0,16],[0,20],[2,20],[2,25],[3,24],[5,5],[5,8],[6,14],[6,24],[7,8],[7,21],[9,10],[11,3],[13,9],[13,19],[14,17],[15,1],[15,22],[17,12],[18,1],[18,12],[19,4],[21,4],[22,11],[23,10],[23,25],[26,16]],"54":[[0,22],[0,24],[2,16],[3,7],[3,24],[4,15],[5,11],[6,17],[8,25],[9,5],[9,6],[11,14],[12,2],[12,13],[13,21],[17,4],[18,10],[18,16],[19,1],[19,10],[20,8],[20,15],[22,1],[23,7],[23,14],[25,26],[26,21]],"55":[[2,14],[3,18],[4,4],[4,18],[5,9],[6,2],[6,11],[7,26],[8,19],[8,20],[9,25],[10,13],[11,13],[12,3],[12,21],[14,16],[15,10],[17,20],[17,24],[19,1],[22,5],[22,7],[23,1],[23,15],[24,16],[25,0],[26,0],[27,21]],"56":[[1,5],[2,13],[3,1],[3,27],[5,26],[6,17],[7,23],[8,20],[9,10],[9,14],[10,19],[12,0],[12,21],[14,11],[16,6],[16,21],[17,24],[18,4],[18,11],[19,15],[20,7],[22,2],[22,4],[23,24],[25,8],[25,15],[26,13],[27,0]],"57":[[1,23],[3,24],[4,6],[4,24],[5,16],[5,18],[6,3],[7,11],[8,16],[8,26],[9,2],[10,10],[12,0],[12,21],[13,7],[13,17],[14,15],[14,26],[15,17],[19,10],[19,11],[20,1],[20,25],[22,21],[23,2],[25,0],[27,9],[27,22],[28,18]],"58":[[1,14],[1,19],[2,19],[3,26],[3,27],[5,15],[6,5],[7,18],[8,4],[10,7],[11,4],[12,15],[13,11],[13,18],[14,22],[16,21],[17,2],[17,8],[20,6],[20,24],[21,0],[22,16],[23,23],[25,9],[25,10],[26,24],[27,0],[28,9],[28,12]],"59":[[0,12],[1,26],[2,27],[3,15],[4,7],[5,21],[5,25],[7,14],[8,16],[8,26],[9,9],[9,11],[10,4],[10,27],[12,16],[13,6],[14,18],[15,25],[18,17],[19,6],[20,1],[21,11],[22,17],[23,3],[23,20],[24,0],[24,13],[28,19],[28,22],[29,2]],"60":[[0,20],[3,15],[3,19],[4,26],[5,9],[6,8],[6,23],[7,29],[8,18],[10,5],[11,21],[12,12],[13,0],[13,7],[15,27],[16,23],[16,25],[17,2],[17,11],[18,4],[19,14],[20,1],[21,24],[22,9],[24,1],[25,27],[26,22],[28,2],[28,10],[29,14]]};
  const sizes=Object.keys(seeds).map(Number);
  function orbit(n,[x,y]){
    const p=[[x,y],[y,n-1-x],[n-1-x,n-1-y],[n-1-y,x]];
    return (n%2 && x===y)?[p[0],p[2]]:p;
  }
  const expand=(n,list)=>list.flatMap(p=>orbit(n,p));
  function check(n,list){
    const p=expand(n,list),row=Array(n).fill(0),col=Array(n).fill(0);
    let bad=0,triples=0;
    for(let i=0;i<p.length;i++){
      const [x,y]=p[i];
      if(x<0||x>=n||y<0||y>=n)throw Error('Outside grid');
      row[y]++;col[x]++;
      for(let j=0;j<i;j++){
        const [u,v]=p[j];
        for(let h=0;h<j;h++){
          const [a,b]=p[h];triples++;
          if((x-a)*(v-b)===(y-b)*(u-a))bad++;
        }
      }
    }
    const distinct=new Set(p.map(v=>v.join(','))).size, full=row.concat(col).filter(x=>x===2).length;
    return {p,distinct,full,bad,triples,valid:bad===0&&full===2*n&&distinct===2*n&&p.length===2*n};
  }
  const fmt=z=>z.toLocaleString('en-AU');
  function board(g,n,len=142,cx=160,cy=88,lines=true){
    const step=len/(n-1),left=cx-len/2,bottom=cy+len/2,x=a=>left+a*step,y=a=>bottom-a*step;
    if(lines)for(let h=0;h<n;h++){
      g.line(x(h),y(0),x(h),y(n-1),'line',.8);
      g.line(x(0),y(h),x(n-1),y(h),'line',.8);
    }
    else g.rect(left,bottom-len,len,len,'white','line',0);
    function dot([u,v],c='teal',r=5){g.circle(x(u),y(v),r,c,'white',r>=4?1:.3)}
    return {x,y,dot,step};
  }
  function checkedBoard(n){
    const set=seeds[n];
    return {title:'Verify the '+n+' × '+n+' witness',height:300,poster:set.length-1,last:set.length-1,draw(i,g){
      const {p,distinct,full,bad,triples,valid}=check(n,set.slice(0,i+1));
      const {x,y,dot}=board(g,n,245,160,132,false);
      for(let h=5;h<n-1;h+=5){g.line(x(h),y(0),x(h),y(n-1),'mist',.9);g.line(x(0),y(h),x(n-1),y(h),'mist',.9)}
      if(n%2)g.line(x(0),y(n-1),x(n-1),y(0),'line',1,true);
      const last=orbit(n,set[i]);
      p.forEach((v,j)=>{if(j<p.length-last.length)dot(v,'teal',1.85)});
      last.forEach(v=>dot(v,'gold',2.7));
      g.text(160,272,distinct+' points   ·   '+fmt(triples)+' triples','ink',13);
      g.text(160,290,bad+' collinear   ·   '+full+' of '+(n*2)+' rows or columns full',bad?'red':'teal',12);
      return 'Seed '+(i+1)+' of '+set.length+' at ('+set[i].join(', ')+') adds '+last.length+' gold points. '+(i===set.length-1?(valid?'All checks pass.':'Check failed.'):'Every triple so far has been tested.');
    }};
  }
  const quart=[[0,1],[1,0]],eight=expand(4,quart);
  function gcd(a,b){return b?gcd(b,a%b):a}
  const cache={};
  function heuristic(n){
    if(cache[n])return cache[n];
    let t=-n*n*(n*n-1)/6;
    for(let a=1;a<n;a++)for(let b=1;b<=a;b++) t+=(a===b?2:4)*(n-a)*(n-b)*gcd(a,b);
    const triples=q=>q*(q-1)*(q-2)/6,q=t/triples(n*n);
    let log=triples(2*n)*Math.log1p(-q);
    for(let a=1;a<=2*n;a++)log+=Math.log((n*n+1-a)/a);
    return cache[n]={t,q,log};
  }
  const timings=[[34,2.92,550.61],[36,3.70,1721.67],[38,6.77,6029.78],[40,10.96,12016.51],[42,29.79,24653.03],[44,33.24,144613.52]];
  function axes(g,mx,my,min=0,labels=[min,(my+min)/2,my]){
    const x=h=>37+265*h/mx,y=h=>145-125*(h-min)/(my-min);
    labels.forEach(q=>{g.line(37,y(q),302,y(q),'line',1);g.text(31,y(q),q,'muted',11,'end')});
    g.line(37,20,37,145,'muted',1);
    return {x,y};
  }
  function curve(row,max){
    const [n,t0,t1]=row;
    return {title:'Fitted success curves · n = '+n,last:20,draw(i,g){
      const {x,y}=axes(g,max,100),t=max*i/20;
      const cdf=(h,m)=>100*-Math.expm1(-m*Math.max(h-t0,0)/t1);
      [1,384].forEach((m,j)=>{
        const c=j?'teal':'gold';
        let prev;
        for(let h=0;h<=100;h++){
          const u=h*max/100,pt=[x(u),y(cdf(u,m))];
          if(prev)g.line(...prev,...pt,c,2);
          prev=pt;
        }
        g.circle(x(t),y(cdf(t,m)),4,c,'white',1);
        g.text(90+132*j,175,m+' run'+(j?'s':'')+'   '+cdf(t,m).toFixed(2)+'%',c,12);
      });
      g.line(x(t0),20,x(t0),145,'muted',1,true);
      [0,max/2,max].forEach(z=>g.text(x(z),157,z+'s','muted',11));
      return 'At '+t.toFixed(1)+' s the fitted batch success chance is '+cdf(t,384).toFixed(1)+'%. The dashed threshold is '+t0+' s. These are model curves.';
    }};
  }
  window.paperScenes={
    coverage:{title:'The gap at 47',last:11,poster:11,draw(i,g){
      for(let n=41;n<=64;n++){
        const j=n-41,x=13+37*(j%8),y=18+41*Math.floor(j/8),here=sizes.indexOf(n),past=here<0&&n<61,covered=here>=0&&here<i;
        g.rect(x,y,32,31,past?'mint':covered?'teal':'mist',here>=0&&here===i-1?'gold':'none');
        g.text(x+16,y+16,n,covered?'white':'ink',14);
      }
      g.text(160,158,'Earlier cases in pale green','teal');
      return i===0?'Through 46 and also 48, 50 and 52 were already known.':'Add side '+sizes[i-1]+'. The first missing size in this list is now '+(sizes[i]||61)+'.';
    }},
    slope:{title:'A step of two across and one up',last:3,draw(i,g){
      const {x,y,dot}=board(g,7,142,111,89);
      g.line(x(0),y(0),x(6),y(3),'teal',2);
      for(let h=0;h<=i;h++)dot([2*h,h],h===i?'gold':'teal',6);
      g.text(249,54,'Step (2, 1)','teal');
      g.text(249,89,'('+2*i+', '+i+')','ink',18);
      g.text(249,130,i>=2?'Forbidden':'Still legal',i>=2?'red':'teal');
      return ['Begin at the origin.','Two points determine this sloping line.','The third point breaks the rule.','The outer segment has two interior grid points because gcd(6, 3) = 3.'][i];
    }},
    rows:{title:'Saturate a four-by-four board',last:4,draw(i,g){
      const {dot,y}=board(g,4,126,130,85);
      eight.filter(v=>v[1]<i).forEach(v=>dot(v,'teal',8));
      for(let h=0;h<4;h++)g.text(235,y(h),h<i?'2 / 2':'0 / 2',h<i?'teal':'muted');
      g.text(160,173,(2*i)+' occupied   ·   capacity 8');
      return 'Filling '+i+' rows to capacity gives '+2*i+' points. Each column also contains exactly two when the board is complete.';
    }},
    triples:{title:'Collinear triples before selection',last:8,draw(i,g){
      const n=i+3,{t,q}=heuristic(n);
      g.text(160,19,'Grid '+n+' × '+n);
      for(let h=3;h<=n;h++){
        const z=heuristic(h),y=21+(h-2)*14;
        g.text(23,y,h,'muted',11);
        g.rect(43,y-5,z.q*1970,10,h===n?'teal':'mint','none',1);
        g.text(289,y,(z.q*100).toFixed(2)+'%','ink',11,'end');
      }
      g.text(160,171,fmt(t)+' collinear triples');
      return 'Of all triples on this grid, '+(100*q).toFixed(2)+'% are collinear. Their number grows as their fraction falls.';
    }},
    threshold:{title:'Where the leading term changes sign',last:16,draw(i,g){
      const {x,y}=axes(g,2.1,.8,-.8),z=1.2+i*.05,L=Math.PI/Math.sqrt(3),f=u=>u-3*u**3/Math.PI**2;
      for(let h=1;h<=105;h++)g.line(x((h-1)/50),y(f((h-1)/50)),x(h/50),y(f(h/50)),h/50<L?'teal':'red',2.5);
      g.line(x(L),20,x(L),145,'muted',1,true);
      g.circle(x(z),y(f(z)),5,'gold','white');
      g.text(160,169,'λ = '+z.toFixed(2)+'     coefficient '+f(z).toFixed(3));
      return 'Dashed line at '+L.toFixed(4)+'. The leading term in the log estimate is '+(z<L?'positive.':'negative.')+' This calculation uses the independence heuristic.';
    }},
    cutoff:{title:'Test the heuristic at 493',last:5,draw(i,g){
      const {log}=heuristic(i+490);
      g.text(160,17,'Estimated count for 2n points');
      for(let h=0;h<=5;h++){
        const n=h+490,z=Math.exp(heuristic(n).log),y=41+22*h;
        g.text(22,y,n,'muted',12);g.rect(48,y-7,z*74,14,h===i?z>1?'teal':'gold':'mist');
        g.text(298,y,z.toFixed(3),'ink',13,'end');
      }
      g.line(122,29,122,162,'ink',1.5,true);g.text(122,174,'1','ink',12);
      return 'At n = '+(490+i)+' the log count is '+log.toFixed(3)+'. The dashed line marks one expected set in the model.';
    }},
    turn:{title:'Two switches, eight sites',last:7,draw(i,g){
      const {dot}=board(g,4,133,160,89);
      eight.slice(0,i+1).forEach((p,h)=>dot(p,h<4?'teal':'gold',8));
      g.text(160,176,'('+eight[i].join(', ')+')   ·   '+(i+1)+' of 8 sites');
      return 'Start at ('+quart[Math.floor(i/4)].join(', ')+'). Apply '+(i%4)+' quarter-turns. A full turn would return to the seed.';
    }},
    domain:{title:'The odd-grid diagonal exception',last:3,draw(i,g){
      const {x,y,dot}=board(g,5,132,160,84);
      g.rect(x(0)-9,y(1)-9,84,51,'mint','teal');
      if(i>0)g.line(x(0),y(4),x(4),y(0),'red',2,true);
      if(i>=2)orbit(5,[1,1]).forEach(v=>dot(v,'gold',7));
      if(i>=3)orbit(5,[2,0]).forEach(v=>dot(v,'teal',7));
      g.text(160,175,'Illustration of the orbit rules','muted',12);
      return ['The representative rectangle holds six sites.','The red anti-diagonal must stay empty, including the centre.','Gold marks the two-site orbit of (1, 1).','The green orbit of (2, 0) has all four images. This diagram shows orbit sizes only.'][i];
    }},
    links:{title:'Figure 1 · count the joining segments',last:12,height:297,poster:12,draw(i,g){
      const {x,y,dot}=board(g,60,250,160,132,false),p=expand(60,seeds[60]),count=i*10;
      let seg='';
      for(let a=0;a<count;a++){
        const [u,v]=p[a];
        for(let b=0;b<a;b++){
          const [s,t]=p[b];
          seg+='M'+x(u).toFixed(1)+' '+y(v).toFixed(1)+'L'+x(s).toFixed(1)+' '+y(t).toFixed(1);
        }
      }
      if(seg)g.path(seg,'#a7c4d6',.24);
      p.forEach((v,j)=>dot(v,j<count?'red':'muted',j<count?1.9:1.4));
      g.text(160,279,count+' active points   ·   '+fmt(count*(count-1)/2)+' segments');
      return 'Join every pair of red dots. Crossings between segments are allowed. A third selected dot on the same line would fail the test.';
    }},
    coefficients:{title:'A line can use two sites at once',last:3,draw(i,g){
      const {x,y,dot}=board(g,4,128,137,80);
      g.line(x(0)-8,y(3),x(3)+8,y(3),'purple',2);
      const a=i%2,b=Math.floor(i/2);
      if(a)orbit(4,[0,0]).forEach(v=>dot(v,'teal',7));
      if(b)orbit(4,[0,1]).forEach(v=>dot(v,'gold',7));
      g.text(262,22,'Row 3','purple',12);
      g.text(160,171,'2 × '+a+' + 1 × '+b+' = '+(2*a+b)+(2*a+b>2?'   ✗':'   ≤ 2'),2*a+b>2?'red':'ink',16);
      return 'The corner orbit contributes two points to the top row. The other contributes one. '+(i===3?'Choosing both breaks the cap.':'The cap is respected on this row.');
    }},
    det:{title:'Move the third point',last:4,draw(i,g){
      const {x,y,dot}=board(g,5,128,130,84),d=2*i-4;
      g.line(x(0),y(0),x(4),y(2),'teal',2,true);
      g.path('M '+x(0)+' '+y(0)+' L '+x(2)+' '+y(1)+' L '+x(4)+' '+y(i)+' Z',d?'teal':'red',2,'mint');
      dot([0,0]);dot([2,1]);dot([4,i],d?'gold':'red',7);
      g.text(245,y(i),'(4, '+i+')');
      g.text(160,173,'2 × '+i+' − 1 × 4 = '+d,d?'ink':'red',16);
      return d?'The triangle has area '+Math.abs(d)/2+'. Its three vertices are safe.':'Zero area. All three points lie on one line.';
    }},
    allChecks:{title:'Eleven independent checks',last:10,draw(i,g){
      const n=sizes[i],{p,valid,full,triples,bad}=check(n,seeds[n]),{dot}=board(g,n,128,80,84,false);
      p.forEach(v=>dot(v,'teal',1.4));
      ['n = '+n,p.length+' sites',fmt(triples)+' triples',bad+' aligned',full+' rows + columns'].forEach((v,h)=>g.text(230,28+h*27,v,h===0?'teal':'ink',13));
      g.text(160,168,valid?'Pass   ·   every row and column has two':'Check failed',valid?'teal':'red',12);
      return 'Each of the '+fmt(triples)+' unordered triples was tested by the integer determinant. There are '+bad+' collinear triples.';
    }},
    sizes:{title:'Full and reduced models',last:4,draw(i,g){
      const [n,a,b,c,d]=[[56,3136,784,415230,103868],[57,3249,812,446296,118241],[58,3364,841,476358,119160],[59,3481,870,510756,135183],[60,3600,900,546354,136660]][i];
      g.text(160,17,'n = '+n);
      [[a,b],[c,d]].forEach(([full,part],j)=>{
        const y=46+69*j;
        g.text(17,y,j?'Rules':'Variables','ink',13,'start');
        g.text(302,y,fmt(full)+' → '+fmt(part),'ink',13,'end');
        g.rect(17,y+14,285,18,'mist');g.rect(17,y+14,285*part/full,18,'teal');
      });
      return 'The coloured share remains after the reduction. Variables fall by a factor of '+(a/b).toFixed(2)+' and rules by '+(c/d).toFixed(2)+'.';
    }},
    race:{title:'Stop at the first finish',last:6,draw(i,g){
      const sec=i*3;
      [18,52,31].forEach((t,j)=>{
        const y=35+44*j;
        g.text(12,y,'ABC'[j],'ink',14);
        g.rect(30,y-10,t*5,20,'mist');g.rect(30,y-10,sec*5,20,sec===t?'gold':'teal');
        g.line(30+t*5,y-13,30+t*5,y+13,'ink',1.5);
      });
      g.text(160,164,sec+' seconds');
      return i===6?'A finishes after 18 seconds. B and C are stopped.':'Three illustrative runs would take 18, 52 and 31 seconds alone. The fastest determines the batch time.';
    }},
    amplify:{title:'One chance in a hundred per run',last:6,poster:6,draw(i,g){
      const workers=[1,8,24,48,96,192,384],M=workers[i];
      workers.forEach((q,j)=>{
        const y=20+23*j,z=100*(1-.99**q);
        g.text(32,y,q,'ink',12,'end');g.rect(44,y-7,z*1.94,14,j===i?'teal':'mint');
        g.text(306,y,z.toFixed(2)+'%','ink',12,'end');
      });
      return 'With '+M+' independent run(s), the probability of success by this deadline rises to '+(100*(1-.99**M)).toFixed(2)+'%.';
    }},
    curve34:curve(timings[0],12),curve44:curve(timings[5],2000),
    workers:{title:'More workers, same overhead',last:7,draw(i,g){
      const M=[1,2,4,8,16,32,128,384][i],t0=33.24,t1=144613.52,z=t1/M;
      g.text(160,26,M+' worker'+(M===1?'':'s')+' at n = 44','ink',16);
      g.text(160,61,'Threshold     '+t0+' s','gold',14);
      g.text(160,90,'Delay     '+z.toFixed(2)+' s','teal',14);
      g.rect(14,112,292,18,'teal','none',1);g.rect(14,112,292*t0/(t0+z),18,'gold','none',1);
      g.text(160,158,'Mean     '+(t0+z).toFixed(2)+' s','ink',16);
      return 'The bar shows the two shares of the modelled mean. Dividing the wait among workers leaves the initial '+t0+' seconds unchanged.';
    }},
    deadlines:{title:'From Table 3 to deadlines',last:5,draw(i,g){
      const [n,t0,t1]=timings[i],d=t1/384,times=[t0+d*Math.LN2,t0+d,t0+d*Math.log(50)];
      g.text(160,14,'n = '+n+'   ·   384 workers');
      times.forEach((t,j)=>{
        const y=40+48*j;
        g.text(14,y,['Median','Mean','98% deadline'][j],'ink',13,'start');
        g.text(304,y,t.toFixed(2)+' s','ink',13,'end');
        g.rect(15,y+11,289*t/times[2],14,['teal','purple','gold'][j]);
      });
      return 'Using the rounded parameters, the 98% deadline is '+(times[2]/times[0]).toFixed(2)+' times the median at this size.';
    }},
    evenPlot:{title:'Figure 5 · model deadlines',last:5,poster:5,draw(i,g){
      const {x,y}=axes(g,10,4,0,[0,1,2,3,4]);
      [Math.LN2,Math.log(50)].forEach((factor,j)=>{
        const c=j?'gold':'teal';let prev;
        timings.forEach(([n,a,b],h)=>{
          if(h>i)return;
          const pt=[x(n-34),y(Math.log10(a+b/384*factor))];
          if(prev)g.line(...prev,...pt,c,2);
          g.circle(...pt,4,c);prev=pt;
          if(!j)g.text(pt[0],157,n,'muted',11);
        });
        g.text(90+144*j,177,j?'98% deadline':'Median',c,12);
      });
      return 'Vertical axis is log₁₀ seconds. Each unit multiplies the time by ten. Lines join calculated deadlines through n = '+timings[i][0]+'.';
    }},
    warm:{title:'Why keeping a smaller board is risky',last:4,draw(i,g){
      const {x,y,dot}=board(g,6,133,160,86);
      const old=eight.map(([a,b])=>[a+1,b+1]),corners=[[0,0],[0,5],[5,0],[5,5]];
      old.forEach(v=>dot(v));
      corners.forEach((v,j)=>dot(v,j<i?'gold':'muted',j<i?6:3));
      if(i>0)g.line(x(0),y(0),x(2),y(4),'red',2,true);
      g.text(160,173,8+i+' of 12 points');
      return 'Keeping the inner eight fixed forces every new point into a corner. '+(i===0?'All inner rows and columns are full.':'Already (0, 0), (1, 2) and (2, 4) lie on one line.');
    }}
  };
  sizes.forEach(n=>{window.paperScenes['cert'+n]=checkedBoard(n)});
})();
