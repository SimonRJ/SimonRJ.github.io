'use strict';
window.scenesBefore=window.paperScenes||{};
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
window.paperScenes=Object.assign(window.scenesBefore,window.paperScenes);

// Pictures for the notes. Boards, lines and estimates are computed here; See also checks/other-11.js.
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

const col=(p,q,r)=>(p[0]-r[0])*(q[1]-r[1])===(p[1]-r[1])*(q[0]-r[0]),B3=x=>x*(x-1)*(x-2)/6;
const grid=(g,n,x0,y0,s)=>{for(let i=0;i<n;i++)for(let j=0;j<n;j++)g.circle(x0+i*s,y0-j*s,s>16?3:2,'line')};
const SOL=memo(n=>{const R=[],P=[],free=(x,y)=>P.every((p,i)=>P.slice(0,i).every(q=>!col(p,q,[x,y]))),go=r=>{if(r===n){R.push(P.map(p=>p.slice()));return}for(let a=0;a<n;a++){if(!free(a,r))continue;P.push([a,r]);for(let b=a+1;b<n;b++)if(free(b,r)){P.push([b,r]);go(r+1);P.pop()}P.pop()}};go(0);return R});
widget('small','All perfect small boards',t=>{const c=t.canvas(190);let [n,k]=args(t,[5,1]),out;const go=()=>{const g=c.clear(),R=SOL(n),m=(k-1)%R.length,s=150/(n-1),x0=85,y0=170;grid(g,n,x0,y0,s);R[m].forEach(p=>g.circle(x0+p[0]*s,y0-p[1]*s,Math.min(9,s*.28),'teal'));out(`n = ${n}: picture ${m+1} of ${R.length}. ${2*n} points, two in each row and each column, and no three in line.`)};t.slider('n =',2,6,n,v=>{n=v;go()});t.slider('Number:',1,50,k,v=>{k=v;go()});out=t.say();go()});
widget('three','Are these three in line?',t=>{const c=t.canvas(180);let [a,b]=args(t,[4,4]),out;const go=()=>{const g=c.clear(),s=26,x0=70,y0=166,P=[1,1],Q=[3,2],R=[a,b],q=(P[0]-R[0])*(Q[1]-R[1])-(P[1]-R[1])*(Q[0]-R[0]);grid(g,7,x0,y0,s);const to=p=>[x0+p[0]*s,y0-p[1]*s];g.line(...to([-1,0]),...to([6.6,3.8]),q?'line':'red',2);[P,Q].forEach(p=>g.circle(...to(p),7,'teal'));g.circle(...to(R),7,q?'gold':'red');out(`Points (1, 1), (3, 2) and (${a}, ${b}). (1 − ${a})(2 − ${b}) − (1 − ${b})(3 − ${a}) = ${mn(q)}. `+(q?'Not 0: they are not in line.':'It is 0: they lie on one line.'))};t.slider('Third point, across:',0,6,a,v=>{a=v;go()});t.slider('up:',0,6,b,v=>{b=v;go()});out=t.say();go()});
widget('levels3','Three straight lines to compare',t=>{const c=t.canvas(170);let [n]=args(t,[60]),out;const go=()=>{const g=c.clear(),X=v=>34+250*v/100,Y=v=>150-130*v/200;g.line(34,150,300,150);[[2,'teal','2n'],[1.8138,'gold','1.81 n'],[1.5,'purple','1.5 n']].forEach(([m,q,s],i)=>{g.line(X(0),Y(0),X(100),Y(100*m),q,2.4);g.text(X(100)+4,Y(100*m)+[-4,4,2][i],s,q,12,'start');g.circle(X(n),Y(n*m),4.5,q)});g.line(X(n),20,X(n),150,'muted',1,1);out(`n = ${n}: at most ${2*n} points. The guess for large n: about ${Math.round(1.8138*n)}. The known construction for large n: about ${Math.round(1.5*n)}.`)};t.slider('n =',10,100,n,v=>{n=v;go()},10);out=t.say();go()});
widget('hyper','A curve in clock arithmetic',t=>{const c=t.canvas(190);let [p]=args(t,[11]),out;const go=()=>{const g=c.clear(),s=160/p,P=[];for(let x=1;x<p;x++)for(let y=1;y<p;y++)if(x*y%p===1)P.push([x,y]);g.rect(80,12,160,160,'mist','none',2);P.forEach(q=>g.rect(80+q[0]*s,172-(q[1]+1)*s,s-1,s-1,'teal','none',1));g.text(160,182,'x','muted',12);g.text(68,92,'y','muted',12);out(`Modulo ${p}: the points with x · y ≡ 1. For example ${P[1][0]} · ${P[1][1]} = ${P[1][0]*P[1][1]} ≡ 1. There are ${P.length} points, and no three are in line.`)};sel(t,'Prime',[5,7,11,13,17,19].map(x=>[x,x]),p,v=>{p=v;go()});out=t.say();go()});
widget('between','Points between two ends',t=>{const c=t.canvas(176);let [a,b]=args(t,[4,2]),out;const go=()=>{const g=c.clear(),n=7,s=24,x0=30,y0=160,d=gcd(a,b);grid(g,n,x0,y0,s);const to=(x,y)=>[x0+x*s,y0-y*s];g.line(...to(0,0),...to(a,b),'purple',2);range(d+1).forEach(k=>g.circle(...to(a/d*k,b/d*k),6,k===0||k===d?'teal':'gold'));g.rect(x0-6,y0-b*s-6-(n-1-b)*0,a*s+12,b*s+12,'none','muted',4);g.text(250,40,'gcd = '+d,'gold',16);g.text(250,76,'between: '+(d-1),'ink',14);g.text(250,112,'places: '+(n-a)*(n-b),'teal',14);out(`From one end go ${a} across and ${b} up. gcd(${a}, ${b}) = ${d}, so ${d-1} grid point${d===2?'':'s'} lie${d===2?'s':''} between. This step fits into the 7 × 7 grid in (7 − ${a})(7 − ${b}) = ${(7-a)*(7-b)} places.`)};t.slider('a =',1,6,a,v=>{a=v;go()});t.slider('b =',1,6,b,v=>{b=v;go()});out=t.say();go()});
const TN=memo(n=>{let s=0;for(let a=1;a<n;a++)for(let b=1;b<n;b++)s+=(n-a)*(n-b)*gcd(a,b);return 2*s-n*n*(n*n-1)/6}),LB=(N,k)=>{let s=0;for(let a=1;a<=k;a++)s+=Math.log10((N-a+1)/a);return s};
const LC=(n,k)=>LB(n*n,k)+B3(k)*Math.log10(1-TN(n)/B3(n*n));
widget('count','How many sets are expected?',t=>{const c=t.canvas(170);let [n,m]=args(t,[60,20]),out;const go=()=>{const g=c.clear(),k=Math.round(n*m/10),V=range(26).map(i=>LC(n,Math.round(n*i/10)));const M=Math.max(...V),lo=Math.min(-M*.4,V[25]),X=i=>34+260*i/25,Y=v=>150-134*(v-lo)/(M-lo);g.line(34,Y(0),300,Y(0),'gold',1.6,1);let d='';V.forEach((v,i)=>d+=(i?'L':'M')+X(i).toFixed(1)+' '+Y(v).toFixed(1));g.path(d,'teal',2.5);g.line(X(20),16,X(20),154,'muted',1,1);g.text(X(20),163,'2n','muted',12);g.circle(X(m),Y(LC(n,k)),5.5,'purple','ink');const v=LC(n,k);out(`n = ${n}, k = ${k} points: the estimate is about 10 to the power ${mn(v.toFixed(1))}. `+(v>0?'More than one set is expected.':'Less than one set is expected.'))};sel(t,'n =',[20,60,200,493].map(x=>[x,x]),n,v=>{n=v;go()});t.slider('10 k/n =',1,25,m,v=>{m=v;go()});out=t.say();go()});
widget('halfturn','The estimate with symmetry',t=>{const c=t.canvas(150);const L=[4,10,20,40,60];let [k]=args(t,[4]),out;const f=n=>LB(n*n/2,n)+B3(2*n)*Math.log10(1-TN(n)/B3(n*n));const go=()=>{const g=c.clear();g.line(30,60,306,60,'gold',1.8,1);g.text(26,60,'1','gold',13,'end');L.forEach((n,i)=>{const a=LC(n,2*n),b=f(n),x=44+i*54;g.rect(x,60-a*1.6,18,Math.max(1,a*1.6),'teal','none',2);g.rect(x+20,60,18,Math.max(1.5,-b*.85),i===k?'red':'rose','none',2);g.text(x+19,144,'n='+n,i===k?'ink':'muted',12)});const n=L[k];out(`n = ${n}. Without symmetry the estimate is about 10 to the power ${LC(n,2*n).toFixed(1)}. With half-turn symmetry it is about 10 to the power ${mn(f(n).toFixed(1))}. But such sets exist!`)};sel(t,'n =',L.map((x,i)=>[i,x]),k,v=>{k=v;go()});out=t.say();go()});
widget('rules','One rule for each line',t=>{const c=t.canvas(176);const D=[[1,0],[1,1],[2,1],[1,2],[3,1]];let [k,m]=args(t,[2,1]),out;const go=()=>{const g=c.clear(),n=7,s=24,x0=90,y0=160,[a,b]=D[k];let L=[],seen=new Set();for(let x=0;x<n;x++)for(let y=0;y<n;y++){if(x-a>=0&&y-b>=0)continue;const l=[];for(let u=x,v=y;u<n&&v<n;u+=a,v+=b)l.push([u,v]);if(l.length>2)L.push(l)}const q=L[(m-1)%L.length];grid(g,n,x0,y0,s);g.line(x0+q[0][0]*s,y0-q[0][1]*s,x0+q[q.length-1][0]*s,y0-q[q.length-1][1]*s,'gold',3);q.forEach(p=>g.circle(x0+p[0]*s,y0-p[1]*s,6,'teal'));out(`Direction ${a} across, ${b} up. This line has ${q.length} grid points. Rule: the sum of their ${q.length} variables is at most 2. There are ${L.length} such lines in this direction.`)};sel(t,'Direction',D.map((d,i)=>[i,d.join(', ')]),k,v=>{k=v;go()});t.slider('Line:',1,15,m,v=>{m=v;go()});out=t.say();go()});
const HS=n=>n%2?[(n+1)/2,(n-1)/2]:[n/2,n/2],OR=(n,x,y)=>{const p=[[x,y],[y,n-1-x],[n-1-x,n-1-y],[n-1-y,x]];return n%2&&x===y?[p[0],p[2]]:p};
widget('orbit4','One choice, four points',t=>{const c=t.canvas(190);let [n,i,j]=args(t,[8,1,2]),out;const go=()=>{const g=c.clear(),[a,b]=HS(n);i=Math.min(i,a-1);j=Math.min(j,b-1);const s=168/n,x0=76,y0=178,O=OR(n,i,j);range(n).forEach(x=>range(n).forEach(y=>{const an=n%2&&x+y===n-1;g.rect(x0+x*s,y0-(y+1)*s,s-1.5,s-1.5,an?'rose':x<a&&y<b?'mint':'mist','none',1)}));O.forEach((p,q)=>g.circle(x0+(p[0]+.5)*s,y0-(p[1]+.5)*s,s*.34,q?'purple':'gold'));out(`n = ${n}. The green part has ${a} · ${b} = ${a*b} places. The choice (${i}, ${j}) switches on ${O.length} points: ${O.map(p=>'('+p.join(', ')+')').join(', ')}.`+(n%2?' The red diagonal stays empty.':''))};sel(t,'n =',[6,7,8,9,10,11].map(x=>[x,x]),n,v=>{n=v;go()});t.slider('i =',0,5,i,v=>{i=v;go()});t.slider('j =',0,4,j,v=>{j=v;go()});out=t.say();go()});
steps('samekey','One line, many pairs',['Each pair of points gives a line. Here are three pairs on the same line.','List all grid points of the line, always in the same order. This list is the key.','All three pairs give the same key. So the rule is stored only once.'],(i,g)=>{const s=24,x0=26,y0=158;grid(g,6,x0,y0,s);const L=[[0,1],[1,2],[2,3],[3,4],[4,5]],to=p=>[x0+p[0]*s,y0-p[1]*s];g.line(...to(L[0]),...to(L[4]),'line',2);[[0,2,'teal'],[1,4,'gold'],[3,4,'purple']].forEach(([a,b,q],j)=>{g.circle(...to(L[a]),7-j,'none',q);g.circle(...to(L[b]),7-j,q);g.text(238,24+j*24,`(${L[a]}) and (${L[b]})`,q,14)});if(i>0){g.rect(166,100,146,26,'mint','teal',4);g.text(239,113,'01 12 23 34 45','ink',14)}if(i>1)g.text(239,144,'stored once','teal',14)},172);
const LN=memo(n=>{let c=0;for(let a=0;a<n;a++)for(let b=0;b<n;b++){if(gcd(a,b)!==1)continue;const f=k=>Math.max(0,n-k*a)*Math.max(0,n-k*b);c+=(a&&b?2:1)*(f(2)-f(3))}return c});
widget('howmany','How many lines have three points?',t=>{const c=t.canvas(160);let [n]=args(t,[60]),out;const go=()=>{const g=c.clear(),M=LN(60);range(12).forEach(i=>{const m=5*(i+1),h=118*LN(m)/M;g.rect(26+i*23,134-h,19,Math.max(1,h),m===n?'gold':'teal','none',2);g.text(35+i*23,146,m,'muted',11)});out(`n = ${n}: ${LN(n).toLocaleString('en')} lines. The rough formula 5n⁴/(12π²) gives ${Math.round(5*n**4/12/Math.PI**2).toLocaleString('en')}.`)};t.slider('n =',5,60,n,v=>{n=v;go()},5);out=t.say();go()});
const RND=s=>{let x=s*7919+13;return()=>(x=(x*1103515245+12345)%2147483648)/2147483648};
widget('first','Many runs, one winner',t=>{const c=t.canvas(170);let [M,s]=args(t,[24,1]),out;const go=()=>{const g=c.clear(),R=RND(s),T=range(M).map(()=>5-100*Math.log(1-R()*.999)),m=Math.min(...T),h=Math.min(9,140/M);T.forEach((v,i)=>{const w=Math.min(280,v*.9);g.rect(20,10+i*h,w,Math.max(1.2,h-1.5),v===m?'gold':'mint','none',1)});g.line(20+m*.9,6,20+m*.9,14+M*h,'red',1.8);out(`${M} runs with a mean of about 105 seconds each (invented numbers). The fastest needs ${m.toFixed(0)} seconds. Then all others are stopped.`)};t.slider('Runs:',1,64,M,v=>{M=v;go()});t.slider('Try:',1,20,s,v=>{s=v;go()});out=t.say();go()});
widget('allfail','All runs must fail',t=>{const c=t.canvas(120);let [p,M]=args(t,[10,20]),out;const go=()=>{const g=c.clear(),S=1-p/100,r=S**M;g.text(14,20,'one run still searching','muted',12,'start');g.rect(14,30,290,18,'mist');g.rect(14,30,290*S,18,'gold');g.text(14,70,M+' runs all still searching','muted',12,'start');g.rect(14,80,290,18,'mist');g.rect(14,80,Math.max(1,290*r),18,'red');out(`One run has finished with chance ${p}%. ${(S).toFixed(2)} to the power ${M} = ${r.toFixed(4)}. So the chance of a first success is ${(100*(1-r)).toFixed(1)}%.`)};t.slider('Chance in %:',1,50,p,v=>{p=v;go()});t.slider('Runs:',1,100,M,v=>{M=v;go()});out=t.say();go()});
const TT=[[34,2.92,550.61],[36,3.70,1721.67],[38,6.77,6029.78],[40,10.96,12016.51],[42,29.79,24653.03],[44,33.24,144613.52]];
widget('delay','Wait, then luck',t=>{const c=t.canvas(170);let [k,p]=args(t,[5,50]),out;const go=()=>{const g=c.clear(),[n,a,b]=TT[k],m=b/384,E=a+m*4.2,X=v=>34+264*v/E,Y=v=>146-124*v,tp=a+m*Math.log(100/(100-p));g.line(34,146,304,146);g.line(X(0),Y(0),X(a),Y(0),'red',3);curve(g,v=>1-Math.exp(-Math.max(0,v-a)/m),a,E,X,Y);g.line(34,Y(p/100),X(tp),Y(p/100),'gold',1.5,1);g.line(X(tp),Y(p/100),X(tp),146,'gold',1.5,1);g.circle(X(tp),Y(p/100),5,'purple','ink');g.text(X(a),160,'t₀','red',13);out(`n = ${n}, 384 runs: nothing before ${a} s. After ${tp.toFixed(1)} s the chance of a success is ${p}%.`)};sel(t,'n =',TT.map((x,i)=>[i,x[0]]),k,v=>{k=v;go()});t.slider('Chance in %:',5,98,p,v=>{p=v;go()});out=t.say();go()});
widget('extend','Draw the line further',t=>{const c=t.canvas(176);let [n]=args(t,[60]),out;const go=()=>{const g=c.clear(),X=v=>40+260*(v-34)/30,Y=v=>158-20*v;const F=[Math.LN2,Math.log(50)].map(f=>{const y=TT.map(r=>Math.log10(r[1]+r[2]/384*f)),x=TT.map(r=>r[0]),a=39,b=sum(y)/6,s=sum(x.map((v,i)=>(v-a)*(y[i]-b)))/sum(x.map(v=>(v-a)**2));return v=>b+s*(v-a)});g.line(40,Y(5.9365),300,Y(5.9365),'red',1.8,1);g.text(44,Y(5.9365)-9,'10 days','red',12,'start');[0,2,4,6].forEach(v=>g.text(32,Y(v),v,'muted',12,'end'));F.forEach((f,i)=>{g.line(X(34),Y(f(34)),X(64),Math.max(6,Y(f(64))),i?'gold':'teal',2);TT.forEach(r=>g.circle(X(r[0]),Y(Math.log10(r[1]+r[2]/384*[Math.LN2,Math.log(50)][i])),3.5,i?'gold':'teal'));g.circle(X(n),Math.max(6,Y(f(n))),5,'purple','ink')});const d=f=>{const s=10**f(n);return s<3600?(s/60).toFixed(1)+' minutes':s<86400?(s/3600).toFixed(1)+' hours':(s/86400).toFixed(1)+' days'};out(`n = ${n}: half of the experiments end after about ${d(F[0])}, 98% after about ${d(F[1])}. Lines through the six pairs of values from Table 3. (Height: powers of ten, in seconds.)`)};t.slider('n =',34,64,n,v=>{n=v;go()},2);out=t.say();go()});
steps('taut','Some rules say nothing',['A line with four grid points: at most two may be chosen.','Two of the points lie on the diagonal that must stay empty.','Only two free points are left. They can never be more than two. So the rule can be thrown away.'],(i,g)=>{const X=[60,125,190,255];g.line(30,70,290,70,'line',2);X.forEach((x,j)=>{const e=i>0&&(j===1||j===2);nd(g,x,70,e?'0':'?',e?'rose':i>1?'mint':'white',17)});g.text(160,120,i<2?'sum ≤ 2':'always true','ink',16)},142);
steps('solver','How the program searches',['Make a guess: this point is chosen.','The rules exclude other points. In each row and line at most two are allowed.','After more guesses a contradiction appears: in one row too few places are left.','The program notes the reason as a new rule. It never makes this mistake again. Then it goes back.'],(i,g)=>{const s=26,x0=92,y0=8,C=[[0,0],[1,1]],X=i>0?[[2,2],[3,3],[4,4]]:[];range(5).forEach(a=>range(5).forEach(b=>{const on=C.some(p=>p[0]===a&&p[1]===b),off=X.some(p=>p[0]===a&&p[1]===b),bad=i>1&&b===4&&a!==2;g.cell(x0+a*s,y0+b*s,s-2,s-2,on?'●':off?'✗':bad?'✗':'',on?'teal':off||bad?'rose':'mist',on?'white':'red',14)}));if(i>1)g.text(270,y0+4.5*s,'only one left','red',12);if(i>2){g.rect(80,142,160,22,'sand','gold',4);g.text(160,153,'new rule learned','ink',13)}},170);
})();
// Formulas in the headings of "The thread of the argument" keep their own layout: the page style meant for the small label also caught their inner spans.
for(const s of document.styleSheets)try{for(const r of s.cssRules)if(r.selectorText==='.p-flow li span:first-child')r.selectorText='.p-flow li>span:first-child'}catch(e){}
