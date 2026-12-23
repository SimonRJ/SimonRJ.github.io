'use strict';
(() => {
  // Counts used to recalculate the three growth plots from Tables 2 and 3.
  const r=[0, 1, 1, 2, 4, 10, 24, 66, 174, 504, 1406, 4210, 12198, 37378, 111278, 346846, 1053874, 3328188, 10274466, 32786630, 102511418, 329903058, 1042277722, 3377919260, 10765024432, 35095839848, 112670468128, 369192702554, 1192724674590, 3925446804750, 12750985286162, 42126805350798, 137494070309894, 455792943581400, 1493892615824866, 4967158911871358, 16341143303881194, 54480174340453578, 179830726231355326, 600994488311709056, 1989761816656666392, 6664356253639465480, 22124273546267785420, 74248957195109578520, 247100408917982623532, 830776205506531894760];
  const m=[0, 1, 1, 2, 3, 8, 14, 42, 81, 262, 538, 1828, 3926, 13820, 30694, 110954, 252939, 933458, 2172830, 8152860, 19304190, 73424650, 176343390, 678390116, 1649008456, 6405031050, 15730575554, 61606881612, 152663683494, 602188541928, 1503962954930, 5969806669034, 15012865733351, 59923200729046, 151622652413194, 608188709574124, 1547365078534578, 6234277838531806, 15939972379349178, 64477712119584604, 165597452660771610, 672265814872772972, 1733609081727968492, 7060941974458061392];
  const k=[0, 1, 1, 3, 9, 28, 89, 287, 935, 3072, 10157, 33767, 112736, 377836, 1270203, 4282311, 14470629, 49005732, 166261653, 565055147, 1923186472, 6554868916, 22367933148, 76417819396, 261335128098, 894597454360, 3064970675173];
  const ko=[0, 1, 1, 2, 5, 13, 36, 102, 299, 889, 2698, 8267, 25684, 80349, 253872, 806334, 2580279, 8290645, 26794566, 86881179, 283034120, 924521718, 3031535538, 9962795554];
  const reverse=s=>[...s].reverse().join(''), complement=s=>[...s].map(x=>s.length+1-Number(x)).join('');
  const images=s=>[s,reverse(s),complement(s),complement(reverse(s))];
  function legal(s){
    const at=x=>s.indexOf(String(x));
    for(let j=1;j<s.length;j++){
      const inside=x=>(at(x)-at(j))*(at(x)-at(j+1))<0;
      for(let h=j+2;h<s.length;h+=2) if(inside(h)!==inside(h+1)) return false;
    }
    return true;
  }
  const tip=s=>legal(s+(s.length+1)), tips=s=>(tip(complement(s))?'o':'i')+(tip(s)?'o':'i');
  function stack(g,s,x,y,h,highlight=0,exposed=false){
    const loc=n=>y+(s.indexOf(String(n))-(s.length-1)/2)*h, w=h*0.64;
    for(let k=1;k<s.length;k++){
      const a=loc(k),b=loc(k+1),d=k%2?1:-1,rad=Math.abs(a-b)/2;
      g.path('M '+(x+d*w)+' '+a+' A '+rad+' '+rad+' 0 0 '+Number((a<b)===(d>0))+' '+(x+d*w)+' '+b,k%2?legal(s)?'teal':'red':'gold',2.6);
    }
    [...s].forEach((v,j)=>{
      g.rect(x-w,loc(v)-0.4*h,2*w,h*0.8,+v===highlight?'sand':'mist','line',3);
      g.text(x,loc(v),v,'ink',Math.min(15,h*0.66));
    });
    if(exposed){
      [1,s.length].forEach((v,j)=>{
        const d=j&&s.length%2?1:-1, free=tips(s)[j]==='o';
        if(free) g.arrow(x+d*w,loc(v),x+d*(w+2*h),loc(v),'teal',2);
        else g.circle(x+d*(w+4),loc(v),4,'red');
      });
    }
  }
  const levels=[[],['1']];
  for(let n=2;n<=7;n++) levels[n]=levels[n-1].flatMap(p=>Array.from({length:n},(_,i)=>p.slice(0,i)+n+p.slice(i))).filter(legal);
  const reps=n=>levels[n].filter(v=>v[0]==='1');
  const root=['1234','1243','1432','1342'];
  const classes=n=>[...new Set(levels[n].map(s=>images(s).sort()[0]))];
  const groups=classes(4);
  function axes(g,last,max,min=0){
    const X=n=>32+267*n/last,Y=n=>146-123*(n-min)/(max-min);
    [min,(min+max)/2,max].forEach(z=>{g.line(32,Y(z),299,Y(z),'line',1);g.text(25,Y(z),z,'muted',11,'end')});
    for(let j=10;j<=last;j+=10)g.text(X(j),159,j,'muted',11);
    g.text(20,159,'n','ink',11);
    return [X,Y];
  }
  const t=r.map((v,n)=>v*n);
  const b=r.map((v,n)=>n===1?1:(n*v+2*(n%2?k[(n+1)/2]:r[n/2+1]))/4);
  const a=m.map((v,n)=>n===1?1:n%2?(v+2*ko[(n+1)/2])/4:(v+m[n/2])/2);
  function chart(g,i,fold){
    const [X,Y]=axes(g,50,fold?4:5,0), seq=fold?[t,b,k]:[m,a,ko],limit=i+2;
    const colours=['teal','gold','purple'];
    seq.forEach((d,j)=>{
      const name=fold?['labelled','shapes','symmetric'][j]:['bridges','shapes','symmetric'][j];
      g.text(65+j*95,177,name,colours[j],12);
      let prev;
      for(let h=1;h<d.length-1;h++){
        const n=j===2?2*h-1:h;
        if(n>limit)break;
        const x=X(n),y=Y(d[h+1]/d[h]);
        if(prev)g.line(...prev,x,y,colours[j],j===0?2.8:1.1,j===1);
        g.circle(x,y,j===0?2.8:1.6,colours[j]);prev=[x,y];
      }
    });
    const n=Math.min(limit,seq[0].length-2);
    return 'n = '+n+'. '+(fold?'Labelled':'Meander')+' ratio '+(seq[0][n+1]/seq[0][n]).toFixed(4)+', shape ratio '+(seq[1][n+1]/seq[1][n]).toFixed(4)+'. Purple uses odd lengths two apart.';
  }
  const K=[0,1].map(parity=>{
    let xy=0,xx=0;
    for(let n=2;n<m.length;n++) if(n%2===parity){
      const x=n*Math.log(n);xy+=x*r[n]/m[n];xx+=x*x;
    }
    return xy/xx;
  });
  window.paperScenes={
    crossing:{title:'Separate, nested or crossing?',last:2,draw(i,g){
      const s=['1234','1432','1324'][i];
      stack(g,s,160,78,32);
      g.text(160,166,['Separate','Nested','Crossing'][i],i===2?'red':'teal',16);
      return ['Joins 1–2 and 3–4 occupy disjoint intervals.','The 1–2 arc surrounds the entire 3–4 arc.','The 3–4 arc has exactly one endpoint inside the 1–2 arc.'][i];
    }},
    orbit:{title:'Move a layer to the bottom',last:15,draw(i,g){
      const j=i%4,h=Math.floor(i/4),s=root[h],v=s.slice(j)+s.slice(0,j);
      stack(g,v,88,93,29,+v[0]);
      root.forEach((w,k)=>{
        const y=35+37*k;
        g.rect(174,y-13,126,26,k===h?'mint':'mist');
        g.text(237,y,w.slice(j)+w.slice(0,j),k===h?'teal':'muted',15);
      });
      return 'Orbit '+(h+1)+', turn '+j+'. '+v[0]+' is on top. The four lists at right use the same shift from each representative.';
    }},
    tree:{title:'All insertions below the top',last:3,draw(i,g){
      for(let n=2;n<=i+2;n++){
        const row=reps(n),x=30+(n-2)*81;
        row.forEach((w,j)=>{
          const y=9+(j+.5)*168/row.length;
          if(n>2){
            const parents=reps(n-1),p=parents.indexOf(w.replace(String(n),''));
            g.line(x-54,9+(p+.5)*168/parents.length,x-25,y,'line',1.4);
          }
          g.rect(x-24,y-7,48,14,w.indexOf(2)<w.indexOf(3)?'mint':'sand');
          g.text(x,y,w,'ink',11);
        });
      }
      return 'At length '+(i+2)+' there are '+reps(i+2).length+' rooted stacks. The two colours separate the relative orders of 2 and 3 once both appear.';
    }},
    symmetry:{title:'Two operations, four readings',last:7,draw(i,g){
      const s=i<4?'1243':'2143',w=images(s)[i%4];
      stack(g,s,77,83,27);stack(g,w,243,83,27);
      g.arrow(139,83,178,83);
      g.text(160,163,['Original','Reverse','Complement','Reverse and complement'][i%4]);
      return s+' gives '+w+'. This shape has '+new Set(images(s)).size+' different labelled readings.';
    }},
    shapes:{title:'Group the sixteen stacks',last:4,draw(i,g){
      const v=groups[i], members=[...new Set(images(v))];
      stack(g,v,74,83,26);
      members.forEach((s,j)=>{g.rect(176,23+j*34,101,27,'mint');g.text(226,37+j*34,s,'teal',15)});
      g.text(160,168,'Shape '+(i+1)+' of 5');
      return members.length+' labelled orders produce this '+(members.length===2?'symmetric':'asymmetric')+' shape. Together the five groups account for all sixteen stacks.';
    }},
    double:{title:'Two halves make a symmetric six',last:3,draw(i,g){
      const s=root[i],u=complement(s).slice(1),w=u+[...reverse(u)].map(v=>7-v).join('');
      stack(g,s,74,84,26,1);stack(g,w,242,84,20);
      g.arrow(132,84,183,84);
      g.line(176,84,306,84,'purple',1.4,true);
      g.text(160,168,s+'  →  '+w);
      return 'Remove the highlighted stamp and number the remaining half from the other end. Its list '+u+' fixes the other half completely.';
    }},
    oddTree:{title:'Insert two mirrored leaves',last:3,draw(i,g){
      const n=2*i+1,sy=classes(n).filter(s=>s===complement(reverse(s)));
      stack(g,sy[0],74,90,20,i+1);
      sy.forEach((w,j)=>{g.text(231,94+17*(j-(sy.length-1)/2),w,j?'ink':'teal',13)});
      g.text(74,175,'n = '+n);
      return sy.length+' symmetric shape'+(sy.length===1?'':'s')+' at length '+n+'. Each list represents one shape. The gold label is the compulsory middle leaf.';
    }},
    ends:{title:'Can each loose tip escape?',last:5,draw(i,g){
      const w=['1234','2341','3412','1243','2134','2143'][i],status=tips(w);
      stack(g,w,159,78,32,0,true);
      g.text(160,164,'Leaf 1   '+(status[0]==='o'?'out':'in')+'    ·    Leaf 4   '+(status[1]==='o'?'out':'in'));
      return w+' belongs to '+status+'. Green arrows show a route outside. A red dot marks an end behind an arc.';
    }},
    extend:{title:'Append stamp 4 and rotate',last:7,draw(i,g){
      const s=i<4?'123':'132',w=s+'4',z=w.slice(i%4)+w.slice(0,i%4);
      stack(g,s,77,83,23,3,true);stack(g,z,240,83,24,4);
      g.arrow(146,83,178,83);
      g.text(160,163,legal(z)?'Legal at every turn':'Crossed at every turn',legal(z)?'teal':'red');
      return s+' has leaf 3 '+(tip(s)?'out':'in')+'. Rotating '+w+' by '+(i%4)+' position(s) gives '+z+'.';
    }},
    loss:{title:'The fraction that can fold',last:7,draw(i,g){
      const n=i+1;let total=1;
      for(let h=1;h<=n;h++){
        total*=h;
        const y=20*h,frac=t[h]/total;
        g.text(16,y,h);
        g.rect(34,y-6,182,12,'mist');g.rect(34,y-6,182*frac,12,'teal','none',1);
        g.text(226,y,(100*frac).toFixed(2)+'%','ink',12,'start');
      }
      return 'At length '+n+', '+t[n]+' of '+total+' permutations can fold. The grey remainder contains at least one crossing.';
    }},
    endCounts:{title:'Exposed ends become less common',last:12,draw(i,g){
      const n=i+2,both=n%2?m[n]:2*m[n],one=2*(r[n+1]-both),neither=t[n]-both-one;
      let x=15;
      [both,one,neither].forEach((z,j)=>{
        const col=['teal','gold','purple'][j],w=290*z/t[n];
        g.rect(x,36,w,32,col,'none',0);x+=w;
        g.circle(26,91+j*31,6,col);
        g.text(42,91+j*31,['Both out','One out','Both in'][j],'ink',14,'start');
        g.text(291,91+j*31,z.toLocaleString('en-AU'),'ink',14,'end');
      });
      g.text(160,17,n+' stamps');
      return (100*neither/t[n]).toFixed(1)+'% have both ends trapped at this length. The middle category includes both ways to have just one tip free.';
    }},
    river:{title:'Follow the river through the bridges',last:5,draw(i,g){
      const w='1432',x=j=>50+72*w.indexOf(String(j));
      g.line(12,89,308,89,'muted',3);
      const parts=['M 12 169 Q 50 169 50 89','M 50 89 C 50 -9 266 -9 266 89','M 266 89 C 266 147 194 147 194 89','M 194 89 C 194 33 122 33 122 89','M 122 89 Q 122 169 171 169 L 304 169'];
      parts.forEach((p,j)=>g.path(p,j<i?'teal':'line',j<i?4:2));
      if(i===5)g.arrow(274,169,307,169);
      for(let j=1;j<=4;j++){g.circle(x(j),89,11,j<=i?'teal':'mist','ink',1);g.text(x(j),89,j,j<=i?'white':'ink')};
      return i===5?'Four crossings bring the river back south. Read the road from left to right to get 1432.':i?'Reached bridge '+i+'. The next bend lies '+(i%2?'above':'below')+' the road.':'Begin in the south-west. Follow the green river across the grey road.';
    }},
    directions:{title:'Which orientations survive?',last:3,draw(i,g){
      const s=['1432','1234','12543','14325'][i],arr=images(s),seen=new Set();
      arr.forEach((v,j)=>{
        const ok=s.length%2===1||j===0||j===3,y=24+j*39;
        g.text(7,y,['Start','Reverse','Rename','Both'][j],'ink',13,'start');
        g.rect(83,y-14,104,28,ok?'mint':'mist');
        g.text(135,y,v,ok?'teal':'muted',15);
        g.text(202,y,ok?(seen.has(v)?'Same list':'Valid'):'Wrong way',ok?'teal':'red',13,'start');
        if(ok)seen.add(v);
      });
      return 'This '+(s.length%2?'odd':'even')+' shape has '+seen.size+' admissible bridge list'+(seen.size===1?'':'s')+'.';
    }},
    deleteRoot:{title:'Remove the auxiliary top stamp',last:2,draw(i,g){
      const s=['12345','12543','14325'][i],w=[...s.slice(1)].map(v=>v-1).join('');
      stack(g,s,75,84,24,1);stack(g,w,240,84,23,0,true);
      g.arrow(136,84,175,84);g.text(160,167,s+'  →  '+w);
      return 'Delete the gold 1 and lower the remaining labels by one. Both free tips can reach the outside.';
    }},
    rates:{title:'Figure 8 · ratios of successive counts',last:47,poster:47,draw(i,g){return chart(g,i,true)}},
    zigzag:{title:'Figure 9 · the two parity branches',last:40,poster:40,draw(i,g){return chart(g,i,false)}},
    fit:{title:'Figure 10 · fit the two parities',last:41,poster:41,draw(i,g){
      const [X,Y]=axes(g,45,14),n=i+2;
      for(let j=0;j<2;j++){
        const c=j?'teal':'gold';
        g.text(86+144*j,176,j?'Odd':'Even',c);
        let last;
        for(let h=1;h<=43;h++){
          const x=X(h),y=Y(K[j]*h*Math.log(h));
          if(last)g.line(...last,x,y,c,1.2);
          last=[x,y];
          if(h%2===j&&h<=n)g.circle(x,Y(r[h]/m[h]),h===n?4:2.1,c);
        }
      }
      return 'n = '+n+'. Measured ratio '+(r[n]/m[n]).toFixed(3)+'. Fitted ratio '+(K[n%2]*n*Math.log(n)).toFixed(3)+'. The curves use separate least-squares multipliers.';
    }}
  };
})();
