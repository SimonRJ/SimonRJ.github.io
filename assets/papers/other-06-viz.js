'use strict';
(() => {
  const patterns=[
    '12 21','11 12 21','12 13 21','13 22 31','11 13 21 22','13 14 21 22',
    '12 13 21 31','11 13 22 31','13 14 22 31','14 23 32 41','12 13 21 22 31',
    '13 14 21 22 31','12 14 22 23 31','13 14 22 31 41','11 14 23 32 41',
    '12 13 21 23 31 32','12 14 21 23 31 32','12 14 22 23 31 41',
    '12 14 21 23 32 41','13 14 21 23 32 41','13 14 22 23 31 32 41',
    '13 14 22 24 32 33 41','13 14 22 24 31 33 41 42'
  ].map(s=>s.split(' '));
  const fact=n=>n<=1?1:n*fact(n-1);
  const choose=(n,k)=>fact(n)/(fact(k)*fact(n-k));
  function grid(g,n,cell,x=9,y=17,w=150) {
    const h=w/n;
    for(let i=0;i<n;i++) for(let j=0;j<n;j++){
      const [value,fill='mist',ink='ink']=cell(i,j);
      g.rect(x+j*h+1,y+i*h+1,h-2,h-2,fill,'none',Math.min(4,h/5));
      if(value!=='')g.text(x+j*h+h/2,y+i*h+h/2,value,ink,Math.min(h*.5,16));
    }
  }
  const info=(g,lines)=>lines.forEach((t,i)=>g.text(241,92+26*(i-(lines.length-1)/2),t,i===0?'teal':'ink',i===0?15:13));
  window.paperScenes={
    pairings:{title:'Six ways to pair three rows',last:5,draw(i,g){
      const patterns=['123','132','213','231','312','321'],p=patterns[i];
      grid(g,3,(r,c)=>['⅓',+p[r]===c+1?'teal':'mist',+p[r]===c+1?'white':'muted']);
      info(g,['Pairing '+(i+1),p.split('').join(' · '),'⅓ × ⅓ × ⅓','Total '+(i+1)+'/27']);
      return 'The highlighted columns are '+p.split('').join(', ')+' in row order. '+(i===5?'All six products add to 6/27.':'Each product adds 1/27.');
    }},
    transfer:{title:'Can a zero receive mass?',last:10,draw(i,g){
      const a=i/10,b=1-a,score=1+a-a*a;
      grid(g,2,(r,c)=>[([a,b,1,0][r*2+c]).toFixed(1),r?'mist':c?'sand':'mint'],9,41,112);
      g.arrow(93,32,36,32);
      const x=j=>155+14*j,y=j=>146-370*(j/10-j*j/100);
      g.line(151,146,299,146);g.line(155,148,155,38);
      for(let j=0;j<10;j++)g.line(x(j),y(j),x(j+1),y(j+1),'teal',2.5);
      g.circle(x(i),y(i),5,'gold','ink');g.text(226,21,'Score '+score.toFixed(2),'ink',15);
      g.text(225,167,'Amount moved','muted');
      return 'Transfer '+a.toFixed(1)+' from the top right to the top left. '+(i<5?'The next small transfer raises the score.':i===5?'Here the slope is zero. The other two cells remain fixed.':'Further transfers now lower the score.');
    }},
    zeros:{title:'Trace zero entries as edges',last:3,draw(i,g){
      const z=[['11'],['11','13'],['11','13','14'],['11','13','14','21']][i];
      grid(g,4,(r,c)=>{const q=''+(r+1)+(c+1),hit=z.includes(q),pair=i===3&&['13','21'].includes(q);return [hit?'0':'',pair?'teal':hit?'sand':'mist',pair?'white':'ink']});
      const y=k=>14+32*k;
      for(const a of z)g.line(205,y(+a[0]),281,y(+a[1]),i===3&&['13','21'].includes(a)?'teal':'gold',3);
      for(let j=1;j<=4;j++)for(const x of [205,281]){g.circle(x,y(j),11,'ink');g.text(x,y(j),j,'white',12);}
      g.text(205,17,'Rows');g.text(281,17,'Columns');
      return ['One zero gives a single edge.','Both missing cells touch row 1.','Every edge still touches row 1. The zeros form a rectangle of height one.','The new edge from row 2 misses the edge from row 1 to column 3. The two green zeros are independent.'][i];
    }},
    block:{title:'Seven parameters survive averaging',last:5,draw(i,g){
      const m=i+2,n=m+2;
      grid(g,n,(r,c)=>{const a=['0ab','c0d','efg'][Math.min(2,r)][Math.min(2,c)];
        return [a,a==='0'?'ink':a==='g'?'mint':r<2&&c<2?'sand':'mist',a==='0'?'white':'ink'];},7,12,164);
      info(g,['Order '+n,m+' repeated rows',m+' repeated cols',m*m+' copies of g']);
      return 'Adding ordinary rows and columns changes multiplicities. The total mass is a + c + '+m+'(b + d + e + f) + '+m*m+'g.';
    }},
    walk:{title:'One transition in the row chain',last:5,draw(i,g){
      const A=[[2,1,1],[1,3,0],[1,0,3]],j=Math.floor(i/2),k=[1,0,0,1,0,2][i];
      for(let v=0;v<3;v++)g.text(53+106*v,16,['Row','Column','New row'][v],'muted');
      const y=r=>47+53*r;
      for(let r=0;r<3;r++)for(let c=0;c<3;c++)if(A[r][c]){
        g.line(53,y(r),159,y(c),r===0&&c===j?'teal':'line',A[r][c]*1.8);
        g.line(159,y(c),265,y(r),c===j&&r===k?'gold':'line',A[r][c]*1.8);
      }
      for(let v=0;v<3;v++)for(let k0=0;k0<3;k0++){
        const active=[0,j,k][v]===k0,x=53+106*v;g.circle(x,y(k0),15,active?'ink':'mist');g.text(x,y(k0),k0+1,active?'white':'muted');
      }
      return 'One possible path through column '+(j+1)+'. Its probability is '+A[0][j]+'/4 × '+A[k][j]+'/4 = '+(A[0][j]*A[k][j])+'/16. Reversing the path gives the same product here.';
    }},
    cut:{title:'Where does mass leak?',last:5,draw(i,g){
      const p=i/20;
      grid(g,4,(r,c)=>{const cross=(r<2)!==(c<2),v=cross?p:1-p;return [v.toFixed(2).replace(/^0/,''),cross?'sand':'mint'];},3,12,160);
      g.line(83,10,83,174,'ink');g.line(3,92,163,92,'ink');
      info(g,['Top two rows','q₁ = '+(1-p).toFixed(2),'q₃ = '+p.toFixed(2),'E = '+(8*p).toFixed(2),'2Q = '+(16*p*(1-p)).toFixed(2)]);
      return 'Each column totals 2. The eight amber cells contain all the leakage. Their mass '+(p===0?'is zero.':'is below twice the flow Q.');
    }},
    face:{title:'Count the three assignment types',last:2,draw(i,g){
      const choices=[[1,0,2,3,4],[1,2,0,3,4],[2,3,0,1,4]],p=choices[i];
      grid(g,5,(r,c)=>{const a=r<2&&c<2?r===c?'0':'a':r<2||c<2?'b':'c';return [a,p[r]===c?'teal':a==='0'?'ink':r<2||c<2?'sand':'mist',p[r]===c||a==='0'?'white':'ink']});
      info(g,['Order five',['Two corners','One corner','No corners'][i],['a²c³','ab²c²','b⁴c'][i],[6,36,36][i]+' assignments']);
      return ['Pair both special rows across the corner. The other three rows can be paired in 3! ways.','Choose a corner, one ordinary row and one ordinary column, then pair two remaining rows.','Choose two distinct ordinary columns in order, then two ordinary rows in order. The last pair is forced.'][i];
    }},
    odd:{title:'Move the two strip imbalances',last:8,draw(i,g){
      const e=(i-4)/5,z=.6;
      [['b',1+e],['d',1-e],['e',1+z],['f',1-z]].forEach(([k,v],r)=>{
        const y=16+34*r;g.text(17,y+11,k);g.rect(35,y,220,22,'mist');g.rect(35,y,110*v,22,r<2?'teal':'gold');g.text(283,y+11,v.toFixed(1));});
      g.line(145,9,145,143,'ink',1.4,true);g.text(160,164,'η = '+e.toFixed(1)+'     ζ = 0.6     ηζ = '+(e*z).toFixed(2),'ink',14);
      return 'Take y = w = 1 in relative units. Each pair sums to two. '+(e<=0?'The nonpositive product forces a positive derivative sum.':'The positive product needs a separate bound.');
    }},
    growth:{title:'Two coefficients give a lower bound',last:7,draw(i,g){
      const f=m=>2*m**(m-2)/fact(m-2);
      for(let j=0;j<=7;j++){
        const w=26,x=16+36*j,h=22*Math.log(f(3+j)/4);
        g.rect(x,147-h,w,h,j===i?'teal':'mist');g.text(x+13,165,3+j,'muted');
      }
      g.text(15,18,'m = '+(3+i),'ink',14,'start');g.text(15,39,'Bound '+f(3+i).toFixed(2),'teal',14,'start');
      return 'The term 2mᵐ⁻²/(m−2)! starts at 6. Bar heights use a logarithmic scale measured from 4 to show the rapid growth.';
    }},
    masks:{title:'All 23 masks in Table D.2',last:22,draw(i,g){
      const set=patterns[i];
      grid(g,4,(r,c)=>set.includes(String(10*(r+1)+c+1))?['0','ink','white']:['','mint']);
      info(g,['Type '+(i+1),set.length+' zeros',set.slice(0,4).join('  '),set.slice(4).join('  ')]);
      return 'Dark cells are the prescribed zeros. Each code gives its row first and column second. All green cells must be positive.';
    }},
    bernstein:{title:'Which coefficients carry weight?',last:10,draw(i,g){
      const u=i/10,v=.7*u;
      let sum=0;
      for(let r=0;r<=10;r++)for(let s=0;s<=6;s++){
        const b=choose(10,r)*u**r*(1-u)**(10-r)*choose(6,s)*v**s*(1-v)**(6-s);
        sum+=b;
        const x=18+r*20,y=32+s*20;
        g.rect(x-9,y-9,18,18,!r&&!s?'sand':'mist');g.circle(x,y,8*Math.sqrt(Math.min(1,b*8)),!r&&!s?'gold':'teal');
      }
      for(let j=0;j<=10;j+=2)g.text(18+j*20,12,'r'+j,'muted',11);
      for(let j=0;j<=6;j++)g.text(243,32+j*20,'s'+j,'muted',11);
      g.text(285,48,'u='+u.toFixed(1));g.text(285,80,'v='+v.toFixed(2));
      return 'Weight sum '+sum.toFixed(2)+'. '+(i?'Green circles show how the weight moves to positive coefficients. Sizes are capped for clarity.':'At the origin only the zero coefficient in the amber cell has weight.');
    }}
  };
})();
