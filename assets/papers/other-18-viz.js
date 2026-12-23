(() => {
'use strict';
const bit=(g,x,y,b,w=24,on=false)=>{
  g.rect(x-w/2,y-15,w,30,b==='1'?'teal':b==='0'?'sand':'mist',on?'red':'none');
  g.text(x,y,b,b==='1'?'white':'ink',14);
  if(on)g.line(x-w/2,y+18,x+w/2,y+18,'red',3);
};
const word=(g,s,y,w=26,hi=[])=>[...s].forEach((b,j)=>bit(g,160+(j-(s.length-1)/2)*(w+3),y,b,w,hi.includes(j)));
const reverse=s=>[...s].reverse().join('');
const swap=s=>[...s].map(x=>1-Number(x)).join('');
const forms=s=>[s,reverse(s),swap(s),swap(reverse(s))];
const rep=s=>forms(s).sort()[0];
const ways=(s,side)=>['0','1'].map(b=>rep(side?b+s:s+b));
const safeCounts=[[2,4,6,10,14,20,16,6,0],[2,4,8,14,26,48,78,132,230,356,548,842,1078,1344,1764,1744,1850,1948,1708,1442,1342,1032,702,524,316,168,136,136,144,152,160,168,176,28,0]];
const gluePatterns=Array.from({length:2048},(_,j)=>j.toString(2).padStart(11,'0'));
window.paperScenes={
  spacing:{title:'Start at 2, vary the gap',last:2,draw(i,g){
    const d=i+1;
    for(let j=1;j<=17;j++){
      const x=16+(j-1)*18,selected=j>=2&&(j-2)%d===0&&j<=2+5*d;
      if(selected&&j>2)g.line(x-18*d,71,x,71,'teal',2);
      g.circle(x,71,selected?7:4,selected?'teal':'line');
      g.text(x,96,j,'ink',11);
    }
    g.text(160,26,'Gap   '+d,'ink',16);
    g.text(160,140,'Last place   2 + 5 × '+d+' = '+(2+5*d),'ink',15);
    return 'Check the six positions '+Array.from({length:6},(_,j)=>2+j*d).join(', ')+'. Intermediate places do not affect this test.';
  }},
  orbit:{title:'One pattern, four views',last:3,draw(i,g){
    const s=forms('1011')[i];
    g.text(160,22,['Original','Reverse','Swap','Reverse and swap'][i],'ink',15);
    word(g,s,61,40);
    g.text(160,108,'Smallest representative','muted');
    word(g,rep(s),145,40);
    return 'This form has binary value '+parseInt(s,2)+'. The minimum over the four views is always 2, written 0010.';
  }},
  counts:{title:'Count every safe binary string',last:5,draw(i,g){
    const k=i<3?0:1,vals=safeCounts[k],max=Math.max(...vals),j=[2,5,8,17,26,32][i];
    const x=a=>22+(a+1)/vals.length*276,y=v=>139-93*v/max;
    g.text(160,20,(k+3)+' terms   ·   length '+(j+1)+'   ·   '+vals[j]+' safe','ink',14);
    g.line(22,139,298,139);g.line(22,139,22,42);
    vals.slice(1).forEach((v,a)=>g.line(x(a),y(vals[a]),x(a+1),y(v),'teal',2));
    g.circle(x(j),y(vals[j]),5,'gold');g.text(22,161,'0%');g.text(160,161,'Length / threshold','muted',12);g.text(285,161,'100%');
    return ['At length three, 000 and 111 are excluded. Six strings survive.','At six positions there are 20 safe strings. This is the peak at two thirds of the way to nine.','By length nine no safe string remains.','For four terms the peak is at length 18, only about 51% of the way to 35.','After the peak only 136 colourings survive at length 27.','The total grows again to 176 at length 33 before falling to 28, then zero. Each plot is scaled to its own peak.'][i];
  }},
  pipeline:{title:'From short seeds to the final test',last:4,draw(i,g){
    const r=[['28–29 positions','2,537,546 seeds'],['240 positions','111 seeds survive'],['326 positions','648,005 fillings'],['1,131 positions','3,552 rows'],['1,132 positions','0 rows']];
    r.forEach(([label,n],j)=>{g.rect(7,j*36+3,306,33,i===j?'teal':'mist');g.text(16,j*36+20,label,j===i?'white':'ink',13,'start');g.text(302,j*36+20,j<=i?n:'…',j===i?'white':'ink',13,'end')});
    return ['Each short seed leads to one extension job.','One seed can have more than one successful filling.','52 original seeds account for all the fillings here.','Shift, extend and remove duplicate completed rows.','Every one of the final rows fails with either choice of next bit.'][i];
  }},
  tree:{title:'Which side changes the tree?',last:3,draw(i,g){
    const s=['000','001','010'], left=[i>=2,i%2===1,i>=2], out=new Set();
    s.forEach((v,j)=>{
      const x=55+j*105;
      g.rect(x-44,8,88,32,j===1?'mint':'mist');g.text(x,24,left[j]?'x'+v:v+'x','ink',15);
      ways(v,left[j]).forEach((t,k)=>{const a=x+(k?24:-24);g.line(x,40,a,66);g.text(a,79,t,j===1?'teal':'ink',13);out.add(t)});
    });
    g.text(160,121,'Distinct children','muted');
    g.text(160,151,[...out].sort().join('   '),'ink',15);
    return 'Expanding 001 on the '+(left[1]?'left gives 0110':'right gives 0011')+' in the final set. Switching the ends of 000 and 010 changes no class.';
  }},
  palindrome:{title:'Watch two branches merge',last:3,draw(i,g){
    const s=i<2?'010':'0011';
    g.text(160,20,'x'+s+'x','ink',17);
    const words=['0'+s+'0','1'+s+'1','0'+s+'1','1'+s+'0'], minimal=words.map(rep);
    words.forEach((v,j)=>{
      const hit=minimal.filter(t=>t===minimal[j]).length>1;
      g.rect(26,42+34*j,268,30,hit&&i%2?'mint':'mist');
      g.text(86,57+34*j,v,'ink',14);g.arrow(128,57+34*j,181,57+34*j,'muted');
      g.text(234,57+34*j,i%2?minimal[j]:'?',hit?'teal':'ink',14);
    });
    return i%2?'The highlighted branches give the same representative. From four fillings only three distinct classes remain.':'Start with a '+(i<2?'positive':'negative')+' palindrome. Fill the two ends independently, then reduce each result by symmetry.';
  }},
  forcing:{title:'Only one choice can work',last:3,draw(i,g){
    const s=['111?1?','1111?1','111111','111101'][i];
    word(g,s,60,32,i>=1?[4]:[]);
    g.text(160,117,['Two open places','One forced place','Contradiction','Six-term test passed'][i],i===2?'red':'teal',16);
    return ['Either remaining blank could still save this row.','Five ones forbid a one at the fifth place.','A one there completes the progression. Reject this branch.','Put a zero in place five, then test any other progressions it belongs to.'][i];
  }},
  choice:{title:'Find the next unassigned position',last:4,draw(i,g){
    const s=[...'?????????'],order=[4,3,5,2,6,1,7,0,8];
    order.slice(0,i).forEach((j,k)=>s[j]=String(k%2));const q=order[i];
    word(g,s.join(''),51,26,[q]);word(g,s.map((_,j)=>j===q?'1':'0').join(''),127,26);
    g.text(160,17,'Partial colouring','muted');g.text(160,96,'Selection mask','muted');
    return 'The next decision is at position '+(q+1)+'. Only that location is set in the mask. This example breaks ties to the left.';
  }},
  control:{title:'Inside a search cycle',last:5,draw(i,g){
    const labels=['Colour registers','Conflict?','Forced?','Choice','Logic','Saved branch'];
    const xs=[160,55,160,265,160,160],ys=[17,70,70,70,122,169];
    [1,2,3].forEach(j=>{g.line(160,32,xs[j],55);g.line(xs[j],85,160,107)});
    g.line(160,137,160,154);g.path('M102 123 H7 V17 H86','teal',1.5);
    labels.forEach((s,j)=>{const active=[[0],[1,2,3],[2,4],[3,4,5],[1,4],[5,0]][i].includes(j),w=j===0||j===5?150:94;g.rect(xs[j]-w/2,ys[j]-14,w,28,active?'teal':'mist');g.text(xs[j],ys[j],s,active?'white':'ink',13)});
    return ['Load both colour vectors.','Three checks run in parallel. The controller gives conflicts highest priority.','A forced bit updates the registers and triggers fresh checks.','If no inference applies, the controller tries one colour and saves the other.','A later contradiction asks for a backtrack.','Restore the saved alternative and check it. With none left the search is exhausted.'][i];
  }},
  blocks:{title:'Build all 1,131 positions',last:3,draw(i,g){
    const b='01111001000001011110111001111101101110100011101001010011';
    [b+swap(reverse(b)),swap(b)+reverse(b)].forEach((s,j)=>{
      if(j===1&&i<2)return;
      g.text(16,20+54*j,['A₁','A₂'][j],'ink',13);
      [...s].forEach((c,k)=>{if(k<56||i>0)g.rect(32+k*2.45,10+j*54,2.2,22,c==='1'?'teal':'sand','none',0)});
      g.text(103,45+j*54,j?'Swap':'B','muted',12);if(i)g.text(238,45+j*54,j?'Reverse':'Reverse + swap','muted',12);
    });
    if(i===3){for(let j=0;j<=10;j++){g.circle(14+29*j,143,3,'gold');if(j<10){g.rect(18+j*29,130,21,26,j%2?'purple':'teal');g.text(28+j*29,143,j%2?'2':'1','white',12)}}}
    return ['The 56 bits of B. Green represents one, cream represents zero.','Append B reversed and colour-swapped to make A₁.','Exchange colours throughout to make A₂.','At a smaller scale alternate ten blocks. The eleven gold dots are the free bits.'][i];
  }},
  joins:{title:'Filter all eleven-bit assignments',last:6,draw(i,g){
    let rows=gluePatterns;
    for(let z=0;z<=i;z++){
      const ids=Array.from({length:6},(_,k)=>z===6?2*k:z+k);
      rows=rows.filter(s=>ids.some(j=>s[j]!==s[ids[0]]));
    }
    g.text(160,25,'Test '+(i+1)+' of 7','muted');
    word(g,'???????????',72,22,Array.from({length:6},(_,k)=>i===6?2*k:i+k));
    g.text(160,136,rows.length.toLocaleString('en-AU')+' assignments left','teal',17);
    return (i<6?'Reject assignments constant on these six successive joins.':'Finally reject assignments constant on the odd-numbered joins.')+' Start from all 2,048 assignments and apply the tests in order.';
  }}
};
})();
