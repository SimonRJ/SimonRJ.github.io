'use strict';
(() => {
  // Independent encoding of the gaps measured between the 720 valid starts in §3.
  // A digit counts unit shifts preceding a two-place move. F means five units and a three.
  const groups='555355551F5555F5555F5555332215555335555125555252553325555251555355551335555115551251355551153553555512555521553553253555513555511555532153555515';
  let witness='123456';
  const shift=k=>{witness+=witness.slice(-6).slice(0,k).split('').reverse().join('')};
  for(const group of groups){
    for(let j=0;j<(group==='F'?5:+group);j++) shift(1);
    shift(group==='F'?3:2);
  }
  shift(1);
  const seen=new Set(), scan=[];
  for(let i=0;i<=witness.length-6;i++) {
    const w=witness.slice(i,i+6),ok=new Set(w).size===6;
    if(ok) seen.add(w);
    scan.push({w,ok,total:seen.size});
  }
  function row(g,s,y,start=0,n=0,w=30,ink='teal'){
    [...s].forEach((d,k)=>{
      const x=160+(k-s.length/2)*w,active=k>=start && k<start+n;
      g.rect(x+1,y-16,w-2,32,active?ink:'mist');
      g.text(x+w/2,y,d,active?'white':'ink',17);
    });
  }
  const sum=[0,1,3,9,33,153,873,5913], tiny='123121321';
  const palindrome=['','1'];
  for(let n=2;n<=5;n++){
    const src=palindrome[n-1],included=new Set();
    let target='';
    for(let k=0;k<=src.length-(n-1);k++){
      const s=src.slice(k,k+n-1);
      if(new Set(s).size!==n-1||included.has(s)) continue;
      included.add(s);
      let overlap=s.length;
      while(overlap&&!target.endsWith(s.slice(0,overlap))) overlap--;
      target+=s.slice(overlap)+n+s;
    }
    palindrome.push(target);
  }
  window.paperScenes={
    windows:{title:'Slide a window three places wide',last:6,draw(i,g){
      row(g,tiny,38,i,3);
      const list=['123','132','213','231','312','321'];
      let valid=0;
      list.forEach((s,j)=>{
        const x=40+j%3*85,y=92+Math.floor(j/3)*38;
        const found=tiny.indexOf(s)<=i;
        if(found) valid++;
        g.rect(x,y-15,70,30,found?'mint':'mist',tiny.indexOf(s)===i?'teal':'none');
        g.text(x+35,y,s,found?'teal':'muted',16);
      });
      g.text(160,170,valid+' of 6 found');
      const w=tiny.slice(i,i+3);
      return new Set(w).size===3?'At start '+(i+1)+', '+w+' is a new order.':'121 has two ones. Slide again to find the next order.';
    }},
    growth:{title:'Add one factorial at a time',last:6,draw(i,g){
      const n=i+1;
      for(let j=1;j<=7;j++){
        const y=20*j;
        g.text(28,y,j,'muted');
        if(j>n) continue;
        const w=17+Math.log(sum[j])*21;
        g.rect(50,y-7,w,14,j===n?'teal':'mint');
        g.text(60+w,y,sum[j],'ink',12,'start');
      }
      g.text(160,168,n<6?'F = '+sum[n]:'New length at most '+(sum[n]-1),n<6?'ink':'teal',15);
      return 'Add '+n+'! = '+(sum[n]-sum[n-1])+' to '+sum[n-1]+'. Bar widths use a log scale.'+(n>=6?' The counterexample saves one symbol.':'');
    }},
    rotate:{title:'Each block gives three rotations',last:5,draw(i,g){
      const group=i<3?'12312':'21321';
      row(g,group,39,i%3,3,39);
      const newOrder=group.slice(i%3,i%3+3);
      g.text(160,78,'Window '+newOrder,'teal',16);
      row(g,tiny,122,[0,1,2,4,5,6][i],3);
      g.text(160,163,'Merged word');
      return 'The old order '+group.slice(0,2)+' generates '+newOrder+'. The two blocks share the 2 in position five.';
    }},
    growWord:{title:'Build the five palindromes',last:4,draw(i,g){
      const word=palindrome[i+1];
      const rows=word.match(/.{1,22}/g);
      g.text(160,15,'n = '+(i+1)+'   ·   '+word.length+' digits');
      rows.forEach((s,r)=>[...s].forEach((digit,c)=>g.text(160+(c-(s.length-1)/2)*13,94+(r-(rows.length-1)/2)*19,digit,+digit===i+1?'teal':'ink',15)));
      g.text(160,174,'Newest digit in green','teal');
      return 'The generator inserts '+(i+1)+' at '+Array.from(word).filter(ch=>+ch===i+1).length+' position(s). Read the rows as one word.';
    }},
    prices:{title:'Find the longest overlap',last:4,draw(i,g){
      const back=i>1,k=back?i-2:i,s=back?'231':'123',t=back?'123':'231',ok=s.slice(k)===t.slice(0,3-k);
      [s,t].forEach((w,r)=>[...w].forEach((ch,c)=>{
        const pos=c+r*k,shared=pos>=k&&pos<3;
        const x=54+pos*42,y=37+r*46;
        g.rect(x,y-19,39,38,shared?ok?'teal':'red':'mist');
        g.text(x+19.5,y,ch,shared?'white':'ink',19);
      }));
      g.text(160,126,s+' → '+t+'   ·   shift '+k);
      g.text(160,160,ok?s+t.slice(3-k):'Overlap disagrees',ok?'teal':'red',16);
      return ok?'Match. Append '+t.slice(3-k)+' for a price of '+k+'.':'The digits above one another must agree. Try moving the lower row one step right.';
    }},
    circuit:{title:'Turn a path into a tour',last:6,draw(i,g){
      const route=['123','231','312','213','132','321'], pts=[[64,33],[160,33],[256,33],[256,149],[160,149],[64,149]],cost=[1,1,2,1,1,0];
      let bill=0;
      for(let j=0;j<i;j++){
        const [x,y]=pts[j],[a,b]=pts[(j+1)%6],dx=Math.sign(a-x)*25,dy=Math.sign(b-y)*16,colour=j===5?'gold':'teal';
        g.arrow(x+dx,y+dy,a-dx,b-dy,colour);
        g.text((x+a)/2+(dy?17:0),(y+b)/2-(dx?15:0),cost[j],colour);
        bill+=cost[j];
      }
      pts.forEach(([x,y],j)=>{g.rect(x-23,y-14,46,28,j<=i?'mint':'mist');g.text(x,y,route[j])});
      g.text(160,91,'Price '+bill,'ink',17);
      return i===6?'The orange trip home is free. Cut here to recover the path.':'First window costs three. The path has added '+bill+' more digits.';
    }},
    certificate:{title:'Check the actual 872-digit witness',last:29,poster:29,draw(i,g){
      const end=Math.min(866,i*30), rowData=scan[end];
      scan.forEach((s,j)=>g.rect(9+(j%51)*5.93,8+Math.floor(j/51)*5.35,4.85,4.5,j>end?'mist':s.ok?'teal':'gold','none',0.5));
      row(g,rowData.w,126,0,6,34,rowData.ok?'teal':'gold');
      g.text(160,165,rowData.total+' distinct orders   ·   '+(end+1)+' starts');
      return i===29?'All 720 orders found in '+witness.length+' digits. The 147 orange starts have repeated digits.':'Each square tests a six-digit window. Read across each row. The last one begins at position '+(end+1)+'.';
    }},
    jumps:{title:'Why some windows cost three',last:2,draw(i,g){
      const pos=[0,5,62][i],k=i+1;
      row(g,witness.slice(pos,pos+6),32,0,k,34,'gold');
      row(g,witness.slice(pos+k,pos+k+6),90,6-k,k,34,'gold');
      row(g,witness.slice(pos,pos+6+k),152,6,k,31,'gold');
      return 'At position '+(pos+1)+', remove the first '+k+' digit(s) and append them in reverse order. The bottom row shows the resulting overlap.';
    }}
  };
})();
