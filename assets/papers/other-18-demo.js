'use strict';
window.paperExample = function(box){
  const B='01111001000001011110111001111101101110100011101001010011';
  const flip=s=>Array.from(s,c=>c==='1'?'0':'1').join('');
  const R=Array.from(B).reverse().join('');
  const blocks=[B+flip(R),flip(B)+R];
  let glue='00000100001', tail='', swap=false;
  function make(tag,parent,txt,cls){
    const e=document.createElement(tag);
    if(cls)e.className=cls;
    e.textContent=txt;
    parent.appendChild(e);
    return e;
  }
  function button(p,text,fn){
    const b=make('button',p,text);
    b.type='button';
    b.addEventListener('click',()=>{fn();paint()});
    return b;
  }
  make('p',box,'Change the 11 adjustable bits. Each gap between buttons represents 112 fixed bits.','demo-note');
  const row=make('div',box,'','demo-row');
  const cells=Array.from({length:11},(_,i)=>button(row,'0',()=>{
    glue=glue.slice(0,i)+flip(glue[i])+glue.slice(i+1);
  }));
  make('p',box,'What goes at position 1,132?','demo-note');
  const choices=make('div',box,'','demo-row');
  const opt=['','0','1'].map(b=>button(choices,b?'Add '+b:'Leave blank',()=>{tail=b}));
  const out=make('output',box,'');
  out.setAttribute('aria-live','polite');
  out.style.display='block';
  out.style.padding='10px 0';
  const tools=make('div',box,'','demo-row');
  button(tools,'Swap colours',()=>{swap=!swap;glue=flip(glue);tail=flip(tail)});
  button(tools,'Reset',()=>{glue='00000100001';tail='';swap=false});
  function paint(){
    let s='';
    cells.forEach((b,i)=>{
      b.textContent=glue[i];
      b.setAttribute('aria-label','Position '+(113*i+1)+', bit '+glue[i]+'. Toggle');
      b.style.background=glue[i]==='1'?'#135c57':'#ffe9ad';
      b.style.color=glue[i]==='1'?'#fff':'#142b41';
      s+=glue[i]+(i<10?blocks[(i+Number(swap))%2]:'');
    });
    s+=tail;
    opt.forEach((b,i)=>{const on=['','0','1'][i]===tail;
      b.setAttribute('aria-pressed',String(on));
      b.style.boxShadow=on?'inset 0 -3px #ba7d13':'none';
    });
    let count=0,hits=0,first=-1,gap=0;
    for(let d=1;5*d<s.length;d++)for(let i=0;i+5*d<s.length;i++){
      count++;
      let j=1;
      while(j<6&&s[i+j*d]===s[i])j++;
      if(j===6){if(!hits){first=i;gap=d}hits++}
    }
    out.textContent=s.length.toLocaleString('en-AU')+' positions · '+count.toLocaleString('en-AU')+' progressions checked. ';
    if(!hits)out.textContent+='All clear. Try adding either colour.';
    else {
      const a=Array.from({length:6},(_,j)=>first+1+j*gap);
      out.textContent+=hits+(hits===1?' conflict. ':' conflicts. ')+a.join(', ')+' all have bit '+s[first]+', with gap '+gap+'.';
    }
  }
  paint();
};
