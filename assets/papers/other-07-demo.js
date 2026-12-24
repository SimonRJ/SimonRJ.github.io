'use strict';
window.paperExample = function(box){
  box.innerHTML='<p>Choose cells with no shared row, column or symbol. Tap a selected cell to remove it.</p><div role="group" aria-label="Addition table modulo four" style="display:grid;grid-template-columns:1.6em repeat(4,1fr);gap:4px;align-items:center;text-align:center;margin:12px 0"></div><div class="demo-row"><button type="button">Show three</button><button type="button">Clear</button></div><output aria-live="polite" style="display:block;margin-top:10px"></output>';
  const grid=box.querySelector('[role=group]'),out=box.querySelector('output'),[show,clear]=box.querySelectorAll('button');
  const cells=[],chosen=new Set();
  const label=t=>{const a=document.createElement('strong');a.textContent=t;grid.append(a)};
  label('+');for(let c=0;c<4;c++)label(c);
  function reasons(i){
    const examples=[...chosen],same=f=>examples.some(j=>f(i)===f(j));
    return [same(j=>Math.floor(j/4))?'row':'',same(j=>j%4)?'column':'',same(symbol)?'symbol':''].filter(Boolean);
  }
  function symbol(i){return (Math.floor(i/4)+i%4)%4}
  function draw(msg=''){
    cells.forEach((b,i)=>{
      const on=chosen.has(i),blocked=!on&&reasons(i).length;
      b.setAttribute('aria-pressed',String(on));
      b.style.cssText='position:relative;padding:4px 0;min-height:40px;font-weight:700;border-radius:6px;border:1px solid #c8d7d6;background:'+(on?'#006658':blocked?'#ededeb':'#fff2cb')+';color:'+(on?'white':blocked?'#5d6775':'#182c44');
      b.textContent=(on?'✓ ':'')+symbol(i);
    });
    if(!msg&&chosen.size===3){
      const a=[...chosen],missing=f=>[0,1,2,3].find(k=>!a.some(i=>f(i)===k));
      const r=missing(i=>Math.floor(i/4)),c=missing(i=>i%4);
      msg='Row '+r+' and column '+c+' meet at '+(r+c)%4+'. The missing symbol is '+missing(symbol)+'.';
    }
    out.textContent=chosen.size+' chosen. '+(msg||'Gold cells are available.');
  }
  for(let i=0;i<16;i++){
    const r=Math.floor(i/4),c=i%4;
    if(!c)label(r);
    const b=document.createElement('button');b.type='button';
    b.setAttribute('aria-label','Row '+r+', column '+c+', symbol '+symbol(i));
    b.onclick=()=>{
      if(!chosen.delete(i)){
        const why=reasons(i);
        if(why.length){draw('That would repeat a '+why.join(' and a ')+'.');return}
        chosen.add(i);
      }
      draw();
    };
    grid.append(b);cells.push(b);
  }
  show.onclick=()=>{chosen.clear();[0,5,11].forEach(i=>chosen.add(i));draw()};
  clear.onclick=()=>{chosen.clear();draw()};
  draw();
};
