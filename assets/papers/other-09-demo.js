'use strict';
window.paperExample = function(box){
  const orders=['123','132','213','231','312','321'];
  let path=['123'];
  box.innerHTML='<p>Start at 123. Choose the next order. The price beside it counts new digits.</p><div class="demo-row" role="group" aria-label="Choices of next permutation"></div><p class="demo-note" style="overflow-wrap:anywhere"></p><div style="display:flex;flex-wrap:wrap;gap:3px;margin:8px 0" aria-hidden="true"></div><output style="display:block;margin:10px 0" aria-live="polite"></output><div class="demo-row"><button type="button">Undo</button><button type="button">Reset</button><button type="button">Check all 120</button></div>';
  const menu=box.querySelector('[role=group]'),route=box.querySelector('.demo-note'),line=box.querySelector('[aria-hidden]'),out=box.querySelector('output');
  const [undo,reset,solve]=box.querySelectorAll('button');
  function tail(s,t){
    let b=3;
    while(b && s.slice(-b)!==t.slice(0,b))b--;
    return t.slice(b);
  }
  function word(p){return p.map((t,i)=>i?tail(p[i-1],t):t).join('')}
  const options=orders.slice(1).map(t=>{
    const b=document.createElement('button');b.type='button';
    b.onclick=()=>{path.push(t);draw()};
    menu.append(b);return b;
  });
  function draw(msg=''){
    const s=path[path.length-1],w=word(path),n=path.length,added=n>1?tail(path[n-2],s).length:3;
    undo.disabled=n===1;
    options.forEach((b,i)=>{
      const t=orders[i+1];
      b.disabled=path.includes(t);
      b.textContent=t+(b.disabled?' ✓':' +'+tail(s,t).length);
    });
    line.replaceChildren();
    [...w].forEach((d,i)=>{
      const tag=document.createElement('span'),fresh=i>=w.length-added;
      tag.style.cssText='font-size:16px;font-weight:700;padding:5px 4px;border-radius:4px;color:#172c42;background:'+(fresh?'#ffe2a3':'#d5ede8');
      tag.textContent=d;line.append(tag);
    });
    route.textContent=path.join(' → ');
    out.textContent=msg+'Word '+w+'. Length '+w.length+'. Gold marks '+added+' new digit'+(added===1?'':'s')+'. '+orders.filter(t=>w.includes(t)).length+' of 6 permutations present.';
  }
  undo.onclick=()=>{if(path.length>1)path.pop();draw()};
  reset.onclick=()=>{path=['123'];draw()};
  solve.onclick=()=>{
    let best=Infinity,checked=0,hits=0;
    function visit(p){
      if(p.length===6){
        checked++;
        const len=word(p).length;
        if(len<best){best=len;path=p;hits=0}
        if(len===best)hits++;
      }else orders.filter(t=>!p.includes(t)).forEach(t=>visit(p.concat(t)));
    }
    visit(['123']);
    draw('Checked '+checked+' routes. '+hits+' reached the minimum of '+best+'. ');
  };
  draw();
};
