'use strict';
window.paperExample = function(box) {
  box.innerHTML='<p class="demo-note">Move 0.1 between two cells. Can you reach the best score of 1.5?</p><div class="demo-row"><button type="button">Two zeros</button><button type="button">Uneven</button><button type="button">Uniform</button></div><div style="display:grid;grid-template-columns:1fr 1fr;gap:5px;max-width:220px;margin:12px auto"></div><div class="demo-row"><label>From <select></select></label><label>To <select></select></label><button type="button">Move 0.1</button></div><output aria-live="polite" style="display:block;margin:10px 0"></output><p class="demo-note"></p>';
  const [zero,uneven,uniform,move]=box.querySelectorAll('button');
  const [from,to]=box.querySelectorAll('select');
  const labels='abcd';
  const grid=box.querySelectorAll('div')[1];
  const cells=Array.from(labels,label=>{
    const el=document.createElement('div');
    el.style.cssText='padding:12px 2px;border-radius:4px;text-align:center;font-size:16px;font-variant-numeric:tabular-nums;';
    grid.append(el);
    for (const s of [from,to]){
      const opt=document.createElement('option');opt.textContent=label;s.append(opt);
    }
    return el;
  });
  let values;
  function draw(){
    const i=from.selectedIndex,j=to.selectedIndex;
    const [a,b,c,d]=values;
    const row=(a+b)*(c+d),col=(a+c)*(b+d),per=a*d+b*c;
    const score=row+col-per;
    cells.forEach((cell,k)=>{
      cell.textContent=labels[k]+' = '+(values[k]/10).toFixed(1);
      cell.style.background=k===i?'#ffe1a4':k===j?'#a0e5d2':'#edf3f7';
      cell.style.color='#152f42';
    });
    box.querySelector('output').textContent='Score = '+[row,col,per,score].map(v=>(v/100).toFixed(2)).reduce((s,x,k)=>s+['',' + ',' − ',' = '][k]+x);
    move.disabled=i===j || values[i]===0;
    const slope=values[i]-values[j];
    const change=(slope-1)/100;
    box.querySelector('p:last-child').textContent=i===j?'Choose two different cells.':values[i]===0?'An empty cell cannot give away mass. Choose a nonzero donor.':'Initial rate '+(slope/10).toFixed(1)+' per unit. Moving 0.1 '+(change>0?'raises the score by '+change.toFixed(2):change===0?'leaves the score unchanged':'lowers the score by '+(-change).toFixed(2))+'. The three terms are row product, column product and permanent.';
  }
  function set(v,i,j){
    values=v;from.selectedIndex=i;to.selectedIndex=j;draw();
  }
  zero.onclick=()=>set([0,10,10,0],1,0);
  uneven.onclick=()=>set([12,3,3,2],0,3);
  uniform.onclick=()=>set([5,5,5,5],0,3);
  from.onchange=to.onchange=draw;
  move.onclick=()=>{
    if(move.disabled)return;
    values[from.selectedIndex]--;values[to.selectedIndex]++;draw();
  };
  set([0,10,10,0],1,0);
};
