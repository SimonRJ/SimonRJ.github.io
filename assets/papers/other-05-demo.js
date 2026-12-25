'use strict';
window.paperExample = function(box) {
  box.innerHTML = '<label>Rules<select><option>1 before 3</option><option>Two chains · 1 before 3, 2 before 4</option><option>No rules · three jobs</option></select></label><label>Compare<select></select></label><label hidden>Exterior order<select><option>Either order</option><option>3 before 4</option><option>4 before 3</option></select></label><div class="demo-row" style="margin:10px 0;gap:6px"></div><output aria-live="polite"></output><p class="demo-note"></p>';
  const [mode,pair,rest] = box.querySelectorAll('select');
  const cards = box.querySelector('.demo-row'), answer = box.querySelector('output'), note = box.querySelector('p');
  const options = [['123',[[1,3]]],['1234',[[1,3],[2,4]]],['123',[]]];
  function generate(jobs) {
    if(!jobs.length) return [''];
    return Array.from(jobs).flatMap(job=>generate(jobs.replace(job,'')).map(row=>job+row));
  }
  function draw() {
    const [jobs, edges] = options[mode.selectedIndex];
    const before = (row,i,j) => row.indexOf(i)<row.indexOf(j);
    const fits = row=>edges.every(([i,j])=>before(row,i,j));
    const all = generate(jobs).filter(fits);
    const rows = all.filter(row=>!rest.selectedIndex || (rest.selectedIndex===1)===before(row,3,4));
    const [a,b] = pair.value;
    let count=0;
    cards.replaceChildren();
    for(const row of rows) {
      const ok=before(row,a,b);
      count+=Number(ok);
      const card=document.createElement('span');
      card.style.cssText='display:inline-block;border-radius:5px;padding:6px 9px;font:600 16px monospace;letter-spacing:2px;color:#142d42;background:'+(ok?'#b0e8d9':'#ffdea0');
      card.textContent=row;
      cards.append(card);
    }
    answer.textContent=a+' first in this pair (green) '+count+'/'+rows.length+' · '+b+' first (gold) '+(rows.length-count)+'/'+rows.length;
    let best=0, name='';
    for(const option of pair.options) {
      const [i,j]=option.value;
      const n=all.filter(row=>before(row,i,j)).length;
      const minority=Math.min(n,all.length-n);
      if(minority>best){best=minority;name=i+' and '+j;}
    }
    note.textContent=rest.selectedIndex?'Showing '+rows.length+' of '+all.length+' orders. Choose either exterior order to see the whole set.':'One best pair is '+name+'. Its smaller group contains '+best+' of the '+all.length+' orders.';
  }
  function reset() {
    const jobs=options[mode.selectedIndex][0];
    rest.parentElement.hidden=jobs.length!==4;
    rest.parentElement.style.display=jobs.length===4?'':'none';
    rest.selectedIndex=0;
    pair.replaceChildren();
    for(const a of jobs) for(const b of jobs) if(a<b) {
      const option=document.createElement('option');
      option.textContent=a+' and '+b;
      option.value=a+b;
      pair.append(option);
    }
    draw();
  }
  mode.onchange=reset;
  pair.onchange=rest.onchange=draw;
  for (const s of [mode,pair,rest]) s.style.cssText='display:block;width:100%;max-width:100%;margin:3px 0 8px';
  reset();
};
