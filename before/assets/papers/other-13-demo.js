'use strict';
window.paperExample = function(box) {
  const start=[[1,1,1],[1,2,2],[1,3,3]];
  const letters=[['a','b','c'],['d','e','f'],['g','h','i']];
  let rows=start.map(r=>r.slice());
  box.innerHTML='<div class="demo-note">Each row is one set. Tap a letter to cycle through its column’s three choices. Which changes preserve the sunflower?</div><div style="display:grid;grid-template-columns:repeat(3,minmax(0,1fr));gap:5px"></div><div class="demo-row"><button type="button">Reset</button><button type="button">Break one column</button></div><output aria-live="polite"></output>';
  const grid=box.children[1], result=box.querySelector('output');
  const keys=[];
  for (let a=0;a<3;a++) for (let b=0;b<3;b++) {
    const key=document.createElement('button');
    key.type='button';key.style.minHeight='42px';
    key.onclick=()=>{rows[a][b]=rows[a][b]%3+1;update()};
    grid.append(key);keys.push(key);
  }
  function update() {
    const counts=[0,1,2].map(j=>new Set(rows.map(row=>row[j])).size);
    const core=[],bad=[];
    counts.forEach((n,j)=>{
      if (n===1) core.push(letters[j][rows[0][j]-1]);
      if (n===2) bad.push(j+1);
    });
    keys.forEach((key,i)=>{
      const a=Math.floor(i/3),b=i%3, c=letters[b][rows[a][b]-1];
      key.textContent=c;
      key.setAttribute('aria-label','Set '+(a+1)+', column '+(b+1)+', '+c+'. Change letter');
      key.style.background=['','#ccefe6','#ffe5ac','#edf0f4'][counts[b]];
      key.style.color='#183448';
    });
    const allSame=counts.every(n=>n===1);
    result.textContent=bad.length?'Partial repetition in column '+bad.join(', ')+'. The test rejects this array.':allSame?'All three words coincide. The filter keeps this term, but a sunflower needs distinct sets.':'Sunflower found. '+(core.length?'The core is {'+core.join(', ')+'}.':'Its core is empty.');
  }
  box.children[2].querySelectorAll('button').forEach((key,i)=>key.onclick=()=>{rows=start.map(r=>r.slice());if(i)rows[2][1]=2;update()});
  update();
};
