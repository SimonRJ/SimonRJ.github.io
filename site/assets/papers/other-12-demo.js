'use strict';
window.paperExample = function(box) {
  const pairs = [];
  for (let j=339;j<=677;j++) {
    const i=677-j, x=Math.sqrt(1+24*j), y=Math.sqrt(1+24*i);
    if (Number.isInteger(x) && Number.isInteger(y)) pairs.push({i,j,x,y});
  }
  box.innerHTML='<div class="demo-note">Keep the index sum at 677. Extend the progression 1, 25, 49, … to reveal more points on the same circle.</div><label>Number of terms <strong></strong><input style="width:100%;display:block" type="range" min="360" max="678" value="533"></label><div class="demo-row"><button type="button">First pair</button><button type="button">All five</button></div><svg viewBox="0 0 260 163" role="img" aria-label="Points on the arc of the circle in the first octant"></svg><output aria-live="polite"></output>';
  const slider=box.querySelector('input'), svg=box.querySelector('svg'), output=box.querySelector('output');
  const r=186, cx=24,cy=145,k=r/Math.sqrt(16250);
  function update() {
    const n=Number(slider.value);
    const selected=pairs.filter(p=>p.j<n);
    box.querySelector('strong').textContent=n;
    svg.innerHTML='<path d="M24 8V145H242 M24 145L156 13" fill="none" stroke="#adb9bf"/><path d="M210 145 A186 186 0 0 0 155.52 13.48" stroke="#08796f" stroke-width="2" fill="none"/><g font-size="12" fill="#173249"><text x="235" y="159">x</text><text x="8" y="18">y</text><text x="34" y="54">x² + y²</text><text x="34" y="71">= 16,250</text></g>'+selected.map(p=>'<circle r="3.3" stroke="#173249" fill="#f0bb51" cx="'+(cx+k*p.x)+'" cy="'+(cy-k*p.y)+'"/>').join('');
    output.innerHTML='<strong>'+selected.length+' of '+pairs.length+' pairs</strong>'+selected.map(p=>'<div style="font-size:13px">'+p.i+' + '+p.j+' → '+p.x+'² + '+p.y+'²</div>').join('')+(selected.length<pairs.length?'<div class="demo-note">Next pair at '+(pairs[selected.length].j+1)+' terms.</div>':'');
  }
  slider.oninput=update;
  box.querySelectorAll('button').forEach((b,i)=>b.onclick=()=>{slider.value=pairs[i?pairs.length-1:0].j+1;update()});
  update();
};
