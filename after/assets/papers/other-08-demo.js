'use strict';
window.paperExample = function(box){
  box.innerHTML='<p>Hold one runner still. The other three have speeds 1, 2 and 3. Find a time when each stays at least a quarter lap away.</p><label>Grid denominator <select><option>5</option><option>10</option><option>20</option></select></label><svg viewBox="0 0 280 165" width="100%" role="img" aria-label="Positions on three unrolled copies of the same track"></svg><label style="display:block">Time <strong></strong><input style="width:100%;display:block" type="range" min="0" max="4" value="1" step="1"></label><div class="demo-row"><button type="button">Next time</button><button type="button">Test the grid</button></div><output style="display:block;margin-top:10px" aria-live="polite"></output><p class="demo-note">The green band includes both endpoints. A whole lap brings a runner back to zero.</p>';
  const select=box.querySelector('select'),slider=box.querySelector('input'),svg=box.querySelector('svg'),out=box.querySelector('output'),[next,test]=box.querySelectorAll('button');
  const speeds=[1,2,3];
  const good=(a,v,q)=>4*Math.min(a*v%q,q-a*v%q)>=q;
  function draw(all=false){
    const q=+select.value,a=+slider.value;
    let s='<rect x="103" y="24" width="110" height="132" fill="#d5eee9"/>';
    for(let i=0;i<=4;i++)s+='<text x="'+(48+i*55)+'" y="16" text-anchor="middle" fill="#14283d" font-size="13">'+['0','¼','½','¾','1'][i]+'</text>';
    speeds.forEach(v=>{
      const y=45+(v-1)*45,x=48+220*(a*v%q)/q,ok=good(a,v,q);
      s+='<text x="2" y="'+(y+5)+'" font-size="14" fill="#14283d">v = '+v+'</text><path d="M48 '+y+'h220" stroke="#77918f" stroke-width="2"/><circle cx="'+x+'" cy="'+y+'" r="11" fill="'+(ok?'#006658':'#954617')+'"/><text text-anchor="middle" x="'+x+'" y="'+(y+5)+'" font-size="14" font-weight="bold" fill="white">'+(ok?'✓':'×')+'</text>';
    });
    svg.innerHTML=s;
    box.querySelector('strong').textContent=a+'/'+q;
    const bad=speeds.filter(v=>!good(a,v,q));
    if(all){
      const hits=Array.from({length:q},(_,i)=>i).filter(i=>speeds.every(v=>good(i,v,q)));
      out.textContent=hits.length?'All successful times on this grid are '+hits.map(i=>i+'/'+q).join(' and ')+'.':'No witness on this grid. Try doubling the denominator.';
    }else out.textContent=bad.length?'Too close at '+a+'/'+q+' for '+(bad.length>1?'speeds ':'speed ')+bad.join(', ')+'.':'Success! All three distances are at least a quarter lap.';
  }
  select.onchange=()=>{const a=Math.round(+slider.value*+select.value/(+slider.max+1));slider.max=+select.value-1;slider.value=a%(+select.value);draw()};
  slider.oninput=()=>draw();
  next.onclick=()=>{slider.value=(+slider.value+1)%(+select.value);draw()};
  test.onclick=()=>draw(true);
  draw();
};
