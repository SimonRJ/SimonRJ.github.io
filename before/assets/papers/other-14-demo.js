'use strict';
window.paperExample = function(box){
  box.innerHTML='<label>Mean absence m <select><option value="phi">φ ≈ 0.618</option><option value="0.55">0.55</option><option value="0.7">0.70</option></select></label><label>Upper value x <input type="range" min="0" max="1000" value="500" style="width:100%"></label><svg viewBox="0 0 284 162" role="img" aria-label="Entropy difference in brackets, with zero line"></svg><output aria-live="polite"></output><p class="demo-note">Try m = 0.55 and slide x to the left. A negative value shows why this argument needs a threshold.</p>';
  const pick=box.querySelector('select'),slider=box.querySelector('input'),out=box.querySelector('output'),svg=box.querySelector('svg');
  function H(t){return t===0||t===1 ? 0 : -t*Math.log(t)-(1-t)*Math.log1p(-t)}
  function draw(){
    const m=pick.value==='phi'?(Math.sqrt(5)-1)/2:Number(pick.value);
    const gap=x=>m*H(x*x)-x*H(x), X=t=>21+240*t;
    const values=Array.from({length:201},(_,i)=>gap(m+(1-m)*i/200));
    const bottom=Math.min(-.005,...values),top=Math.max(.005,...values);
    const Y=g=>16+115*(top-g)/(top-bottom);
    const t=Number(slider.value)/1000,x=m+t*(1-m),g=gap(x);
    svg.innerHTML='<path d="M21 10V133 M21 '+Y(0)+' H263" stroke="#87979b" fill="none"/><polyline fill="none" stroke="#05665b" stroke-width="2.8" points="'+values.map((v,i)=>X(i/200)+','+Y(v)).join(' ')+'"/><circle cx="'+X(t)+'" cy="'+Y(g)+'" r="5" fill="#ce8e20" stroke="#19304a"/><g fill="#19304a" font-size="13"><text x="5" y="'+(Y(0)+4)+'">0</text><text x="21" y="151">'+m.toFixed(3)+'</text><text x="260" y="151" text-anchor="end">1</text><text x="142" y="151">x</text></g>';
    slider.setAttribute('aria-valuetext',x.toFixed(4));
    out.textContent='x = '+x.toFixed(4)+' · Gap = '+(Math.abs(g)<1e-10?0:g).toFixed(6);
  }
  pick.onchange=draw;slider.oninput=draw;draw();
};
