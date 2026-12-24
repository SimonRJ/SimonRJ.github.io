'use strict';
window.paperExample = function(box) {
  box.innerHTML='<label>Future matching <select><option value="1122">1122 · nested</option><option value="1212">1212 · separate</option></select></label><svg width="100%" viewBox="0 0 260 202" role="img"></svg><label>Steps left <input type="range" min="1" max="8" value="4" style="display:block;width:100%"></label><output aria-live="polite"></output><p class="demo-note">Only the cost of joining arcs is shown. A full walk must also reach its borders.</p>';
  const pick=box.querySelector('select'),svg=box.querySelector('svg'),budget=box.querySelector('input');
  function draw(){
    const code=pick.value, stack=[], arcs=[];
    let art='<text x="56" y="16" font-size="13" fill="#193651" text-anchor="middle">Cut</text><text x="158" y="16" font-size="13" fill="#193651" text-anchor="middle">Future edges</text><path d="M56 24v170" stroke="#b4811f" stroke-width="2" stroke-dasharray="5 3"/>';
    let need=0;
    const y=i=>175-i*44;
    for(let i=0;i<4;i++){
      art+='<path d="M32 '+y(i)+'H210" stroke="#d7e0de"/><path d="M32 '+y(i)+'H78" stroke="#18354c" stroke-width="3"/><text x="11" y="'+(y(i)+5)+'" fill="#193651" font-size="16">'+code[i]+'</text>';
      if(code[i]==='1') stack.push(i);
      else {
        const start=stack.pop(),depth=arcs.some(([a,b])=>a>start&&b<i)?1:0;
        arcs.push([start,i,depth]);need+=i-start+2*depth;
      }
    }
    for(let x=78;x<=210;x+=44) art+='<path d="M'+x+' 43v132" stroke="#d7e0de"/>';
    arcs.forEach(([a,b,h],i)=>{
      const steps=b-a+2*h, col=i?'#965815':'#006a65';
      art+='<path d="M78 '+y(a)+'H'+(78+44*h)+'V'+y(b)+'H78" stroke="'+col+'" stroke-width="4" fill="none"/><text x="'+(90+44*h)+'" y="'+(5+(y(a)+y(b))/2)+'" font-size="14" fill="'+col+'">'+steps+(steps===1?' edge':' edges')+'</text>';
    });
    svg.innerHTML=art;
    svg.setAttribute('aria-label','Matching '+code+' needs '+need+' extra edges for its arcs.');
    box.querySelector('output').textContent='Need '+need+' steps. Have '+budget.value+'. '+(need>+budget.value?'Discard this state.':'Keep for the remaining checks.');
  }
  budget.oninput=draw;pick.onchange=draw;draw();
};
