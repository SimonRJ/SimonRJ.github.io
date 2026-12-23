'use strict';
window.paperExample = function(box){
  box.innerHTML='<p class="demo-note">For five-element edges, change the graph size. Each bar gives the smallest estimate at one slot.</p><label>Vertices <input type="range" min="18" max="29" value="23"> <b></b></label><label>Edges <input type="range" min="26" max="33" value="30"> <b></b></label><svg viewBox="0 0 288 152" role="img" aria-label="Bounds by slot"></svg><output aria-live="polite"></output><p class="demo-note">Gold uses one edge, teal uses an ordered pair. The example uses the simple upper bound m(m − 1) for the pair count. Values are rounded.</p>';
  const [vs,ms]=box.querySelectorAll('input'),[vc,mc]=box.querySelectorAll('b'),svg=box.querySelector('svg'),out=box.querySelector('output');
  const c=x=>x<4?0:x*(x-1)*(x-2)*(x-3)/24;
  function draw(){
    const v=+vs.value,m=+ms.value;
    vc.textContent=v;mc.textContent=m;
    let sum=0,marks='';
    const bars=[];
    for(let k=1;k<=v;k++){
      const a=c(k-1),b=c(v-k),one=5*m*Math.min(a,b),both=m*(m-1)*a*b/c(v-5);
      const y=Math.min(one,both)/(v*c(v-1));
      bars.push({y,color:one<=both?'#b9811e':'#00685b'});sum+=y;
    }
    const max=Math.max(...bars.map(b=>b.y)),w=268/v;
    bars.forEach(({y,color},i)=>{
      const h=103*y/max;
      marks+='<rect x="'+(10+w*i+1)+'" y="'+(118-h)+'" width="'+(w-2)+'" height="'+h+'" fill="'+color+'"/>';
    });
    svg.innerHTML=marks+'<path d="M10 118H278" stroke="#375060"/><g font-size="13" fill="#19304a"><text x="10" y="138">1</text><text x="144" text-anchor="middle" y="138">Slot</text><text x="278" text-anchor="end" y="138">'+v+'</text></g>';
    out.textContent='Sum ≈ '+sum.toFixed(5)+(sum<1?' · A good colouring exists.':' · Inconclusive. The estimate reaches one.');
  }
  vs.oninput=ms.oninput=draw;draw();
};
