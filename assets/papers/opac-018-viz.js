// Interactive examples accompanying Li's proof. Coordinates are in the indicated slices.
window.READER_VIZ = [function (V, H) {
  const teal = '#00766c', rust = '#ac4224', ink = '#244461', grey = '#90a5b4';
  const rad = Math.PI / 180;
  function widget(name, title, min, max, step, start, draw) {
    V[name] = function (el) {
      el.classList.add('li-fig');
      const svg = H.svgBox(el, 320, 204, title);
      const label = H.h('label', {}, title);
      const slider = H.h('input', {type:'range', min, max, step, value:start});
      const output = H.h('output', {'aria-live':'polite'});
      const play = H.h('button', {type:'button', class:'btn'}, 'Play');
      label.append(slider);
      el.append(label, output, play);
      const line = (x1,y1,x2,y2,stroke=grey,width=1,dash='none') =>
        H.s('line',{x1,y1,x2,y2,stroke,'stroke-width':width,'stroke-dasharray':dash},svg);
      const dot = (cx,cy,fill=teal,r=4) => H.s('circle',{cx,cy,fill,r},svg);
      const text = (x,y,value,fill=ink) => H.text(svg,x,y,value).setAttribute('fill',fill);
      const shape = points => H.s('polygon',{points,fill:'#def2ee',stroke:teal,'stroke-width':1.6},svg);
      let timer;
      function render() {
        svg.replaceChildren();
        output.textContent = draw(+slider.value,{line,dot,text,shape});
      }
      function stop() {
        clearInterval(timer);
        timer = null;
        play.textContent = 'Play';
        output.setAttribute('aria-live','polite');
      }
      slider.oninput = () => { stop(); render(); };
      play.onclick = () => {
        if (timer) return stop();
        const token = H.token();
        if (+slider.value >= max) slider.value = min;
        play.textContent = 'Pause';
        output.setAttribute('aria-live','off');
        render();
        const stride = H.reduce ? Math.ceil((max-min)/(6*step)) : 1;
        timer = setInterval(() => {
          if (!H.alive(token,el)) return stop();
          slider.value = Math.min(max,+slider.value+step*stride);
          render();
          if (+slider.value >= max) stop();
        }, H.reduce ? 850 : Math.max(48,5000*step/(max-min)));
      };
      render();
    };
  }
  widget('angle','Angle to the subspace U',1,90,1,30,(a,{line,dot,text})=>{
    const c = Math.cos(a*rad), x = 65+128*c, y = 159-128*Math.sin(a*rad);
    line(14,159,302,159); text(294,150,'U');
    line(x,y,x,159,grey,2,'4 3');
    line(65,159,x,y,ink,3); line(65,159,x,159,teal,5);
    dot(x,y,ink); dot(x,159); text(x+14,y-6,'α'); text(x,182,'p',teal);
    text(251,49,a+'°'); text(251,69,'θ');
    return 'For an outside root the upper bound is 2 cos² θ = '+(2*c*c).toFixed(3)+
      '. The gap to 2 is '+(2-2*c*c).toFixed(3)+'. The uniform bound also includes 1 for roots in U.';
  });
  widget('gauge','Dilation κ of the D₄ example’s subsystem polytope',1,2,.01,1.5,(k,{shape,line,dot,text})=>{
    const r=44*k;
    shape([[154-r,101],[154,101-r],[154+r,101],[154,101+r]].join(' '));
    line(22,101,288,101); line(154,6,154,196);
    text(289,93,'x + y'); text(167,14,'z');
    line(154,101,110,123,ink,1.5,'4 3');
    dot(110,123,k<1.5?rust:teal,5); text(90,145,'p');
    return 'κ = '+k.toFixed(2)+'. In the slice x = y, the point (−½, −½, −½) lies '+
      (k<1.5?'outside':k>1.5?'inside':'on the boundary of')+' the diamond. Its gauge is ½ + ½ + ½ = 1.5.';
  });
  widget('dual','Angle between unit basis vectors',90,150,1,120,(a,{line,dot,text})=>{
    const c=Math.cos(a*rad), s=Math.sin(a*rad);
    function ray(x,y,color,label,dx,dy) {
      x=121+72*x; y=175-72*y;
      line(121,175,x,y,color,2.5,color===teal?'5 3':'none');
      dot(x,y,color); text(x+dx,y+dy,label,color);
    }
    ray(1,0,ink,'β₁',0,20); ray(c,s,ink,'β₂',-17,0);
    ray(1,-c/s,teal,'λ₁',18,-4); ray(0,1/s,teal,'λ₂',0,-12);
    return 'Basis angle '+a+'°. The dashed dual vectors meet at '+(180-a)+'°. Their inner product is '+Math.abs(c/(s*s)).toFixed(3)+'. At 90° the two bases coincide.';
  });
  widget('orbit','Weight on the reflected root in A₂',0,1,.01,.5,(t,{shape,line,dot,text})=>{
    const p = i => [151+84*Math.cos(i*60*rad),102-84*Math.sin(i*60*rad)];
    const pts=Array.from({length:6},(_,i)=>p(i));
    shape(pts.join(' ')); pts.forEach(q=>dot(...q,ink));
    line(40,166,262,38,grey,2,'5 3'); text(266,29,'mirror');
    text(251,108,'ε'); text(109,19,'δ'); text(193,18,'sδ ε');
    line(...pts[0],...pts[1],teal,3);
    dot(214,102-21*Math.sqrt(3),ink,3);
    dot(235-42*t,102-42*Math.sqrt(3)*t,rust,5);
    return 'Weights '+(1-t).toFixed(2)+' and '+t.toFixed(2)+'. '+(t===.5?
      'The midpoint is the orbit average. Reflection fixes it.':'Reflection swaps the endpoints. Set both weights to 0.50 to put the average on the mirror.');
  });
  widget('integer','Compare a coefficient with its square',0,4,.5,2,(s,{line,text})=>{
    const unit=14;
    [0,4,8,12,16].forEach(n=>{line(50+unit*n,28,50+unit*n,158);text(50+unit*n,181,n);});
    [s,s*s].forEach((v,i)=>{
      const y=62+62*i;
      text(24,y+4,i?'s²':'s');
      line(50,y,50+unit*v,y,i?teal:ink,20);
      text(70+unit*v,y+4,v);
    });
    return s+(s>s*s?' > ':s===s*s?' = ':' < ')+s*s+'. '+(Number.isInteger(s)?
      'Every nonnegative integer satisfies s ≤ s². This lets (6) control the sum in (5).':
      s<1?'This fractional example shows why nonnegativity alone is insufficient.':'This fraction satisfies the inequality too. Try 0.5 to see it fail.');
  });
}];
