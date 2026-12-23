// A small, navigable Hasse diagram. Edges are computed by adding exactly one cell.
window.youngLattice = function () {
  const fig = document.createElement('figure');
  fig.className = 'lattice';
  fig.innerHTML = '<div class="graph"><canvas role="img" aria-label="Young’s lattice, showing the partitions of one through five. Each downward edge adds one square."></canvas></div><figcaption><div><b>Young’s lattice</b><span class="lambda" aria-live="polite"></span></div><div class="diagram-buttons"><button aria-label="Previous partition">←</button><button aria-label="Next partition">→</button></div></figcaption>';
  const canvas=fig.querySelector('canvas'), c=canvas.getContext('2d');
  const nodes=[], edges=[], levels=[['1'],['2','11'],['3','21','111'],['4','31','22','211','1111'],['5','41','32','311','221','2111','11111']];
  const xs=[[290],[216,364],[150,290,430],[95,195,290,385,485],[46,141,216,292,370,448,525]];
  for(const [r,level] of levels.entries()){
    for(const [i,id] of level.entries()){
      const a={x:xs[r][i],y:[24,93,165,248,345][r],id,r};
      for(const b of nodes) if(b.r===r-1 && [...b.id].every((k,j)=> +k <= +(a.id[j]||0))) edges.push([b,a]);
      nodes.push(a);
    }
  }
  let index=13;
  canvas.width=1740;canvas.height=1200;c.scale(3,3);
  function draw(){
    const focus=nodes[index], path=new Set([focus]);
    const marked=[];
    let v=focus;
    while(v.r){
      const candidates=edges.filter(e=>e[1]===v);
      const edge=candidates[v.r%2 ? 0 : candidates.length-1];
      marked.push(edge);path.add(edge[0]);v=edge[0];
    }
    c.clearRect(0,0,580,400);
    for(const [group,colour,width] of [[edges,'#94b5ae',1.35],[marked,'#c17f25',3.1]]){
      c.strokeStyle=colour;c.lineWidth=width;
      for(const [a,b] of group){ c.beginPath();c.moveTo(a.x,a.y);c.lineTo(b.x,b.y);c.stroke(); }
    }
    for(const a of nodes){
      const s=16, picked=a===focus, active=path.has(a);
      c.save();c.translate(a.x-a.id[0]*s/2,a.y-a.id.length*s/2);
      for(let y=0;y<a.id.length;y++)for(let x=0;x<a.id[y];x++){
        c.fillStyle='#fcfcf8';c.fillRect(x*s-4,y*s-4,s+8,s+8);
      }
      for(let y=0;y<a.id.length;y++)for(let x=0;x<a.id[y];x++){
        c.fillStyle=picked?'#eab45f':active?'#0a645a':'#dcece6';
        c.strokeStyle=active?(picked?'#89561a':'#06463e'):'#36776e';
        c.lineWidth=1.4;
        c.fillRect(x*s,y*s,s,s); c.strokeRect(x*s,y*s,s,s);
        if(active && !picked){c.strokeStyle='#fcfcf8';c.lineWidth=1;c.strokeRect(x*s,y*s,s,s)}
      }
      c.restore();
    }
    fig.querySelector('.lambda').textContent='λ = ('+[...focus.id].join(', ')+')';
    canvas.setAttribute('aria-label','Young’s lattice. Each downward step adds a square. Highlighted path to '+[...focus.id].join(', ')+'.');
  }
  function hit(e) {
    const b=canvas.getBoundingClientRect();
    return nodes.findIndex(a=>Math.abs((e.clientX-b.left)*580/b.width-a.x)<Math.max(26,a.id[0]*8+5) && Math.abs((e.clientY-b.top)*400/b.height-a.y)<Math.max(26,a.id.length*8+5));
  }
  canvas.onpointermove=e=>{canvas.style.cursor=hit(e)>=0?'pointer':'default'};
  canvas.onclick=e=>{const i=hit(e);if(i>=0){index=i;draw()}};
  fig.querySelectorAll('button').forEach((btn,i)=>btn.onclick=()=>{index=(index+(i?1:-1)+nodes.length)%nodes.length;draw()});
  draw();return fig;
};
