// G1 and G2 are Examples 2.1 and 2.2 in arXiv:2607.21508.
// A move colours one root-graph edge, equivalently one line-graph vertex.
(() => {
  'use strict';
  const get = id => document.getElementById(id);
  const point=[null,[180,382],[180,14],[330,102],[30,102],[30,294],[330,294],[180,96],[180,300],[111,198],[249,198]];
  const H1=[[1,8],[2,7],[3,6],[3,10],[4,5],[4,9],[5,9],[6,10],[7,9],[7,10],[8,9],[8,10]];
  const H2=H1.map(([a,b])=>a===8 && b===9?[1,9]:[a,b]);
  const names=['uncoloured','blue','red','teal','violet'];
  const board=get('board'), paint=get('colours'), view=get('view');
  const midpoint=([a,b])=>point[a].map((x,i)=>(x+point[b][i])/2);
  const links=edges=>edges.map((e,i)=>edges.flatMap((f,j)=>i!==j && f.some(v=>e.includes(v))?[j]:[]));
  const enumerate=adj=>{
    const answers=[], state=Array(12).fill(0);
    const order=state.map((_,i)=>i).sort((a,b)=>adj[b].length-adj[a].length);
    function step(n){
      if(n===12){answers.push(state.slice());return;}
      const i=order[n];
      for(let c=1;c<=4;c++){
        if(adj[i].some(j=>state[j]===c))continue;
        state[i]=c;step(n+1);state[i]=0;
      }
    }
    step(0);return answers;
  };
  const graphs=[H1,H2].map(edges=>{
    const adj=links(edges);
    return {edges,adj,answers:enumerate(adj)};
  });
  if(graphs[0].answers.length!==5376 || graphs[1].answers.length!==7680)return;
  let graph=graphs[0], chosen=1, state=Array(12).fill(0), lineMode=false, options=[];
  const line=([a,b],[c,d])=>'<line x1="'+a+'" y1="'+b+'" x2="'+c+'" y2="'+d+'"/>';
  const press=(b,on)=>b.setAttribute('aria-pressed',String(on));
  function draw(){
    const {edges,adj}=graph;
    let lines='';
    if(lineMode){
      adj.forEach((neighbours,i)=>neighbours.forEach(j=>{
        if(j<i)lines+=line(midpoint(edges[i]),midpoint(edges[j]));
      }));
    } else {
      lines=edges.map(([a,b])=>line(point[a],point[b])).join('');
      point.slice(1).forEach(([x,y],i)=>{
        lines+='<circle cx="'+x+'" cy="'+y+'" r="13"/><text x="'+x+'" y="'+(y+4.6)+'">'+(i+1)+'</text>';
      });
    }
    board.innerHTML='<svg viewBox="0 0 360 396" aria-hidden="true">'+lines+'</svg>';
    edges.forEach((edge,i)=>{
      const btn=document.createElement('button'),[x,y]=midpoint(edge);
      btn.type='button';btn.className='node';
      btn.style.left=(100*x/360)+'%';btn.style.top=(100*y/396)+'%';
      btn.addEventListener('click',()=>{state[i]=state[i]===chosen?0:chosen;update();});
      board.appendChild(btn);
    });
    get('viewname').textContent=lineMode?'Line graph':'Starting graph';
    view.textContent=lineMode?'Show starting graph':'Show line graph';
    get('rule').textContent=lineMode?'Joined dots must have different colours.':'Edges meeting at a numbered point must have different colours.';
    update();
  }
  function update(){
    const bad=state.map((s,i)=>s && graph.adj[i].some(j=>state[j]===s));
    const count=state.filter(Boolean).length;
    options=graph.answers.filter(row=>state.every((s,i)=>!s||row[i]===s));
    board.querySelectorAll('button').forEach((b,i)=>{
      b.dataset.c=state[i];b.classList.toggle('conflict',!!bad[i]);
      b.textContent=state[i]||'+';
      const edge=graph.edges[i].join(' and ');
      b.setAttribute('aria-label',(lineMode?'Vertex for edge ':'Edge ')+edge+', '+names[state[i]]+(bad[i]?', colour conflict':''));
    });
    get('moves').textContent=count+' of 12 coloured';
    get('left').textContent=options.length.toLocaleString('en-AU');
    get('count-caption').textContent=options.length===1?'valid colouring':'valid colourings';
    get('finish').disabled=!options.length || count===12;
    get('reset').disabled=count===0;
    const profile=[1,2,3,4].map(c=>state.filter(s=>s===c).length);
    get('feedback').textContent=bad.some(Boolean)?'Two neighbours share a colour. Change a ringed dot.':
      !options.length?'No completion fits these choices. Try changing one colour.':
      count===12?'Complete! Your colour counts are ('+profile.join(', ')+').':
      count?'Try another dot or let the page complete this colouring.':'Choose a colour, then tap a +. Tap the same colour again to clear it.';
  }
  paint.querySelectorAll('button').forEach((b,i)=>b.addEventListener('click',()=>{
    chosen=i+1;paint.querySelectorAll('button').forEach(btn=>press(btn,btn===b));
  }));
  get('graphs').querySelectorAll('button').forEach((b,i)=>b.addEventListener('click',()=>{
    if(graph===graphs[i])return;
    graph=graphs[i];state.fill(0);
    get('graphs').querySelectorAll('button').forEach(btn=>press(btn,btn===b));
    draw();
  }));
  get('finish').onclick=()=>{if(options.length){state=options[0].slice();update();}};
  get('reset').onclick=()=>{state.fill(0);update();};
  view.onclick=()=>{lineMode=!lineMode;draw();};
  draw();get('experiment').hidden=false;
})();
