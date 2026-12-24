'use strict';
window.paperExample = function(box) {
  // Quarter-turn representatives from Prellberg, Table 1, n=60.
  const seeds=[[0,20],[3,15],[3,19],[4,26],[5,9],[6,8],[6,23],[7,29],[8,18],[10,5],[11,21],[12,12],[13,0],[13,7],[15,27],[16,23],[16,25],[17,2],[17,11],[18,4],[19,14],[20,1],[21,24],[22,9],[24,1],[25,27],[26,22],[28,2],[28,10],[29,14]];
  box.innerHTML='<label>Groups of four <input style="display:block;width:100%" type="range" min="1" max="30" value="30"></label><div class="demo-row"><button type="button">One group</button><button type="button">All 30</button></div><svg role="img" width="100%" viewBox="0 0 300 300"></svg><output aria-live="polite"></output><p class="demo-note">Gold marks the last rotated group. Thin guides mark every five grid steps.</p>';
  const range=box.querySelector('input'),svg=box.querySelector('svg');
  function draw(){
    const points=[],size=+range.value,rows=Array(60).fill(0),cols=Array(60).fill(0);
    let art='<rect x="6" y="6" width="288" height="288" fill="#faf9f4" stroke="#94a9a4"/>';
    for(let i=1;i<12;i++) art+='<path stroke="#dfe5df" stroke-width=".8" d="M6 '+(6+24*i)+'h288 M'+(6+24*i)+' 6v288"/>';
    seeds.slice(0,size).forEach(([x,y],idx)=>{
      for(let j=0;j<4;j++){
        points.push([x,y]); rows[y]++;cols[x]++;
        art+='<circle cx="'+(8.4+4.8*x)+'" cy="'+(291.6-4.8*y)+'" r="'+(idx===size-1?3.15:1.95)+'" fill="'+(idx===size-1?'#ffc247':'#00655e')+'" stroke="#15304b" stroke-width=".65"/>';
        [x,y]=[y,59-x];
      }
    });
    let tested=0,failed=0;
    for(let i=0;i<points.length;i++){
      const [x,y]=points[i];
      for(let j=0;j<i;j++){
        const [u,v]=points[j];
        for(let k=0;k<j;k++){
          const [a,b]=points[k];tested++;
          if((u-x)*(b-y)===(v-y)*(a-x))failed++;
        }
      }
    }
    const n=new Set(points.map(p=>p.join(','))).size;
    svg.innerHTML=art;
    svg.setAttribute('aria-label',n+' points on a grid of side 60. Last seed at '+seeds[size-1].join(', '));
    const full=list=>list.filter(n=>n===2).length;
    box.querySelector('output').textContent=size+' of 30 groups · '+n+' distinct points. '+full(rows)+' full rows and '+full(cols)+' full columns. '+tested.toLocaleString('en-AU')+' triples tested. '+failed+' collinear.';
  }
  range.oninput=draw;
  box.querySelectorAll('button').forEach((b,i)=>b.onclick=()=>{range.value=i?30:1;draw()});
  draw();
};
