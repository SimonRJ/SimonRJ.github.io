// Small complete examples. The same pure functions generate the static illustrations.
'use strict';
const Six = (() => {
  const ink='#162f43',teal='#08665a',red='#a8402e',blue='#285695',mint='#cae7db',gold='#f8ce77',pale='#edf2ef',white='#fffefa';
  const range=n=>Array.from({length:n},(_,i)=>i);
  function combinations(n,k,start=0) {
    if(!k)return [[]];
    return range(n-k-start+1).flatMap(i=>combinations(n,k-1,i+start+1).map(xs=>[start+i,...xs]));
  }
  const label=(x,y,t,size=17,c=ink,weight=600)=>`<text x="${x}" y="${y}" text-anchor="middle" dominant-baseline="central" font-size="${size}" fill="${c}" font-weight="${weight}">${t}</text>`;
  const line=([x,y],[u,v],c=ink,w=3,dash='')=>`<line x1="${x}" x2="${u}" y1="${y}" y2="${v}" stroke="${c}" stroke-width="${w}" stroke-dasharray="${dash||'none'}" stroke-linecap="round"/>`;
  const rect=(x,y,w,h,c,r=6)=>`<rect x="${x}" y="${y}" width="${w}" height="${h}" fill="${c}" rx="${r}"/>`;
  const node=([x,y],t='',c=teal,r=16,fg=white)=>`<circle cx="${x}" cy="${y}" r="${r}" fill="${c}" stroke="${c===white?ink:white}" stroke-width="2"/>`+(t?label(x,y,t,16,fg):'');
  const mark=s=>'<g class="reveal">'+s+'</g>';
  const svg=(s,title)=>`<svg xmlns="http://www.w3.org/2000/svg" viewBox="0 0 440 280" role="img" aria-label="${title}" font-family="Inter,system-ui,sans-serif">${s}</svg>`;
  const ring=(n,cx,cy,r)=>range(n).map(i=>[cx+Math.sin(2*Math.PI*i/n)*r,cy-Math.cos(2*Math.PI*i/n)*r]);
  function components(n,edges){
    let p=range(n);
    for(const [i,j] of edges){const a=p[i],b=p[j];p=p.map(x=>x===a?b:x)}
    const roots=Array.from(new Set(p));
    return {ids:p.map(x=>roots.indexOf(x)),sizes:roots.map(x=>p.filter(y=>x===y).length).sort((a,b)=>a-b)};
  }
  function signs(m){
    // S4. Column order 1^4, 211, 22, 31, 4. Row order 4,31,22,211,1111.
    const T=[[1,1,1,1,1],[3,1,-1,0,-1],[2,0,2,-1,0],[3,-1,-1,0,1],[1,-1,1,1,-1]];
    const pairs=combinations(5,2);
    const all=pairs.flatMap(r=>pairs.map(c=>({r,c,v:r.flatMap(i=>c.map(j=>T[i][j]))})));
    const valid=all.filter(o=>o.v.every(Boolean));
    const cases=(m?all:valid).slice();
    cases.unshift(cases.splice(cases.findIndex(o=>m?o.v.includes(0):o.v.includes(-1)),1)[0]);
    return {n:cases.length,draw(k){
      const {r,c,v}=cases[k]; let s='';
      T.forEach((row,i)=>row.forEach((x,j)=>{
        const on=r.includes(i)&&c.includes(j),tx=15+j*47,ty=20+i*48;
        const cell=rect(tx,ty,43,43,on?(x<0?red:x?teal:gold):(r.includes(i)||c.includes(j)?mint:pale))+label(tx+21.5,ty+21.5,x,19,on&&x?white:ink);
        s+=on?mark(cell):cell;
      }));
      s+=label(345,62,'Signs',18);
      v.forEach((x,i)=>{const X=321+i%2*48,Y=111+48*Math.floor(i/2);s+=node([X,Y],x===0?'0':x>0?'+':'−',x<0?red:x?teal:gold,23,x?white:ink)});
      s+=label(345,215,v.includes(0)?'Skip this one':'Keep this one',16);
      const describe='Rows '+r.map(x=>x+1).join(' and ')+', columns '+c.map(x=>x+1).join(' and ')+'. The four entries are '+v.join(', ')+'.';
      return [svg(s,describe),v.includes(0)?'A zero rules this rectangle out.':'All four entries have signs.',describe+' '+valid.length+' of the 100 rectangles qualify when indices are taken in increasing order.'];
    }};
  }
  function tree(m){
    const pts=[[145,135],[229,135],[108,97],[79,70],[50,43],[21,16],[99,185],[53,230],[276,81],[276,189]];
    const pts2=[[165,135],[272,135],[120,99],[75,63],[30,27],[119,188],[319,171],[363,207],[407,243],[316,82]];
    const B=m%2,cut=m>=2?4:3;
    const xy=B?pts2:pts;
    const edges=B?[[0,1],[0,2],[2,3],[3,4],[0,5],[1,6],[6,7],[7,8],[1,9]]:[[0,1],[0,2],[2,3],[3,4],[4,5],[0,6],[6,7],[1,8],[1,9]];
    const decks=combinations(9,cut).map(del=>({del,...components(10,edges.filter((_,i)=>!del.includes(i)))}));
    const key=d=>d.sizes.join(' + ');
    const special='1 + 1 + 2 + 6';
    decks.sort((a,b)=>Number(key(b)===special)-Number(key(a)===special)||key(a).localeCompare(key(b)));
    return {n:decks.length,draw(k){
      const d=decks[k],colors=[teal,blue,red,'#75468c','#865813'];
      let s=edges.map(([a,b],i)=>d.del.includes(i)?line(xy[a],xy[b],'#aa7463',2,'4 5'):line(xy[a],xy[b],colors[d.ids[a]],5)).join('');
      for(const idx of d.del){
        const [p,q]=edges[idx].map(x=>xy[x]),x=(p[0]+q[0])/2,y=(p[1]+q[1])/2;
        s+='<g class="cut">'+line([x-5,y-5],[x+5,y+5],red,3)+line([x-5,y+5],[x+5,y-5],red,3)+'</g>';
      }
      s+=mark(xy.map((p,i)=>node(p,String.fromCharCode(65+i),colors[d.ids[i]],14)).join(''));
      const names=d.del.map(i=>edges[i].map(x=>String.fromCharCode(65+x)).join('')).join(', ');
      const freq=decks.filter(a=>key(a)===key(d)).length;
      const desc='Remove '+names+'. Component sizes are '+key(d)+'.';
      return [svg(s+label(220,260,key(d),20),desc),freq+' of '+decks.length+' cuts give these sizes.',desc+' The dashed edges are the ones removed.'];
    }};
  }
  function orders(m){
    const ext=['ABC','ACB','BAC','BCA','CAB','CBA'].flatMap(t=>range(6).map(i=>{let a=(t+'DE').split('');a.splice(i,0,'X');return a.join('')}));
    const [u,v]=['XA','BC','AB','DX','EX'][m];
    const num=ext.filter(t=>t.indexOf(u)<t.indexOf(v)).length;
    return {n:36,draw(k){
      const t=ext[k],pts={A:[55,145],B:[139,145],C:[223,145],D:[139,85],E:[139,26],X:[345,145]};
      const fill=x=>x===u?teal:x===v?blue:ink;
      let s=['AD','BD','CD','DE'].map(([a,b])=>line(pts[a],pts[b],'#8b9f9e')).join('');
      s+=label(345,96,'Free task',16);
      for(const [x,p] of Object.entries(pts))s+=node(p,x,fill(x),19);
      s+=label(220,196,'One allowed order',16);
      s+=mark([...t].map((x,i)=>'<g data-piece="'+x+'">'+rect(21+i*67,219,61,48,fill(x))+label(51+i*67,243,x,19,white)+'</g>').join(''));
      let desc='Order '+[...t].join(', ')+'. '+u+' comes before '+v+' in '+num+' of the 36 orders.';
      return [svg(s,desc),u+' before '+v+' · '+num+' / 36',desc+' '+(num>=12&&num<=24?'This pair is balanced.':'This pair falls outside the balance interval.')];
    }};
  }
  // The triangular lattice has basis (1,0) and (1/2,sqrt(3)/2).
  // Units below are 1/8 horizontally and 1/(4 sqrt(3)) vertically.
  function hats(m){
    const data=typeof document==='undefined'?require('./experiments/hats.json'):JSON.parse(document.getElementById('hat-boards').textContent);
    const n=[4,6,8,12][m],pack=data[n],N=6*n*n;
    const corners=[[4,-2],[4,2],[0,4],[-4,2],[-4,-2],[0,-4]];
    const base=[[0,0,0],[0,0,1],[0,0,4],[0,0,5],[1,-1,1],[1,-1,2],[1,0,3],[1,0,4]];
    const mod=x=>(x+n)%n, cell=(i,j,k)=>6*(mod(i)*n+mod(j))+k;
    function kite(i,j,k){
      const p=[8*i+4*j,6*j];
      const corner=d=>corners[(k+d+6)%6].map((v,l)=>p[l]+v);
      const q=corner(0),mid=d=>corner(d).map((v,l)=>(v+q[l])/2);
      return [p,mid(-1),q,mid(1)];
    }
    const polys=range(N).map(x=>kite(Math.floor(x/6/n),Math.floor(x/6)%n,x%6));
    const positions=pack.map(id=>{
      const w=Math.floor(id/n/n),i=Math.floor(id/n)%n,j=id%n;
      return base.map(([x,y,k])=>{
        if(w>=6){y=-x-y;k=(6-k)%6}
        for(let r=0;r<w%6;r++){const t=-y;y+=x;x=t;k=(k+1)%6}
        return [x+i,y+j,k];
      });
    });
    const cells=positions.map(pts=>pts.map(q=>cell(...q)));
    if(new Set(cells.flat()).size!==8*cells.length)throw Error('Overlapping hats');
    const palette=['#167465','#92cdbb','#f2c777','#456b93','#90b5cf','#d99773','#b2aecf'];
    const colors=[],borders=new Map();
    function edges(v,fn){
      v.forEach((p,k)=>{const q=v[(k+1)%v.length],a=String(p),b=String(q);fn(a<b?a+'L'+b:b+'L'+a)});
    }
    // Choose different colours across shared edges, including the wrap.
    cells.forEach((tiles,id)=>{
      const busy=new Set(),keys=[];
      tiles.forEach(c=>edges(polys[c],k=>{
        const key=k.split('L').map(x=>{
          let [a,b]=x.split(',').map(Number);
          const y=Math.floor(b/(6*n)); b-=y*6*n;a-=y*4*n;
          return [(a+8*n)%(8*n),b].join(',');
        }).sort().join('L');
        busy.add(borders.get(key));keys.push(key);
      }));
      colors.push(palette.slice(id%4).concat(palette).find(c=>!busy.has(c))||'#c9c792');
      keys.forEach(k=>borders.set(k,colors[id]));
    });
    function region(parts,fill,grid,stroke){
      const boundary=new Set();
      parts.forEach(v=>edges(v,k=>boundary.has(k)?boundary.delete(k):boundary.add(k)));
      const d=parts.map(v=>'M'+v.join('L')+'Z').join('');
      return '<path d="'+d+'" fill="'+fill+'" stroke="'+(grid?'#456160':fill)+'" stroke-width="'+(grid ? .09 : .08)+'"/>'+
        '<path d="M'+[...boundary].join('M')+'" fill="none" stroke="'+stroke+'" stroke-width=".20" stroke-linecap="round"/>';
    }
    return {n:pack.length,initial:pack.length-1,cells,draw(k,repeat=false,grid=false){
      const count=k+1,gaps=N-8*count,full=count===pack.length;
      const owner=new Set(cells.slice(0,count).flat());
      const S=(repeat?137:266)/n;
      const tx=220-S*.75*(n-1),ty=140+S*Math.sqrt(3)*(n-1)/4;
      let body=region(polys.filter((_,c)=>!owner.has(c)),full?'#fff1dd':'#f2f4ee',true,full?red:'#799091');
      if(full)body+=polys.map((v,c)=>owner.has(c)?'':'<circle cx="'+(v[0][0]+v[2][0])/2+'" cy="'+(v[0][1]+v[2][1])/2+'" r=".62" fill="'+red+'"/>').join('');
      cells.slice(0,count).forEach((tile,t)=>{
        const added=t===k&&!full;
        const part=region(repeat?positions[t].map(q=>kite(...q)):tile.map(c=>polys[c]),added?'#f9cb52':colors[t],grid,ink);
        body+=added?'<g class="hat-new">'+part+'</g>':part;
      });
      let s='<defs><g id="hat-set" stroke-linejoin="round">'+body+'</g></defs>';
      s+='<g transform="translate('+tx+' '+ty+') scale('+(S/8)+' '+(-S/(4*Math.sqrt(3)))+')">';
      if(repeat)for(let i=-4;i<=4;i++)for(let j=-2;j<=2;j++)if(i||j)
        s+='<use xlink:href="#hat-set" x="'+n*(8*i+4*j)+'" y="'+n*6*j+'"/>';
      s+='<use xlink:href="#hat-set"/></g>';
      if(!repeat){
        s+='<g transform="translate(38 54) scale(4 -4.6188)" stroke-linejoin="round">'+region(base.map(p=>kite(...p)),mint,true,teal)+'</g>';
        s+=label(53,93,'8 kites',16,teal)+label(385,220,gaps,26,full?red:teal)+label(385,246,'empty',15);
      }
      const info=n+' × '+n+' hexagons. '+count+(count===1?' hat covers ':' hats cover ')+8*count+' of '+N+' kites. '+gaps+' remain empty per repeat.'+
        (repeat?' The wallpaper repeats across both edges.':'')+(grid?' Kite outlines are visible.':'');
      const fact=full?['This is optimal. The eight empty kites have the area of one hat.','An exhaustive search ruled out 26 hats. Compare the larger 8 × 8 board.','This is optimal. Twice the side length of the 4 × 4 board, with the same eight empty kites.','This packing gives an upper bound of 16. Could 107 hats fit?'][m]:'The newest hat is gold. A tile that crosses an edge continues on the opposite edge.';
      return [svg(s,info).replace('<svg ','<svg xmlns:xlink="http://www.w3.org/1999/xlink" '),count+(count===1?' hat':' hats')+' · '+gaps+' of '+N+' kites empty',fact+(repeat?' Counts refer to one repeat.':'')];
    }};
  }
  function latin(m){
    const rows=m?['1234567','4752316','7526143','2613754','6375421','5147632','3461275']:['123456','264315','652143','541632','315264','436521'];
    const n=rows.length,pairs=combinations(n,2),par=rows.map(row=>pairs.filter(([i,j])=>row[i]>row[j]).length%2);
    const cases=pairs.map(([a,b])=>{
      let rest=new Set(rows[a]),cycles=[];
      while(rest.size){let x=rest.values().next().value,cycle='';while(rest.has(x)){rest.delete(x);cycle+=x;x=rows[b][rows[a].indexOf(x)]}cycles.push(cycle)}
      return {a,b,cycles,hit:cycles.length===1};
    });
    cases.unshift(cases.splice(cases.findIndex(c=>c.hit),1)[0]);
    const edges=cases.filter(t=>t.hit).map(t=>[t.a,t.b]),xy=par.map((p,i)=>[278+120*p,31+par.slice(0,i).filter(x=>x===p).length*59]);
    return {n:cases.length,draw(k){
      const {a,b,cycles,hit}=cases[k];
      let s=rows.map((row,i)=>{
        let y=115+(i-(n-1)/2)*29;
        return rect(10,y-13,215,26,i===a||i===b?mint:pale)+label(25,y,String.fromCharCode(65+i),14,teal)+[...row].map((x,j)=>label(50+j*27,y,x,16)).join('');
      }).join('');
      s+=edges.map(([i,j])=>line(xy[i],xy[j],'#9bafad',2)).join('');
      if(hit)s+=mark(line(xy[a],xy[b],red,5));
      s+=xy.map((p,i)=>node(p,String.fromCharCode(65+i),i===a||i===b?red:par[i]?blue:teal,15)).join('');
      const seq=cycles.join('');
      for(let t=0;t<n;t++){
        const digit=seq[t],x=50+rows[a].indexOf(digit)*27;
        const y=115+(a-(n-1)/2)*29,Y=115+(b-(n-1)/2)*29;
        s+='<g class="mapstep" style="animation-delay:'+t*240+'ms">'+rect(x-11,y-12,22,24,gold)+label(x,y,digit,16)+rect(x-11,Y-12,22,24,gold)+label(x,Y,rows[b][rows[a].indexOf(digit)],16)+'</g>';
      }
      s+=label(278,242,'Even',15)+label(398,242,'Odd',15);
      const names=String.fromCharCode(65+a)+' and '+String.fromCharCode(65+b);
      const desc='Rows '+names+' give '+cycles.length+(hit?' cycle. Draw an edge.':' cycles. No edge.');
      return [svg(s,desc),cycles.map(c=>'('+[...c].join(' ')+')').join('  '),desc+' The whole graph has '+edges.length+' edges and component sizes '+components(n,edges).sizes.join(', ')+'.'];
    }};
  }
  function queens(m){
    const [a,b]=[[1,2],[1,3],[2,3],[1,4]][m],solutions=[];
    function add(q){
      if(q.length===8){solutions.push(q);return}
      for(let j=0;j<8;j++)if(q.every((v,i)=>v!==j&&Math.abs(v-j)!==q.length-i))add([...q,j]);
    }
    add([]);
    const counts=solutions.map(q=>combinations(8,2).filter(([i,j])=>{const x=j-i,y=Math.abs(q[i]-q[j]);return (x===a&&y===b)||(x===b&&y===a)}));
    const avg=counts.reduce((x,t)=>x+t.length,0)/92;
    return {n:92,draw(k){
      const q=solutions[k],pt=i=>[114+30*q[i],34+30*i];
      let s=range(64).map(i=>rect(99+i%8*30,19+30*Math.floor(i/8),30,30,(i+Math.floor(i/8))%2?mint:'#f8f4e9',0)).join('');
      s+=mark(counts[k].map(([i,j])=>line(pt(i),pt(j),red,3)).join(''));
      s+=q.map((_,i)=>{let [x,y]=pt(i);return `<g data-piece="${i}" transform="translate(${x},${y})" fill="${ink}" stroke="white" stroke-width=".8"><path d="M-8 7L-11 -7L-5 -2L0 -10L5 -2L11 -7L8 7Z"/><rect x="-9" y="7" width="18" height="3"/><circle cy="-10" r="2.5"/></g>`}).join('');
      let desc='Queen columns by row are '+q.map(x=>x+1).join(', ')+'. '+counts[k].length+' pairs match the chosen offset.';
      return [svg(s,desc),counts[k].length+' pairs here · '+avg.toFixed(2)+' on average',desc+' The average uses all 92 placements on this board.'];
    }};
  }
  return [signs,tree,orders,hats,latin,queens];
})();
if(typeof module!=='undefined') module.exports=Six;
if(typeof document!=='undefined'){
  const lab=document.querySelector('#lab');
  if(lab){
    const get=id=>document.getElementById(id);
    const sel=get('variant'),slider=get('position'),play=get('play');
    let k=0,model,timer;
    function draw(){
      const [graphic,heading,body]=model.draw(k,get('repeat-hats')?.checked,get('grid-hats')?.checked);
      const stage=get('scene');
      const before=Object.fromEntries(Array.from(stage.querySelectorAll('[data-piece]'),el=>[el.dataset.piece,el.getBoundingClientRect().left]));
      stage.innerHTML=graphic;
      if(!matchMedia('(prefers-reduced-motion: reduce)').matches){
        stage.querySelectorAll('[data-piece]').forEach(el=>{
          const i=el.dataset.piece;
          if(before[i]===undefined||!el.animate)return;
          const dx=(before[i]-el.getBoundingClientRect().left)*440/stage.querySelector('svg').getBoundingClientRect().width;
          el.animate([{translate:dx+'px 0'},{translate:'0px 0'}],{duration:380,easing:'ease-out'});
        });
      }
      get('result').textContent=heading;
      get('caption').textContent=body;
      slider.value=k;
      const placed=(k+1)+' of '+model.n;
      if(model.cells)slider.setAttribute('aria-label','Hats placed');
      slider.setAttribute('aria-valuetext',placed+(model.cells?' hats placed':''));
      get('counter').textContent=(k+1)+' / '+model.n;
    }
    function stop(){clearInterval(timer);timer=null;play.textContent='Play';get('feedback').setAttribute('aria-live','polite')}
    function reset(){stop();k=0;model=Six[Number(lab.dataset.index)](sel.selectedIndex);slider.max=model.n-1;k=model.initial??0;draw()}
    function move(by){k=(k+by+model.n)%model.n;draw()}
    sel.onchange=reset;
    for(const id of ['repeat-hats','grid-hats'])if(get(id))get(id).onchange=draw;
    slider.oninput=()=>{stop();k=Number(slider.value);draw()};
    get('prev').onclick=()=>{stop();move(-1)};
    get('next').onclick=()=>{stop();move(1)};
    play.onclick=()=>{
      if(timer)return stop();
      play.textContent='Pause';get('feedback').setAttribute('aria-live','off');
      const advance=()=>{move(1);if(model.cells&&k===model.n-1)stop()};
      timer=setInterval(advance,model.cells?Math.max(165,Math.round(9000/model.n)):2300);
      advance();
    };
    if(window.IntersectionObserver)new IntersectionObserver(entries=>{if(!entries[0].isIntersecting&&timer)stop()}).observe(lab);
    document.addEventListener('visibilitychange',()=>{if(document.hidden)stop()});
    reset();get('controls').hidden=false;
    get('copy').hidden=false;
    get('copy').onclick=async()=>{
      const src=get('source');
      try{await navigator.clipboard.writeText(src.textContent);get('copy').textContent='Copied'}
      catch{src.parentElement.open=true;window.getSelection().selectAllChildren(src);get('copy').textContent='Selected for copying'}
    };
    if(window.renderMathInElement)window.renderMathInElement(get('statement'),{throwOnError:false});
  }
}
