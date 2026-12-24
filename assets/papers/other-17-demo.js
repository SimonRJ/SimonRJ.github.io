'use strict';
window.paperExample = function(box){
  const names='ABCDE', pairs=[];
  for(let i=0;i<5;i++)for(let j=i+1;j<5;j++)pairs.push([i,j]);
  const red='#ae3f39',blue='#215583',ink='#112943';
  let c=pairs.map(([i,j])=>j-i===1||j-i===4);
  function make(tag,parent,txt,cls){
    const e=document.createElement(tag);
    if(cls)e.className=cls;
    e.textContent=txt;
    parent.appendChild(e);
    return e;
  }
  function btn(p,label,fn){
    const e=make('button',p,label);
    e.type='button';
    e.addEventListener('click',()=>{fn();paint()});
    return e;
  }
  make('p',box,'Try flipping AC. Red pairs are solid and blue pairs are dashed.','demo-note');
  const svg=document.createElementNS('http://www.w3.org/2000/svg','svg');
  svg.setAttribute('viewBox','0 0 296 174');
  svg.setAttribute('width','100%');
  svg.setAttribute('role','img');
  box.appendChild(svg);
  const xy=[[91,19],[161,70],[134,151],[48,151],[21,70]];
  function shape(tag,attrs,txt){
    const s=document.createElementNS(svg.namespaceURI,tag);
    for(const k in attrs)s.setAttribute(k,attrs[k]);
    if(txt)s.textContent=txt;
    svg.appendChild(s);
  }
  const row=make('div',box,'','demo-row');
  const keys=pairs.map(([i,j],k)=>btn(row,names[i]+names[j],()=>{c[k]=!c[k]}));
  const report=make('output',box,'');
  report.style.cssText='display:block;margin:10px 0;line-height:1.5';
  report.setAttribute('aria-live','polite');
  const reset=make('div',box,'','demo-row');
  btn(reset,'Pentagon',()=>{c=pairs.map(([i,j])=>j-i===1||j-i===4)});
  btn(reset,'All red',()=>{c.fill(true)});
  function paint(){
    svg.replaceChildren();
    const edge=Array.from({length:5},()=>Array(5).fill(false));
    pairs.forEach(([i,j],k)=>{
      edge[i][j]=edge[j][i]=c[k];
      const [x1,y1]=xy[i],[x2,y2]=xy[j],color=c[k]?red:blue;
      shape('line',{x1,y1,x2,y2,stroke:color,'stroke-width':c[k]?3:2.5,'stroke-dasharray':c[k]?'none':'6 4'});
      keys[k].textContent=names[i]+names[j]+' '+(c[k]?'R':'B');
      keys[k].style.cssText='color:'+color+';background:white;font-weight:600;border:1px '+(c[k]?'solid ':'dashed ')+color;
      keys[k].setAttribute('aria-label','Change '+names[i]+names[j]+' from '+(c[k]?'red to blue':'blue to red'));
    });
    const attr={'text-anchor':'middle','font-size':14,'font-family':'sans-serif',fill:ink};
    shape('text',{...attr,x:239,y:22,'font-weight':'bold'},'Score');
    const scores=xy.map(([x,y],v)=>{
      shape('circle',{cx:x,cy:y,r:14,fill:ink});
      shape('text',{...attr,x,y:y+5,fill:'white'},names[v]);
      let d=edge[v].filter(Boolean).length,p=0,q=0;
      pairs.forEach(([i,j],k)=>{
        if(!c[k]||v===i||v===j)return;
        if(edge[v][i]&&edge[v][j])p++;
        if(!edge[v][i]&&!edge[v][j])q++;
      });
      const s=q-p+d*d-2.5*d;
      shape('text',{...attr,x:208,y:47+v*26},names[v]);
      shape('text',{...attr,x:258,y:47+v*26,'font-weight':'bold'},(s>0?'+':'')+s);
      return {s,d,p,q};
    });
    const {d,p,q,s}=scores[0];
    svg.setAttribute('aria-label','Scores '+scores.map((a,i)=>names[i]+' '+a.s).join(', '));
    report.textContent='At A, d = '+d+', p = '+p+' and q = '+q+'. Its score is '+q+' − '+p+' + '+d+'² − 2.5 × '+d+' = '+s+'. The five scores sum to '+scores.reduce((t,a)=>t+a.s,0)+'.';
  }
  paint();
};
