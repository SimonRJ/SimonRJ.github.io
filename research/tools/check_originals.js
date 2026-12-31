// Checks for the original readers. original_readers.py passes every formula on stdin.
// 1. KaTeX must accept each formula. 2. Every frame of every picture must draw and
// carry a caption, and its labels must stay inside the frame.
'use strict';
const fs=require('fs'),path=require('path'),vm=require('vm');
const ROOT=path.resolve(__dirname,'../..'),katex=require(path.join(ROOT,'assets/katex/katex.min.js'));
const input=JSON.parse(fs.readFileSync(0,'utf8'));let bad=0;
const fail=s=>{bad++;console.log('  '+s)};
function node(tag){
 const n={tag,attrs:{},children:[],style:{},classList:{add(){},remove(){},toggle(){},contains:()=>false},dataset:{},hidden:false,value:'0',
  setAttribute(k,v){n.attrs[k]=String(v)},getAttribute:k=>n.attrs[k],appendChild(c){n.children.push(c);return c},
  append(...c){n.children.push(...c)},prepend(...c){n.children.unshift(...c)},before(){},after(){},remove(){},replaceChildren(...c){n.children=c},
  addEventListener(){},querySelector:()=>node('x'),querySelectorAll:()=>[],closest:()=>null,add(c){n.children.push(c)},focus(){}};
 Object.defineProperty(n,'innerHTML',{get:()=>n.html||'',set(v){n.html=v;n.children=[]}});
 return n;
}
const all=(n,out=[])=>{for(const c of n.children||[])if(c&&c.tag){out.push(c);all(c,out)}return out};
for(const [slug,list] of Object.entries(input)){
 for(const t of list)try{katex.renderToString(t,{throwOnError:true,strict:'ignore',displayMode:t.includes('\\tag{')})}catch(e){fail(slug+': '+e.message.slice(0,160))}
 const doc={createElement:node,createElementNS:(_,t)=>node(t),createTextNode:s=>s,querySelector:()=>({textContent:JSON.stringify({id:slug})}),querySelectorAll:()=>[],getElementById:()=>node('x'),addEventListener(){}};
 const ctx={document:doc,console,Math,Option:function(t,v){const o=node('option');o.textContent=t;o.value=v;return o},setTimeout(){},queueMicrotask(){},setInterval(){},clearInterval(){},clearTimeout(){},matchMedia:()=>({matches:false})};
 ctx.window=ctx;vm.createContext(ctx);
 try{
  for(const f of ['written',slug+'-viz'])vm.runInContext(fs.readFileSync(path.join(ROOT,'assets/papers',f+'.js'),'utf8'),ctx,{filename:f});
 }catch(e){fail(slug+': '+e.stack.split('\n').slice(0,3).join(' '));continue}
 let frames=0;
 for(const [name,s] of Object.entries(ctx.paperScenes))for(let i=0;i<=s.last;i++){
  const svg=node('svg');let cap;
  try{cap=s.draw(i,ctx.W.painter(svg))}catch(e){fail(slug+' '+name+' frame '+i+': '+e.message+' '+(e.stack.split('\n')[1]||''));break}
  frames++;
  if(!cap||/undefined|NaN/.test(cap))fail(slug+' '+name+' frame '+i+': caption '+cap);
  if(cap.length>330)fail(slug+' '+name+' frame '+i+': caption too long');
  const h=s.height||186;
  for(const n of all(svg)){
   const vals=Object.values(n.attrs).join(' ')+(n.textContent||'');
   if(/undefined|NaN/.test(vals)){fail(slug+' '+name+' frame '+i+': bad value in '+n.tag+' '+vals.slice(0,80));break}
   if(n.tag!=='text')continue;
   const t=String(n.textContent),w=t.length*(+n.attrs['font-size']||13)*.56,x=+n.attrs.x,y=+n.attrs.y,a=n.attrs['text-anchor'];
   const l=a==='start'?x:a==='end'?x-w:x-w/2;
   if(l<-14||l+w>334||y<3||y>h-2)fail(slug+' '+name+' frame '+i+': label outside the frame: '+t.slice(0,50));
  }
 }
 const viz={},H={h:(t,a,html)=>{const n=node(t);n.html=html;return n},s:(t,a,p)=>{const n=node(t);p&&p.appendChild(n);return n},alive:()=>false,token:()=>1};
 for(const f of ctx.READER_VIZ||[])f(viz,H);
 for(const [name,f] of Object.entries(viz))try{f(node('div'))}catch(e){fail(slug+' widget '+name+': '+e.message+' '+(e.stack.split('\n')[1]||''))}
 const L=ctx.visualLessons[slug];
 if(!L)fail(slug+': no opening lesson');
 else{
  for(let i=0;i<4;i++)if(!L.steps[i]||!L.art(i))fail(slug+': lesson step '+i);
  if(L.next.length!==3||L.next.some(k=>!ctx.paperScenes[k]&&!viz[k]))fail(slug+': lesson needs three next pictures');
  if(!(L.correct in L.options))fail(slug+': lesson answer');
 }
 console.log(slug+': '+list.length+' formulas, '+Object.keys(ctx.paperScenes).length+' films, '+frames+' frames, '+Object.keys(viz).length+' activities');
}
process.exit(bad?1:0);
