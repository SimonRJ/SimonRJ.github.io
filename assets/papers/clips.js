// Short films inside a reader. They use the drawing kit of the solution films (assets/films/kit.js), but their words stand below the
// picture, so they stay readable in the narrow side panel. W.clip(name, title, height, [[seconds, words, paint(g, s)], ...]).
// Words may contain $formulas$. A note can open a clip at a scene: viz@2.
(()=>{
'use strict';
const {K}=window.films,{sum}=K,WIDE=400;
class Clip extends K.Pen{
 constructor(canvas,h){super(canvas,1);this.h=h;this.fit()}
 fit(){const w=this.canvas.clientWidth||WIDE,f=Math.min(4,Math.max(2,w/WIDE*(window.devicePixelRatio||1)));if(this.fine===f&&this.canvas.height===Math.round(this.h*f))return;this.fine=f;this.canvas.width=Math.round(WIDE*f);this.canvas.height=Math.round(this.h*f)}
 start(){const c=this.c;c.setTransform(this.fine,0,0,this.fine,0,0);c.globalAlpha=1;c.clearRect(0,0,WIDE,this.h)}
}
const tex=t=>window.katex?window.katex.renderToString(t,{throwOnError:false,output:'htmlAndMathml'}):t,safe=t=>t.replace(/&/g,'&amp;').replace(/</g,'&lt;');
const rich=t=>{const hold=[];return safe(t.replace(/\$([^$]+)\$/g,(_,m)=>{hold.push(tex(m));return '\x01'+(hold.length-1)+'\x01'})).replace(/\*\*(.+?)\*\*/g,'<b>$1</b>').replace(/\x01(\d+)\x01([.,;:!?)]?)/g,(_,n,p)=>'<span class="nb">'+hold[n]+p+'</span>')};
const calm=()=>matchMedia('(prefers-reduced-motion: reduce)').matches;
W.rich=rich;
W.clips={};
W.clip=(name,title,h,scenes)=>{W.clips[name]=scenes;W.widget(name,title,t=>{
 const box=t.box,starts=scenes.map((_,i)=>sum(scenes.slice(0,i).map(x=>x[0]))),total=sum(scenes.map(x=>x[0]));
 box.classList.add('clip');
 const canvas=document.createElement('canvas');canvas.setAttribute('role','img');canvas.setAttribute('aria-label',title+'. '+scenes.map(x=>x[1].replace(/\$|\*\*/g,'')).join(' '));canvas.style.aspectRatio=WIDE+'/'+h;box.append(canvas);
 const words=document.createElement('p');words.className='clip-words';words.setAttribute('aria-live','off');box.append(words);
 const row=t.row();row.classList.add('clip-row');const back=t.button('‹',()=>jump(-1),row),play=t.button('Play',()=>run(!live),row),on=t.button('›',()=>jump(1),row),bar=document.createElement('input'),count=document.createElement('span');
 back.setAttribute('aria-label','Scene before');on.setAttribute('aria-label','Next scene');Object.assign(bar,{type:'range',min:0,max:total,step:.05,value:0});bar.setAttribute('aria-label','Place in the film');row.append(bar,count);
 const pen=new Clip(canvas,h);let v=0,live=false,last=0,frame=0,now=-1;
 const at=()=>Math.max(0,starts.filter(a=>a<=v+1e-6).length-1);
 function show(){const i=at();pen.fit();pen.start();scenes[i][2](pen,Math.min(v-starts[i],scenes[i][0]));bar.value=v;bar.setAttribute('aria-valuetext','Scene '+(i+1)+' of '+scenes.length);if(i!==now){now=i;words.innerHTML=rich(scenes[i][1]);count.textContent=(i+1)+' / '+scenes.length;back.disabled=i===0;on.disabled=i===scenes.length-1}}
 function tick(ms){if(!live)return;if(!canvas.isConnected||document.hidden)return run(false);v+=Math.min(.1,Math.max(0,ms-last)/1000);last=ms;if(v>=total){v=total;show();run(false);return}show();frame=requestAnimationFrame(tick)}
 function run(yes){cancelAnimationFrame(frame);live=yes;if(yes){if(v>=total)v=0;last=performance.now();frame=requestAnimationFrame(tick)}play.textContent=yes?'Pause':v>=total?'Again':'Play'}
 function jump(d){const i=Math.min(scenes.length-1,Math.max(0,at()+d));v=starts[i];if(!live)v=Math.min(total,starts[i]+(calm()?scenes[i][0]-.01:0));show();if(!live&&!calm())run(true)}
 bar.oninput=()=>{run(false);v=+bar.value;show()};canvas.onclick=()=>run(!live);
 if(t.arg)v=t.arg.startsWith?.('t')?+t.arg.slice(1):starts[Math.min(scenes.length-1,+t.arg||0)];
 // The pictures are drawn again when their size is known.
 if('ResizeObserver' in window)new ResizeObserver(()=>show()).observe(canvas);
 if(calm()){if(!t.arg)v=scenes[0][0]-.01;show()}else{show();if(!t.arg?.startsWith?.('t'))run(true)}
})};
})();
