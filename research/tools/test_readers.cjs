'use strict';
const {chromium}=require('playwright-core');
(async()=>{
 const browser=await chromium.launch({executablePath:'/usr/bin/google-chrome',headless:true});
 const issues=[];
 for(const i of [18,11,7,14,16]){
  const tag='other-'+String(i).padStart(2,'0');
  const p=await browser.newPage({viewport:{width:1380,height:900},reducedMotion:'reduce'});
  const errors=[];
  p.on('pageerror',err=>errors.push(err.message.slice(0,100)));
  p.on('response',res=>{if(res.status()>=400)errors.push(res.status()+':'+new URL(res.url()).pathname.slice(0,90))});
  p.on('requestfailed',req=>{if(req.failure().errorText!=='net::ERR_ABORTED')errors.push(req.failure().errorText)});
  try{
   await p.goto('http://127.0.0.1:8134/read/'+tag+'.html',{waitUntil:'domcontentloaded'});
   await p.waitForSelector('.leaf[data-page="1"] :is(.textLayer span,iframe)',{timeout:24000});
   const first=await p.evaluate(()=>[document.querySelectorAll('.leaf[data-page="1"] .textLayer span').length,document.querySelectorAll('iframe').length,window.PAPER.original.pages.length]);
   if(!first[0] && i!==18)errors.push('fallback');
   const xy=await p.evaluate(()=>{
    const pg=document.querySelector('.paper-page'),g=window.PAPER.original.pages[0];
    const [id,boxes]=g.regions[0];
    const [a,b,c,d]=boxes[0];
    pg.scrollIntoView({block:'start',inline:'nearest'});
    const r=pg.getBoundingClientRect();
    return [r.left+r.width*(a+c)/2/g.w,r.top+r.height*(b+d)/2/g.h,id];
   });
   await p.mouse.move(xy[0],xy[1]);
   await p.waitForTimeout(380);
   const hover=await p.locator('.part-line [data-go]').first().getAttribute('data-go',{timeout:1500}).catch(()=>null);
   await p.mouse.click(xy[0],xy[1]);
   const click=await p.locator('.zone.sel').first().getAttribute('data-r',{timeout:1500}).catch(()=>null);
   if (hover!==xy[2]||click!==xy[2])errors.push(['pointer',hover,click,xy]);
   await p.evaluate(()=>{document.getElementById('pageNumber').value=window.PAPER.original.pages.length;document.getElementById('pageNumber').dispatchEvent(new Event('change'))});
   const last='.leaf[data-page="'+first[2]+'"] ';
   await p.waitForSelector(last+':is(.textLayer span,iframe)',{timeout:13000});
   const end=await p.locator(last+'.textLayer span').count();
   if(!end&&i!==18)errors.push('final-page');
   // Exercise the text layer and PDF raster for every original page.
   if(i===18){
    for(let n=1;n<=first[2];n++){
      await p.evaluate(page=>{
        const field=document.getElementById('pageNumber');
        field.value=page;field.dispatchEvent(new Event('change'));
      },n);
      const id='.leaf[data-page="'+n+'"]';
      await p.waitForSelector(id+' iframe',{timeout:7500});
      const ok=await p.evaluate(page=>{
        const leaf=document.querySelector('.leaf[data-page="'+page+'"]');
        const frame=leaf.querySelector('iframe');
        const over=frame.getBoundingClientRect().width-leaf.querySelector('.paper-page').getBoundingClientRect().width;
        return frame.src.includes('#page='+page+'&')&&over>=8&&!!leaf.querySelector('.ink-mark.selected');
      },n);
      if(!ok)errors.push(['native viewer',n]);
    }
   }else{
    let rendered=0;
    for(let n=1;n<=first[2];n++){
      await p.evaluate(page=>{
       const field=document.getElementById('pageNumber');
       field.value=page;field.dispatchEvent(new Event('change'));
      },n);
      const id='.leaf[data-page="'+n+'"]';
      await p.waitForSelector(id+' .textLayer span',{timeout:7500});
      const ok=await p.evaluate(page=>{
       const leaf=document.querySelector('.leaf[data-page="'+page+'"]');
       return !!(leaf.querySelector('canvas')&&leaf.querySelector('.ink-mark.selected')&&leaf.querySelector('.zone.sel'));
      },n);
      if(!ok)errors.push(['missing target',n]);else rendered++;
    }
    if(rendered!==first[2])errors.push('incomplete');
   }
   console.log(tag,'first page spans / native frames / pages',first,'hover',hover,'click',click,'end spans',end,'errors',JSON.stringify(errors));
  }catch(e){errors.push(String(e).split('\n')[0]);console.log(tag,JSON.stringify(errors))}
  if(errors.length)issues.push(tag);
  await p.close();await new Promise(r=>setTimeout(r,3300));
 }
 await browser.close();
 if(issues.length){console.log('Review',issues);process.exitCode=1}
})();
