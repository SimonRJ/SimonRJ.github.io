const {chromium}=require('playwright-core'),{PNG}=require("pngjs");
async function run(){
 const browser=await chromium.launch({executablePath:'/usr/bin/google-chrome',headless:true,args:['--show-scrollbars'],ignoreDefaultArgs:['--hide-scrollbars']});
 const p=await browser.newPage({viewport:{width:1550,height:1830},reducedMotion:'reduce'});
 // Keep the layout probe independent of third-party manuscripts.
 const origin='http://127.0.0.1:8134';
 const sample=await browser.newPage();
 await sample.setContent('<style>@page{size:letter;margin:0}section+section{break-before:page}section{padding:48pt}</style>'+Array.from({length:9},(_,n)=>'<section>Layout check '+(n+1)+'</section>').join(''));
 const pdf=await sample.pdf({format:'Letter',preferCSSPageSize:true});
 await sample.close();
 if(!pdf.subarray(0,5).equals(Buffer.from('%PDF-'))) throw Error('Missing PDF fixture');
 let loads=0;
 await p.route(origin+'/layout-check.pdf',route=>{loads++;return route.fulfill({contentType:'application/pdf',body:pdf})});
 await p.route(origin+'/layout-check.html',route=>route.fulfill({contentType:'text/html',body:'<!doctype html><body style="height:2500px"></body>'}));
 await p.goto(origin+'/layout-check.html');
 // Measure native borders directly in the automatically rendered viewer.
 // Never save snapshots. Report only the alignment of the page bounds.
 await p.evaluate(()=>{
   const host=document.createElement('div');
   host.id='testHost';
   host.style.cssText='position:fixed;top:20px;left:20px;z-index:9999;background:red;overflow:visible';
   window.pick=(width,page,extra=0)=>{
     host.style.width=width+'px';host.style.height=width*792/612+'px';
     const frame=document.createElement('iframe');
     const gutter=innerWidth-document.documentElement.clientWidth;
     frame.style.cssText='position:absolute;left:-4.5px;top:-4px;width:calc(100% + '+(gutter+9+extra)+'px);height:calc(100% + '+(10+extra)+'px);border:0';
     frame.src='/layout-check.pdf'+'#page='+page+'&toolbar=0&navpanes=0&scrollbar=0&zoom=100';
     host.replaceChildren(frame);
     return [gutter,frame.getBoundingClientRect().width];
   };
   document.body.append(host)
 });
 for(const [w,n,extra] of [[816,2,0],[816,2,3],[816,9,3],[816,1,3],[816,3,4]]){
  const dims=await p.evaluate(([w,n,e])=>window.pick(w,n,e),[w,n,extra]);
  await p.waitForTimeout(2100);
  const {width,height,data}=PNG.sync.read(await p.screenshot({clip:{x:0,y:0,width:w+88,height:Math.ceil(w*792/612)+80}}));
  const white=(x,y)=>{const idx=4*(width*y+x);return Math.min(data[idx],data[idx+1],data[idx+2])>240}
  const xs=Array.from({length:width},(_,i)=>i).filter(x=>white(x,48)&&x>=16&&x<=w+43);
  const ys=Array.from({length:height},(_,i)=>i).filter(y=>white(52,y)&&y>=16);
  const spans=(pts)=>{let ls=[];for(const z of pts)if(!ls.length||z>ls.at(-1)[1]+1)ls.push([z,z]);else ls.at(-1)[1]=z;return ls.sort(([a,b],[c,d])=>d-c-b+a).slice(0,2).map(([a,b])=>[a-20,b-a+1])};
  if(Math.abs(dims[1]-(w+dims[0]+9+extra))>1) throw Error('Unexpected frame width');
  console.log('layout-check',w,n,extra,'gutter/width',dims, 'actual XY bounds',JSON.stringify([spans(xs),spans(ys)]))
 }
 if(!loads)throw Error('Chrome never requested the layout fixture');
 await browser.close();
}
run().catch(e=>{console.error(String(e));process.exit(1)})
