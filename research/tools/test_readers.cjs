const {chromium}=require('playwright-core'),{PNG}=require("pngjs");
async function run(){
 const browser=await chromium.launch({executablePath:'/usr/bin/google-chrome',headless:true,args:['--show-scrollbars'],ignoreDefaultArgs:['--hide-scrollbars']});
 const p=await browser.newPage({viewport:{width:1550,height:1830},reducedMotion:'reduce'});
 await p.goto("http://127.0.0.1:8134/read/other-18.html#r2-7");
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
     frame.src=window.PAPER.pdf+'#page='+page+'&toolbar=0&navpanes=0&scrollbar=0&view=Fit';
     host.replaceChildren(frame);
     return [gutter,frame.getBoundingClientRect().width];
   };
   document.body.append(host)
 });
 for(const [w,n,extra] of [[905,2,0],[905,2,20],[905,1,0],[905,9,0],[550,2,0],[1230,2,0],[800,2,0],[905,2,35]]){
  const dims=await p.evaluate(([w,n,e])=>window.pick(w,n,e),[w,n,extra]);
  await p.waitForTimeout(2100);
  const {width,height,data}=PNG.sync.read(await p.screenshot({clip:{x:0,y:0,width:w+88,height:Math.ceil(w*792/612)+80}}));
  const white=(x,y)=>{const idx=4*(width*y+x);return Math.min(data[idx],data[idx+1],data[idx+2])>240}
  const xs=Array.from({length:width},(_,i)=>i).filter(x=>white(x,48)&&x>=16&&x<=w+43);
  const ys=Array.from({length:height},(_,i)=>i).filter(y=>white(52,y)&&y>=16);
  const spans=(pts)=>{let ls=[];for(const z of pts)if(!ls.length||z>ls.at(-1)[1]+1)ls.push([z,z]);else ls.at(-1)[1]=z;return ls.sort(([a,b],[c,d])=>d-c-b+a).slice(0,2).map(([a,b])=>[a-20,b-a+1])};
  console.log('other-18',w,n,extra,'gutter/width',dims, 'actual XY bounds',JSON.stringify([spans(xs),spans(ys)]))
 }
 await browser.close();
}
run().catch(e=>{console.error(String(e));process.exit(1)})
