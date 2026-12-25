import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,json,threading,http.server,functools
from playwright.sync_api import sync_playwright
root=ROOT
class H(http.server.SimpleHTTPRequestHandler):
    def log_message(self,*a): pass
srv=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=root)); threading.Thread(target=srv.serve_forever,daemon=True).start()
with sync_playwright() as p:
    b=p.chromium.launch(); pg=b.new_page(viewport={'width':1300,'height':1500})
    for n in sys.argv[1:]:
        pg.goto(f'http://127.0.0.1:{srv.server_port}/read/{n}.html',wait_until='domcontentloaded')
        pg.wait_for_function('/\\d+ of [1-9]/.test(document.querySelector("#ptext").textContent)',timeout=60000); pg.wait_for_timeout(500)
        print(n,json.dumps(pg.evaluate('''()=>{const X=PAPER.x,L=s=>(s||'').replace(/<[^>]*>/g,' ').split(/\\s+/).filter(Boolean).length;
         const ids=[...new Set([...document.querySelectorAll('#paper [data-r]')].map(e=>e.dataset.r))].map(i=>X[i]).filter(Boolean);
         const med=a=>a.sort((x,y)=>x-y)[a.length>>1];const f={};ids.forEach(x=>Object.keys(x).forEach(k=>f[k]=(f[k]||0)+1));
         const v={};ids.forEach(x=>{if(x.viz)v[JSON.stringify(x.viz).slice(0,30)]=1});
         return {ids:ids.length,say:med(ids.map(x=>L(x.say))),why:med(ids.map(x=>L(x.why))),all:med(ids.map(x=>L([x.say,x.why,x.detail,x.deep].join(' ')))),fields:f,distinctViz:Object.keys(v).length,VIZ:Object.keys(window.VIZ||{}).length}}''')))
    b.close()
