# pics.py slug key[@state] ... : contact sheet of pictures, opened in their panel box; scenes show all frames
import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,threading,http.server,functools,io
from playwright.sync_api import sync_playwright
from PIL import Image
root=ROOT
class H(http.server.SimpleHTTPRequestHandler):
    def log_message(self,*a): pass
srv=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=root)); threading.Thread(target=srv.serve_forever,daemon=True).start()
n=sys.argv[1]
with sync_playwright() as p:
    b=p.chromium.launch(); pg=b.new_page(viewport={'width':1300,'height':1500},reduced_motion='reduce'); errs=[]; pg.on('pageerror',lambda e:errs.append(str(e)[:300])); pg.on('console',lambda m:errs.append(m.text[:300]) if m.type=='error' else None)
    pg.goto(f'http://127.0.0.1:{srv.server_port}/read/{n}.html',wait_until='domcontentloaded')
    pg.wait_for_function('window.sentenceList&&/\\d+ of [1-9]/.test(document.querySelector("#ptext").textContent)',timeout=60000)
    info=pg.evaluate('''()=>{const x=PAPER.x,o={};for(const k in x)if(x[k].viz)(o[x[k].viz]=o[x[k].viz]||[]).push(x[k].at||'');return Object.fromEntries(Object.entries(o).map(([k,v])=>[k,[...new Set(v)].join(',')]))}''')
    print(info)
    ims=[]
    for k in sys.argv[2:]:
        key,_,at=k.partition('@'); last=pg.evaluate('k=>window.paperScenes?.[k]?.last??-1',key)
        for f in ([at] if last<0 else [at] if at else [str(i) for i in range(min(last,7)+1)]):
            pg.evaluate('''([k,a])=>{document.querySelector('#tt')?.remove();const P=PAPER,ks=Object.keys(P.x).filter(i=>P.x[i].viz&&document.querySelector('[data-r="'+i+'"]')),id=ks.find(i=>P.x[i].viz===k)||ks[0];const x=P.x[id],s=x.at,o=x.viz;x.viz=k;x.at=a||undefined;document.querySelector('[data-r="'+id+'"]').click();x.at=s;x.viz=o}''',[key,f]); pg.wait_for_timeout(250)
            el=pg.query_selector('#pshow,.p-show'); im=Image.open(io.BytesIO(el.screenshot())); ims.append(im)
            pg.evaluate("document.querySelector('[data-r=front]')?.click()")
    b.close(); print('errors',errs[:5])
w=max(i.width for i in ims); cols=4; rows=[ims[i:i+cols] for i in range(0,len(ims),cols)]
o=Image.new('RGB',(w*cols,sum(max(i.height for i in r) for r in rows)),'white'); y=0
for r in rows:
    for j,i in enumerate(r): o.paste(i,(j*w,y))
    y+=max(i.height for i in r)
o.save(f'{WORK}/pics.png'); print(o.size)
