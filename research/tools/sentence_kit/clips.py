# clips.py slug name[@scene:sec] ... : contact sheet of clip scenes near their end
import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,threading,http.server,functools,io
from playwright.sync_api import sync_playwright
from PIL import Image
root=ROOT
class H(http.server.SimpleHTTPRequestHandler):
    def log_message(self,*a): pass
srv=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=root)); threading.Thread(target=srv.serve_forever,daemon=True).start()
with sync_playwright() as p:
    b=p.chromium.launch(); pg=b.new_page(viewport={'width':1300,'height':1500},device_scale_factor=1.4,reduced_motion='reduce'); errs=[]
    pg.on('pageerror',lambda e:errs.append(str(e)[:300])); pg.on('console',lambda m:errs.append(m.text[:300]) if m.type=='error' else None)
    pg.goto(f'http://127.0.0.1:{srv.server_port}/read/{sys.argv[1]}.html',wait_until='domcontentloaded'); pg.wait_for_function('window.W&&W.clips&&window.PAPER&&window.READER_VIZ&&document.querySelectorAll("#paper [data-r]").length>50',timeout=60000)
    pg.evaluate("window.VZ={};for(const f of READER_VIZ)try{f(VZ,{})}catch(e){};document.body.innerHTML='<div id=t style=\"width:400px;padding:4px\"></div>'")
    ims=[]
    for k in sys.argv[2:]:
        n,_,at=k.partition('@'); sc=pg.evaluate("n=>W.clips[n]?.map(x=>x[0])",n)
        if sc is None: jobs=[None]
        else:
            jobs=[];acc=0
            for i,d in enumerate(sc):
                if at:
                    q,_,u=at.partition(':')
                    if int(q)!=i: acc+=d; continue
                    jobs.append(acc+(float(u) if u else d-.02))
                else: jobs.append(acc+d-.02)
                acc+=d
        for j in jobs:
            r=pg.evaluate("([n,j])=>{const t=document.querySelector('#t');t.replaceChildren();const b=document.createElement('div');t.append(b);if(!VZ[n])return 'missing '+n;VZ[n](b,j===null?undefined:'t'+j)}",[n,j])
            if r: print(r); continue
            pg.wait_for_timeout(120); ims.append(Image.open(io.BytesIO(pg.query_selector('#t').screenshot())).convert('RGB'))
    b.close(); print('errors',errs[:6])
s=.62; ims=[i.resize((int(i.width*s),int(i.height*s))) for i in ims]
w=max(i.width for i in ims); cols=5; rows=[ims[i:i+cols] for i in range(0,len(ims),cols)]
o=Image.new('RGB',(w*cols,sum(max(i.height for i in r) for r in rows)),'white'); y=0
for r in rows:
    for j,i in enumerate(r): o.paste(i,(j*w,y))
    y+=max(i.height for i in r)
o.save(f'{WORK}/sheet.png'); print(o.size)
