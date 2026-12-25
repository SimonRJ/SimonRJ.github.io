# panel.py slug headtext ... : phone-size panels, worked steps opened
import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,threading,http.server,functools,io
from playwright.sync_api import sync_playwright
from PIL import Image
root=ROOT
class H(http.server.SimpleHTTPRequestHandler):
    def log_message(self,*a): pass
srv=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=root)); threading.Thread(target=srv.serve_forever,daemon=True).start()
with sync_playwright() as p:
    b=p.chromium.launch(); pg=b.new_page(viewport={'width':400,'height':2600}); errs=[]; pg.on('pageerror',lambda e:errs.append(str(e)[:300]))
    pg.goto(f'http://127.0.0.1:{srv.server_port}/read/{sys.argv[1]}.html',wait_until='domcontentloaded')
    pg.wait_for_function('window.sentenceList&&/\\d+ of [1-9]/.test(document.querySelector("#ptext").textContent)',timeout=60000); ims=[]
    for h in sys.argv[2:]:
        pg.evaluate('''h=>{const x=PAPER.x,e=[...document.querySelectorAll('#paper [data-r]')].find(e=>x[e.dataset.r]?.head===h);e.click()}''',h); pg.wait_for_timeout(500)
        for _ in range(8): pg.evaluate('''()=>{const n=document.querySelector('[data-w=next]');if(n&&n.textContent==='Next step')n.click()}''')
        pg.evaluate('''()=>{document.querySelector('.p-opts button')?.click();const s=document.querySelector('#panel');s.style.cssText='position:static;max-height:none;height:auto;overflow:visible'}'''); pg.wait_for_timeout(700)
        ims.append(Image.open(io.BytesIO(pg.query_selector('#panelIn').screenshot())))
    b.close(); print(errs)
o=Image.new('RGB',(sum(i.width for i in ims),max(i.height for i in ims)),'white'); x=0
for i in ims: o.paste(i,(x,0)); x+=i.width
o.save(f'{WORK}/panel.png'); print(o.size)
