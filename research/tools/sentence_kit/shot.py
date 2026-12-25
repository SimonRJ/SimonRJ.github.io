# shot.py slug n ... : click the parts numbered n on a phone and on a wide screen; pictures shot400.png and shot1300.png
import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,threading,http.server,functools
from playwright.sync_api import sync_playwright
root=ROOT
class H(http.server.SimpleHTTPRequestHandler):
    def log_message(self,*a): pass
srv=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=root)); threading.Thread(target=srv.serve_forever,daemon=True).start()
from PIL import Image
with sync_playwright() as p:
    b=p.chromium.launch()
    ims=[]
    for w,h,mob in ((400,860,True),(1300,900,False)):
        pg=b.new_page(viewport={'width':w,'height':h},has_touch=mob,is_mobile=mob); errs=[]; pg.on('pageerror',lambda e:errs.append(str(e)[:200]))
        pg.goto(f'http://127.0.0.1:{srv.server_port}/read/{sys.argv[1]}.html',wait_until='domcontentloaded')
        pg.wait_for_function('window.sentenceList&&/\\d+ of [1-9]/.test(document.querySelector("#ptext").textContent)',timeout=60000)
        for i in sys.argv[2:]:
            ok=pg.evaluate('''i=>{const e=document.querySelector(`[data-r="note${i}"]`);if(!e)return 0;e.scrollIntoView({block:'center'});e.click();return 1}''',i)
            pg.wait_for_timeout(1800); f=f'{WORK}/s{w}_{i}.png'; pg.screenshot(path=f); ims.append(f); 
            if not ok: print('no',i)
        print(w,errs)
    for w in (400,1300):
        L=[Image.open(f) for f in ims if f'/s{w}_' in f]; W=sum(x.width for x in L); im=Image.new('RGB',(W,max(x.height for x in L)),'white'); x=0
        for q in L: im.paste(q,(x,0)); x+=q.width
        im.save(f'{WORK}/shot{w}.png')
