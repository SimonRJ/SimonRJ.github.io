# list.py slug... : every sentence, block and formula of a reader with its key, for writing notes
import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,json,threading,http.server,functools,os,re
from playwright.sync_api import sync_playwright
root=ROOT
class H(http.server.SimpleHTTPRequestHandler):
    def log_message(self,*a): pass
srv=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=root)); threading.Thread(target=srv.serve_forever,daemon=True).start()
os.makedirs(f'{WORK}/list',exist_ok=True)
with sync_playwright() as p:
    b=p.chromium.launch()
    for n in sys.argv[1:]:
        c=b.new_context(viewport={'width':1300,'height':900}); pg=c.new_page()
        if 'papers/sentences.js' not in open(f'{root}/read/{n}.html').read(): c.add_init_script(open(f'{root}/assets/papers/sentences.js').read())
        errs=[]; pg.on('pageerror',lambda e:errs.append(str(e)))
        pg.goto(f'http://127.0.0.1:{srv.server_port}/read/{n}.html',wait_until='domcontentloaded')
        try: pg.wait_for_function('window.sentenceList&&/\\d+ of [1-9]/.test(document.querySelector("#ptext").textContent)',timeout=60000)
        except Exception as e: print(n,'no list',errs[:2]); continue
        l=pg.evaluate('({list:window.sentenceList,viz:[...new Set(Object.values(PAPER.x).map(x=>x.viz).filter(Boolean))],pics:Object.fromEntries(Object.entries(PAPER.pics||{}).map(([k,v])=>[k,v.head])),glossary:PAPER.glossary})')
        json.dump(l,open(f'{WORK}/list/{n}.json','w')); s=sum(x['type']=='sentence' for x in l['list'])
        print(n,'sentences',s,'formulas',sum(x['type']=='formula' for x in l['list']),errs[:2])
        c.close()
    b.close()
