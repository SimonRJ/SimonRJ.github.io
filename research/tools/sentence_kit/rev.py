# rev.py slug [n...] : quality numbers after the new notes, plus screenshots of clicked parts
import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,json,threading,http.server,functools
from playwright.sync_api import sync_playwright
root=ROOT
class H(http.server.SimpleHTTPRequestHandler):
    def log_message(self,*a): pass
srv=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=root)); threading.Thread(target=srv.serve_forever,daemon=True).start()
n=sys.argv[1]; picks=[int(x) for x in sys.argv[2:]]
with sync_playwright() as p:
    b=p.chromium.launch(); pg=b.new_page(viewport={'width':1300,'height':1500})
    errs=[]; pg.on('pageerror',lambda e:errs.append(str(e)))
    pg.goto(f'http://127.0.0.1:{srv.server_port}/read/{n}.html',wait_until='domcontentloaded')
    pg.wait_for_function('window.sentenceList&&/\\d+ of [1-9]/.test(document.querySelector("#ptext").textContent)',timeout=60000)
    r=pg.evaluate('''()=>{const X=PAPER.x,V=new Set(Object.keys(window.VIZ||{}));const el=[...document.querySelectorAll('#paper [data-r]')];
      const own=el.filter(e=>/^note/.test(e.dataset.r)).length,say={};
      const book=window.SENTENCE_NOTES?.n||{},keys=new Set(window.sentenceList.map(l=>l.key));
      const w=Object.values(book).map(x=>(x[1]+' '+(x[2]||'')).split(/\\s+/).length).sort((a,b)=>a-b);
      const bad=[];const d=document.createElement('div');
      for(const [k,x] of Object.entries(book)){for(const s of [x[0],x[1],x[2]||''])for(const m of s.matchAll(/\\$\\$?([^$]+)\\$\\$?/g)){try{katex.render(m[1],d,{throwOnError:true,strict:false})}catch(e){bad.push(k+' '+m[1])}}}
      return {regions:el.length,sentenceNotes:own,book:Object.keys(book).length,unused:Object.keys(book).filter(k=>!keys.has(k)).length,
       unexplained:window.sentenceList.filter(l=>l.type!='block'&&!book[l.key]).map(l=>l.text.slice(0,50)),
       median:w[w.length>>1],min:w[0],noviz:Object.values(book).filter(x=>!x[3]||x[3]=='-').length,
       badviz:[...new Set(Object.values(book).map(x=>x[3]).filter(v=>v&&v!='-'&&!PAPER.pics?.[v]))],bad}}''')
    print('gaps',pg.evaluate('formulaGuide.survey(PAPER)'))
    print(json.dumps(r)[:1500]); print('errors',errs[:3])
    for i in picks:
        k=pg.evaluate(f'''()=>{{const e=document.querySelector('[data-r="note{i}"]');e.scrollIntoView({{block:'center'}});return !!e}}''')
        pg.wait_for_timeout(300); pg.evaluate(f'document.querySelector("[data-r=note{i}]").click()'); pg.wait_for_timeout(1300); pg.screenshot(path=f'{WORK}/r{i}.png')
    b.close()
