# scan.py slug : every film and scene named in the notes exists, no stray bars, how many notes have no picture, and simple number lines are true
import os,sys,json,re,threading,http.server,functools
from pathlib import Path
from playwright.sync_api import sync_playwright
ROOT=str(Path(__file__).resolve().parents[3])
class H(http.server.SimpleHTTPRequestHandler):
    def log_message(self,*a): pass
srv=http.server.ThreadingHTTPServer(('127.0.0.1',0),functools.partial(H,directory=ROOT)); threading.Thread(target=srv.serve_forever,daemon=True).start()
with sync_playwright() as p:
    b=p.chromium.launch(); pg=b.new_page(viewport={'width':1300,'height':900}); errs=[]; pg.on('pageerror',lambda e:errs.append(str(e)[:200]))
    for s in sys.argv[1:]:
        pg.goto(f'http://127.0.0.1:{srv.server_port}/read/{s}.html',wait_until='domcontentloaded')
        try: pg.wait_for_function('window.sentenceList&&window.SENTENCE_NOTES&&/\\d+ of [1-9]/.test(document.querySelector("#ptext").textContent)',timeout=60000)
        except Exception: print(s,'did not load (no notes yet, or its text comes from arXiv)',errs[:2]); continue
        r=pg.evaluate('''()=>{const V={...(window.VIZ||{})};for(const f of window.READER_VIZ||[])try{f(V,{})}catch(e){}
          const miss={},n=Object.values(SENTENCE_NOTES.n);let none=0,bar=0;
          for(const x of n){const [k,at]=(x[3]||'-').split('@');if(k==='-'){none++;continue}
            if(!V[k]&&!PAPER.pics?.[k])miss[k]=1;else if(window.W?.clips?.[k]&&/^\\d+$/.test(at||'')&&!(+at<W.clips[k].length))miss[k+'@'+at]=1;}
          for(const x of n)if([x[0],x[1],x[2]].some(c=>/^\\s*\\|(\\s|$)|\\s\\|\\s*$/.test(c||'')))bar++;
          const words=n.map(x=>(x[1]+' '+(x[2]||'')).split(/\\s+/).length).sort((a,b)=>a-b);
          return {notes:n.length,medianWords:words[words.length>>1],withoutPicture:none,strayBars:bar,missing:Object.keys(miss),
            steps:n.reduce((a,x)=>a+(x[5]?.w?.length||0),0),extra:n.reduce((a,x)=>a+(x[5]?.p?.length||0),0)}}''')
        print(s,json.dumps(r,ensure_ascii=False),'errors',errs[:3])
    b.close()
