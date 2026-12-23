"""Fetch the attributed CC BY Hexagon edition and check the original document hosts."""
import hashlib, urllib.request
from pathlib import Path
from urllib.parse import urlsplit
import json
out=Path('paper-layout')
out.mkdir(exist_ok=True)
for n in (5,18):
    rec=json.loads(Path(f'problems/guides/other-{n:02d}.json').read_text())
    url=rec['pdf']
    if url not in ['https://hexagonmath.org/pdf/2612.02085v2','https://www.cs.umd.edu/~gasarch/TOPICS/vdw/1132.pdf']:raise ValueError(url)
    req=urllib.request.Request(url,headers={'Origin':'https://simonrj.github.io','User-Agent':'Combinatorics-Library/1.0 (https://simonrj.github.io/)'})
    with urllib.request.urlopen(req,timeout=45) as src:
        raw=src.read(10_000_001)
        print('other-'+str(n),src.status,urlsplit(src.url).hostname,src.headers.get('Access-Control-Allow-Origin'),src.headers.get('Content-Type'),src.headers.get('X-Frame-Options'),src.headers.get('Content-Disposition'),hashlib.sha256(raw).hexdigest())
    if n==5 and raw.startswith(b'%PDF-') and len(raw)<10_000_000:
        (out/'2612.02085v2.pdf').write_bytes(raw)
        (out/'credit.txt').write_text(rec['title']+'\n'+rec['by']+'\n'+rec['href']+'\nCC BY 4.0 · https://creativecommons.org/licenses/by/4.0/ · Original PDF, unchanged.')
