"""Check public paper layout for source-linked readers without storing paper contents."""
import re, json, hashlib, time, urllib.request, os, sys
from pathlib import Path
from xml.etree import ElementTree as ET
import subprocess,tempfile
home=Path('problems/guides')
out=Path('paper-layout')
out.mkdir(exist_ok=True)
for item in sorted(home.glob('other-*.json')):
    rec=json.loads(item.read_text())
    url=rec['pdf']
    if not url.startswith(('https://hexagonmath.org/pdf/','https://arxiv.org/pdf/','https://www.cs.umd.edu/~gasarch/','https://raw.githubusercontent.com/openai/math/')):
        raise ValueError('Unknown source for '+item.stem)
    try:
        if url.startswith('https://arxiv.org/'): time.sleep(4)
        req=urllib.request.Request(url,headers={'User-Agent':'Combinatorics-Library/1.0 (https://simonrj.github.io/)'})
        with urllib.request.urlopen(req,timeout=45) as src:
            raw=src.read(20_000_001)
            cors=src.headers.get('Access-Control-Allow-Origin','none')
        if not raw.startswith(b'%PDF-') or len(raw)>20_000_000: raise ValueError('Expected a PDF of under 20 MB')
        result=subprocess.run(['pdftotext','-bbox-layout','-','-'],input=raw,stdout=subprocess.PIPE,check=True,timeout=20)
        xml = re.sub(rb'[\x00-\x08\x0b\x0c\x0e-\x1f]', b' ', result.stdout)
        print(item.stem,'source',url,'CORS',cors,'content',len(raw),flush=True)
        entries=[]
        for p in ET.fromstring(xml).findall('.//{*}page'):
            words=[]
            for line in p.findall('.//{*}line'):
                w=[]
                for child in line:
                    if child.text:
                        pos=[round(float(child.get(k)),2) for k in ['xMin','yMin','xMax','yMax']]
                        # Word codes are for matching annotation positions only.
                        code=hashlib.sha256(child.text.encode()).hexdigest()[:12]
                        w.append([code,*pos])
                if w: words.append(w)
            entries.append([float(p.get('width')),float(p.get('height')),words])
        print(item.stem,'pages',len(entries),'expected',rec['pages'],'access-control',cors,'bytes',len(raw),flush=True)
        (out/item.name).write_text(json.dumps({'layout':entries,'cors':cors,'sha256':hashlib.sha256(raw).hexdigest()},separators=(',',':')))
    except Exception as e:
        print(item.stem,'unavailable:',str(e)[:140],flush=True)
