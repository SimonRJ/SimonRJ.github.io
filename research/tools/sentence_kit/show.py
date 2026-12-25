# show.py slug [from to] : numbered sentences, formulas and headings to write notes for
import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,json
s=sys.argv[1]; d=json.load(open(f'{WORK}/list/{s}.json')); L=d['list']; a,b=(int(x) for x in sys.argv[2:4]) if len(sys.argv)>2 else (0,9999)
if a==0: print('PICS',{k:d['pics'].get(k) for k in d['viz']}); print('GLOSS',[(g[0],g[1]) for g in d['glossary']])
for i,x in enumerate(L):
    if a<=i<b and x['type']!='block': print(i,x['type'][0],x['text'].replace('block ',''))
