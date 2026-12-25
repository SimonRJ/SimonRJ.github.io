# both.py slug : numbered sentences with the note they have now
import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,json,re
s=sys.argv[1]; d=json.load(open(f'{WORK}/list/{s}.json')); L=d['list']; src=open(f'{ROOT}/research/tools/notes/{s}.txt').read().split('\n')
N={}
for i,l in enumerate(src):
    if l.startswith('= '): N[l[2:].split(' | ')[0].strip()]=src[i+1]
print('PICS',d['viz'])
for i,x in enumerate(L):
    if x['type']!='block' and x['key'] in N:
        r=[c.strip() for c in N[x['key']].split(' | ')]
        print(f"{i}{x['type'][0]} {x['text'].replace('block ','')[:260]}\n   > {r[0]}: {r[1][:120]} [{r[3] if len(r)>3 else ''}]")
