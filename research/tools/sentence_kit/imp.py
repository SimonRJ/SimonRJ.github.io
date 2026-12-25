# imp.py slug : turn WORK/n/<slug>.txt (numbered) + WORK/list/<slug>.json into the keyed source
import os; from pathlib import Path; ROOT=str(Path(__file__).resolve().parents[3]); WORK=os.environ.get('EP_WORK','/tmp/explained'); [os.makedirs(f'{WORK}/{d}',exist_ok=True) for d in ('list','n','m')]
import sys,json,re
s=sys.argv[1]; l=json.load(open(f'{WORK}/list/{s}.json')); L=l['list']; viz=set(l['viz'])|{'-'}
out=[];seen={}
for line in open(f'{WORK}/n/{s}.txt'):
    line=line.rstrip('\n')
    m=re.match(r'(\d+) \| (.*)',line)
    if not m:
        if line: out.append(line)
        continue
    i=int(m[1]); assert i not in seen,i; seen[i]=1
    x=L[i]
    out+=['= '+x['key']+' | '+re.sub(r'\s+',' ',x['text'].replace('|','¦'))[:70],m[2]]
sent=' '.join(re.sub(r'\s','',L[i]['text']) for i in seen if L[i]['type']=='sentence')
miss=[i for i,x in enumerate(L) if x['type']!='block' and i not in seen and not (x['type']=='formula' and re.sub(r'\s','',x['text']) in sent) and not re.match(r'\[\d+\]',x['text']) and not (x['type']=='heading' and x['text'] in('block Abstract','block Reference','block References'))]
print('missing',[(i,L[i]['text'][:60]) for i in miss][:20],len(miss))
if miss: out.insert(0,'@partial')
open(f'{ROOT}/research/tools/notes/{s}.txt','w').write('\n'.join(out)+'\n')
