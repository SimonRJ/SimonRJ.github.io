# imp.py slug : turn /tmp/n/<slug>.txt (numbered) + /tmp/list/<slug>.json into the keyed source
import sys,json,re
s=sys.argv[1]; l=json.load(open(f'/tmp/list/{s}.json')); L=l['list']; viz=set(l['viz'])|{'-'}
out=[];seen={}
for line in open(f'/tmp/n/{s}.txt'):
    line=line.rstrip('\n')
    m=re.match(r'(\d+) \| (.*)',line)
    if not m:
        if line: out.append(line)
        continue
    i=int(m[1]); assert i not in seen,i; seen[i]=1
    x=L[i]
    out+=['= '+x['key']+' | '+re.sub(r'\s+',' ',x['text'].replace('|','¦'))[:70],m[2]]
miss=[i for i,x in enumerate(L) if x['type']!='block' and i not in seen and not (x['type']=='heading' and x['text'] in('block Abstract','block Reference','block References'))]
print('missing',[(i,L[i]['text'][:60]) for i in miss][:20],len(miss))
if miss: out.insert(0,'@partial')
open(f'/home/claude/simonrj.github.io/research/tools/notes/{s}.txt','w').write('\n'.join(out)+'\n')
