# more.py slug : add the second-pass lines of /tmp/m/<slug>.txt ("N+ text", "N> step | why", "N? question | right | wrong | why", "N~ viz@state", "N= new row", "@s ...") to the notes source
import sys,json,re
s=sys.argv[1]; L=json.load(open(f'/tmp/list/{s}.json'))['list']; f=f'/home/claude/simonrj.github.io/research/tools/notes/{s}.txt'
src=open(f).read().split('\n'); blocks={}; order=[]; head=[]; k=None
for l in src:
    if l.startswith('= '): k=l[2:].split(' | ')[0].strip(); order.append(k); blocks[k]=[l]
    elif k is None: head.append(l)
    elif l: (blocks[k] if l[0]!='@' else head).append(l)
new={}
for l in open(f'/tmp/m/{s}.txt'):
    l=l.rstrip('\n')
    if not l: continue
    if l[0]=='@': head.append(l); continue
    m=re.match(r'(\d+)([+>?~=]) (.*)',l); assert m,l[:80]
    i=int(m[1]); key=L[i]['key']
    if key not in blocks: # a formula standing inside a sentence shares its note
        print('no note for',i,L[i]['text'][:50]); continue
    new.setdefault(key,[]).append((m[2],m[3]))
for key,add in new.items():
    b=blocks[key][:2]
    for t,x in add:
        if t=='=': b[1]=x
        else: b.append(t+' '+x)
    blocks[key]=b
open(f,'w').write('\n'.join([h for h in head if h]+[x for k in order for x in blocks[k]])+'\n')
print(len(new),'of',len(order),'notes extended')
