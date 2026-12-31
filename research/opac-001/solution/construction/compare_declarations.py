"""Run on the two extracted project roots after their builds. Python 3.10 or later.
A third argument lists groups, for example signed,grid,strip,wires. Without it all groups of both papers run."""
import sys,re,subprocess,os
from pathlib import Path as P
a,b=map(lambda p:P(p).resolve()/'anc',sys.argv[1:3])
src=(b/'partition'/'CheckDeps.lean').read_text()
body=src[src.index('open Lean in'):]
only=set(sys.argv[3].split(',')) if len(sys.argv)>3 else None
for kind,d in [('signed',a/'signed'),('grid',a/'grid'),('strip',a),('wires',a/'wires'),('optimal',b/'optimal'),('partition',b/'partition'),('codecs',b/'codecs'),('engine',b/'engine'),('alignment',b/'alignment')]:
 if only is not None and kind not in only:continue
 if kind=='partition':names=src.split('String.splitOn "')[1].split('"')[0].split()
 elif kind=='grid':names=(d/'modules').read_text().split()
 else:names=sorted(f.stem for f in d.glob('*.lean') if f.stem not in {'AuditAll','ReadBack','Base3','Real','Ar','EntryPoints'})
 for n in names:
  assert (d/(n+'.olean')).exists(),n
  assert not re.search(r'\b(sorry|admit|sorryAx|native_decide)\b', (d/(n+'.lean')).read_text()),n
 code='import Lean\n'+''.join(f'import {n}\n' for n in names)+re.sub('String.splitOn "[^"]+"','String.splitOn "'+' '.join(names)+'"',body,count=1)
 (d/'AuditAll.lean').write_text(code)
 env=dict(os.environ,LEAN_PATH='.:signed' if kind=='strip' else '.:..:../signed' if kind=='wires' else '.:../partition:../optimal' if kind=='codecs' else '.:../codecs:../partition:../optimal' if kind=='engine' else '.:../engine:../codecs:../partition:../optimal' if kind=='alignment' else '.',LEAN_NUM_THREADS='1')
 with open(kind+'-declarations.tsv','w') as o:
  subprocess.run(['lean','-s262144','AuditAll.lean'],cwd=d,env=env,stdout=o,stderr=o,check=True)
 last=P(kind+'-declarations.tsv').read_text().strip().splitlines()[-1]
 assert last.startswith('PASS '+str(len(names))+' modules'),last
 print(kind,last,flush=True)
