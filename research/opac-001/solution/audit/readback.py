"""Read the exact types and dependencies from built Lean environments."""
from pathlib import Path as P
import csv,subprocess,os,sys,collections,re
base=P.cwd();out=base/'log';out.mkdir(exist_ok=True)
groups=collections.defaultdict(dict)
for row in csv.DictReader(open('manuscript/declarations.tsv'),delimiter='\t'):
 groups[row['project']][row['Lean declaration']]=row['source'].removesuffix('.lean')
for kind,items in groups.items():
 if len(sys.argv)>1 and kind not in sys.argv[1:]:continue
 a=base/'construction/anc';b=base/'optimization/anc'
 d={'signed':a/'signed','grid':a/'grid','strip':a,'wires':a/'wires','stored':base/'log/wire-build/OPAC-001-Kernel-10423'}.get(kind,b/kind)
 if kind=='stored' and not d.exists():print('SKIP stored (build it first)');continue
 paths=[d]+([d/'signed'] if kind=='stored' else [a,a/'signed'] if kind=='wires' else [a/'signed'] if kind=='strip' else [b/x for x in ('engine','codecs','partition','optimal')] if kind in ('engine','codecs','alignment') else [])
 env=dict(os.environ,LEAN_PATH=':'.join(str(x) for x in dict.fromkeys(paths)))
 modules=sorted(set(items.values()))
 code='import Lean\n'+''.join('import '+m+'\n' for m in modules)+'''open Lean
set_option pp.fullNames true
set_option pp.proofs true
set_option pp.maxSteps 5000000
set_option maxHeartbeats 0
set_option maxRecDepth 120000
'''
 for nm,mod in sorted(items.items()):
  code+=f'''#check @{nm}
#print axioms {nm}
run_cmd do
  let c ← getConstInfo ``{nm}
  let deps := match c with
    | .thmInfo t => t.value.getUsedConstants
    | .defnInfo t => t.value.getUsedConstants
    | .opaqueInfo t => t.value.getUsedConstants
    | _ => #[]
  IO.println s!"SOURCE {mod}.lean {nm} TYPE {{c.type.getUsedConstants}} BODY {{deps}}"
'''
 src=out/(kind+'-types.lean');src.write_text(code)
 dst=out/(kind+'-types.txt')
 with dst.open('w') as f:
  p=subprocess.run(['lean','-s262144',str(src)],cwd=d,env=env,stdout=f,stderr=f)
 text=dst.read_text()
 if p.returncode or re.search('sorryAx|Lean.trustCompiler|error:',text) or text.count('SOURCE ')!=len(items):
  print('FAIL',kind,[l[:130] for l in text.splitlines() if 'error:' in l][:6]);sys.exit(1)
 print('PASS',kind,len(items),flush=True)
