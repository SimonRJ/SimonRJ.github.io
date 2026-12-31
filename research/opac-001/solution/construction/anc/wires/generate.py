"""Write the row certificates for one size from edges.txt. The Lean kernel checks every row it writes.
usage: generate.py SIZE ROWS_PER_FILE    (run from anc/wires)"""
import ast,sys,pathlib
N,c=int(sys.argv[1]),int(sys.argv[2])
P=pathlib.Path(__file__).resolve().parent
E={}
for line in (P.parent/'edges.txt').read_text().splitlines():
 p,n,r,d=line.split(' ',3)
 if int(n)==N:
  x,ys=ast.literal_eval(d);E[int(r),tuple(x)]=ys;q=int(p)
s='true' if q==7 else 'false'
keys=sorted(E,key=lambda k:(k[0],[-a for a in k[1]]))
def lab(y):return f'({y[0]},{y[1]})'
names=[]
for f in range(0,len(keys),c):
 m=f'Wire{N}_{f//c:02d}';o=['import WireIndex','namespace Logged','open OPAC OPAC.Port OPAC.Port.Direct','set_option maxRecDepth 100000','set_option maxHeartbeats 0']
 for i in range(f,min(f+c,len(keys))):
  r,x=keys[i];ys=E[keys[i]]
  o.append(f'def row{N}_{i} : Row := ({r},{list(x)},[{",".join(map(lab,ys))}])')
  for j,y in enumerate(ys):o.append(f'theorem end{N}_{i}_{j} : signedWire {s} {N} (by simp [good]) {r} ({list(x)},{j})={lab(y)} := by decide +kernel')
  o+=[f'theorem true{N}_{i} : rowTrue {s} {N} (by simp [good]) row{N}_{i} := by',
      f'  change (List.range {len(ys)}).map (fun i => signedWire {s} {N} (by simp [good]) {r} ({list(x)},i))=_',
      f'  rw [show List.range {len(ys)}=[{",".join(map(str,range(len(ys))))}] from rfl]',
      '  simp only [List.map_cons,List.map_nil,'+','.join(f'end{N}_{i}_{j}' for j in range(len(ys)))+f',row{N}_{i}]']
 o+=[f'#print axioms true{N}_{min(f+c,len(keys))-1}','end Logged',''];(P/(m+'.lean')).write_text('\n'.join(o));names.append(m)
R=range(len(keys))
o=[f'import {m}' for m in names]+['namespace Logged','open OPAC OPAC.Port OPAC.Port.Direct','set_option maxRecDepth 100000','set_option maxHeartbeats 0',
 f'def rows{N} : List Row := [{",".join(f"row{N}_{i}" for i in R)}]',
 f'/-- Every stored wire of size {N}, in both directions, is the signed wire. -/',
 f'theorem agrees{N} : Agrees {s} {N} (by simp [good]) tab{N} := by',
 f'  apply assemble rows{N} (by decide +kernel) (by decide +kernel) (by decide +kernel) (by decide +kernel)',
 f'  unfold rows{N}',
 '  simp only [List.forall_mem_cons]',
 f'  exact ⟨{",".join(f"true{N}_{i}" for i in R)},by simp⟩',f'#print axioms agrees{N}','end Logged','']
(P/f'Wires{N}.lean').write_text('\n'.join(o))
print(*names,f'Wires{N}')
