import os,subprocess,re,sys,shutil,tomllib,concurrent.futures as cf
from pathlib import Path
root=Path('.')
import tempfile
dest=Path(tempfile.mkdtemp(prefix='opac-proof-'))
print('Temporary build directory',dest)
jobs=tomllib.loads((root/'lakefile.toml').read_text())['defaultTargets']
assert jobs==(root/'check.sh').read_text().split('for f in ')[1].split(';')[0].split()
count=sum((root/(j+".lean")).read_text().count("#print axioms") for j in jobs)
subprocess.run(['bash','-n','check.sh'],cwd=root,check=True)
deps={}
for k in jobs:
 src=root/(k+'.lean')
 shutil.copyfile(src,dest/src.name)
 deps[k]=set(re.findall('^import (.*)$',src.read_text(),re.M))&set(jobs)
os.environ['LEAN_PATH']=os.pathsep.join(['.']+[str(Path(x).resolve()) for x in os.environ['LEAN_PATH'].split(os.pathsep) if x and Path(x).resolve()!=root.resolve()])
os.environ['ELAN_TOOLCHAIN']=(root/'lean-toolchain').read_text().strip()
out=subprocess.check_output(['lean','--version'],cwd=dest)
def build(k):
 z=subprocess.run(['lean','-o',k+'.olean',k+'.lean'],cwd=dest,stdout=subprocess.PIPE,stderr=subprocess.STDOUT)
 if z.returncode!=0:
  print(z.stdout.decode()[:1400]); raise RuntimeError(k)
 print('verified',k,flush=True)
 return z.stdout
with cf.ThreadPoolExecutor(max_workers=4) as pool:
 pending=set(jobs)
 done={}
 active={}
 while pending or active:
  for k in jobs:
   if k in pending and deps[k]<=done.keys():
    pending.remove(k);active[pool.submit(build,k)]=k
  assert active
  for job in cf.wait(active,return_when=cf.FIRST_COMPLETED).done:
   done[active.pop(job)]=job.result()
out+=b''.join(done[k]for k in jobs)
(dest/'lean.log').write_bytes(out)
assert out.count(b'depends on axioms')+out.count(b'does not depend on any axioms')==count
for line in out.decode().splitlines()[1:]:
 if line.endswith('does not depend on any axioms'):continue
 assert set(line.split('[')[1][:-1].split(', ')) <= {'Classical.choice','propext','Quot.sound'},line
assert out.count(b'\n')==count+1
assert not any(key in out for key in [b'sorryAx',b'error:',b'warning:'])
assert all((root/(j+'.lean')).read_bytes()==(dest/(j+'.lean')).read_bytes() for j in jobs)
(root/'lean.log').write_bytes(out)
print(len(done),'modules compiled,',count,'printed axiom checks')
