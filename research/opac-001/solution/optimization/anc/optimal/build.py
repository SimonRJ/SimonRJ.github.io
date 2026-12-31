import re,subprocess,pathlib,sys
P=pathlib.Path
seen=set()
def build(m):
 if m in seen:return
 seen.add(m)
 f=P(m+'.lean')
 if not f.exists():return
 out=f.with_suffix('.olean')
 deps=[d for d in re.findall('^import (\\w+)',f.read_text(),re.M) if P(d+'.lean').exists()]
 for d in deps:build(d)
 if not out.exists() or max([f.stat().st_mtime]+[P(d+'.olean').stat().st_mtime for d in deps])>out.stat().st_mtime:
  print(m,flush=True)
  subprocess.run(['lean','-o',str(out),str(f)],check=True)
for m in sys.argv[1:]:build(m)
