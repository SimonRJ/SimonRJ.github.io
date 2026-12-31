"""Run with Python 3 from audit after executing the Lean review driver."""
from pathlib import Path
import ast,re
computed=dict(ast.literal_eval(l) for l in Path("recalculated.log").read_text().splitlines())
data=dict(re.findall(r'def log(\d+_\d) : Nat := (0x[0-9a-f]+)',Path('../anc/AccessData.lean').read_text()))
assert computed.keys()==data.keys() and len(data)==18
for key,p,k,m in re.findall(r'access(\d+_\d) : reports (\d+) (\d+) \w+ (\d+)',Path('../anc/AccessSummary.lean').read_text()):
 p,k,m=map(int,(p,k,m))
 a=int(data[key],16)
 v=[(a>>(16*i))%65536 for i in range(p*k)]
 expected=[sum(x<m for x in v),sum(x>m for x in v),v.count(k),sum(x>k for x in v)]
 check=[(computed[key]>>(16*i))%65536 for i in range(4)]
 assert check==expected,(key,check,expected)
 print(key,*check)
