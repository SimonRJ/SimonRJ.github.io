from generate import go
import json
s=[]
for l in range(190,301,2):
 h=l+2 if l<300 else 10000
 v,c,g,e=go(l/100,h/100,-.11,.11,step=.003)
 if v<=.0002:raise AssertionError((l,v))
 c[0]-=.00005
 c[-1]-=.00005
 a=[round(1e12*x) for x in list(c)+[g,e]]
 s.append([l,h]+a)
 print(l,v,flush=True)
json.dump(s,open('cert.json','w'),indent=1)
