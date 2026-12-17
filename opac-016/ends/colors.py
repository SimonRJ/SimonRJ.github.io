from math import comb
def colors(r,reverse):
 assert r in [17,18]
 f17=[0,1,8,40,140,364,728,1144,1430,1430,1144,728,364,140,40,8,1,0]
 f18=[0,1,9,45,168,476,1035,1768,2424,2700,2438,1768,1026,476,172,45,8,1,0]
 f=(f17 if r==17 else f18)
 if reverse:f=f[::-1]
 return f
def conf(r,rev):
 skip=1 if r%2 and rev else 2
 f=colors(r,rev)
 return skip-1,f[skip]-1,f[skip+1:r]
