import sys; sys.path.insert(0,'/home/claude/work')
from model import *
H=hook_from_raw(raw_type({13:2})); print('(13^2) last three hook entries:',H[-3:])
# five kernel: raw row of (5^s) vs kernel(t)
def kernel(t):
    return [t,3*t-1]+[4*t+1-2*x for x in range(2,2*t)]+[2,1]
for s in range(2,26):
    E=raw_block(5,s); E=[e for e in E]; 
    while E and E[0]==0: E.pop(0)
    hits=[t for t in range(2,40) if kernel(t)==E or kernel(t)==E[::-1]]
    assert hits==[s],(s,hits)
print('fives kernel identity holds for s=2..25 with t=s')
