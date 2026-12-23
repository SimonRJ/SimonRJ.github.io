"""The OPAC-001 solution film, and a new ending for the question film.

    python3 research/tools/films/opac001.py --preview     # contact sheet in /tmp
    python3 research/tools/films/opac001.py --frame 30    # one frame in /tmp
    python3 research/tools/films/opac001.py               # render the solution film
    python3 research/tools/films/opac001.py --ending OLD  # repaint the last scene of the question film

It uses the drawing helpers and colours in film.py. The wires, the accepted
pairs and the two circles are the output of the Lean functions
OPAC.Port.labelledMatch and OPAC.Port.Direct.turn5/turn7 at sizes 9 and 5.
opac001_check.py recalculates every other number on screen from the rules in the paper.
"""
import argparse, subprocess, sys
from math import *
import film
from film import *

LENGTH = 120
NAME = 'opac-001-solution'
A = [(7,2),(5,1,1,1,1),(4,3,1,1),(4,2,2,1),(3,3,3),(2,2,1,1,1,1,1)]
B = [(8,1),(5,2,1,1),(4,3,2),(4,4,1),(2,2,2,1,1,1),(3,1,1,1,1,1,1)]
# WIRE[row][ticket] = (column, ticket): the signed walk from rank class 0 to 1 at size 9.
WIRE = [[(0,2),(1,3),(0,0),(2,2),(1,1)],[(4,0),(5,3),(1,0),(0,4),(1,2)],[(2,1),(3,2),(2,0),(3,4),(3,1)],
        [(5,1),(4,3),(4,1),(4,2),(4,4)],[(2,3),(0,3),(3,0),(1,4),(2,4)],[(5,2),(3,3),(5,4),(0,1),(5,0)]]
FIVE = [(7,2),(8,1),(6,1,1,1),(3,2,2,1,1),(4,2,1,1,1)]
SEVEN = [(3,1,1),(3,2),(4,1),(1,1,1,1,1),(5,),(2,1,1,1),(2,2,1)]
HOURS = (GREEN,CYAN,BLUE,PURPLE,ORANGE)


def rank(x): return x[0]-len(x)
def check():
    """Everything drawn below has to be true."""
    assert sorted(w for r in WIRE for w in r) == [(c,i) for c in range(6) for i in range(5)]
    assert all(rank(x)%5==0 and sum(x)==9 for x in A) and all(rank(x)%5==1 and sum(x)==9 for x in B)
    for p,c in ((5,FIVE),(7,SEVEN)):
        assert [rank(x)%p for x in c] == list(range(p)) and len({sum(x) for x in c}) == 1
    back = {w:(r,i) for r in range(6) for i,w in enumerate(WIRE[r])}
    pairs = {}
    for c in range(6):
        i = next((i for i in range(5) if back[c,i][1]==0), None)
        if i is not None: pairs[back[c,i][0]] = c
    assert pairs == {0:0,1:4,2:2,3:5}
    for start,end in ((4,3),(5,1)):
        c,i = WIRE[start][0]
        while c in pairs.values():
            c,i = WIRE[next(r for r in pairs if pairs[r]==c)][i]
        assert c == end
    assert [rank(x)%5 for x in STRIP] == list(range(5)) and [x%5 for x in WAY2] == list(range(5))
    assert SURVIVE == [sum(x[0] <= 9-k for x in B) for k in range(8)]
    assert sorted(r for rs,_ in TILES for r in rs) == sorted(rank(x) for x in parts(9)) and sum(c for _,c in TILES) == 72
    for rs,c in TILES:
        q = sorted(rs, key=lambda r: r%5); assert sum(abs(q[(i+1)%5]-q[i]) for i in range(5)) == c
    assert all(sum(i-2 for i in range(5) if w[i]) == v and sum(w) == 3 for w,v in TRIPLES)
    return pairs


def dots(x, y, shape, s=20, color=CYAN, a=1, center=True, show=1):
    """The dots of a partition. (x, y) is the middle of the picture."""
    if center:
        x -= (shape[0]-1)*s/2; y -= (len(shape)-1)*s/2
    for r,n in enumerate(shape):
        for c in range(n):
            dot(x+c*s, y+r*s, s*.4, color, a*show)


def words(shape): return ' + '.join(map(str,shape))


def ring(cx, cy, R, cycle, t, start, s=17, out=78, marks=True, colours=None, hours=True, size=40):
    p = len(cycle)
    at = [(cx+R*sin(k*tau/p), cy-R*cos(k*tau/p)) for k in range(p)]
    for k,shape in enumerate(cycle):
        q = smooth(t, start+.28*k, .5)
        ang = k*tau/p
        w,h = shape[0]*s/2, len(shape)*s/2
        # Far enough from the ring for the whole picture to clear it.
        d = R+out*.45+abs(sin(ang))*w+abs(cos(ang))*h
        dots(cx+d*sin(ang), cy-d*cos(ang), shape, s, colours[k] if colours else CYAN, q)
        if hours: text(cx+(R-46)*sin(ang), cy-(R-46)*cos(ang), k, size, GREEN, q, 'math')
        if marks: dot(*at[k], 8, WHITE, q)
    return at


def arc_step(cx, cy, R, p, k, t, start, color=GOLD, dur=.7, w=6):
    q = smooth(t, start, dur)
    if q <= 0: return
    a0, a1 = k*tau/p-pi/2+.05, (k+1)*tau/p-pi/2-.07
    arc(cx, cy, R, a0, a1, color, w, p=q)
    if q > .97:
        x,y = cx+R*cos(a1), cy+R*sin(a1)
        arrow(x+20*sin(a1), y-20*cos(a1), x-6*sin(a1), y+6*cos(a1), color, w, head=24)


ROWS = [112+124*i for i in range(6)]
LX, RX = 600, 1400
def ticket(side, r, i): return ((LX+75) if side==0 else (RX-75), ROWS[r]+(i-2)*19)
def curve(p, q, color, w, a, k):
    """A smooth wire between two tickets, drawn up to the share k."""
    if a <= 0 or k <= 0: return
    pts = []
    for j in range(41):
        u = j/40
        pts.append((lerp(p[0],q[0],u), lerp(p[1],q[1],u*u*(3-2*u))))
    path(pts, color, w, a, p=k)


TITLE = 4.6
CAPS = [
    (0, 'OPAC-001 is solved. One paper gives three different ways\nto do it, and then goes further.'),
    (4.8, 'Score each partition: biggest row − number of rows. On a five-hour\nclock, every hour holds equally many partitions of 4, 9, 14, …'),
    (13.5, 'The question: find a rule that moves every partition one hour on,\nso that five steps bring it home. Here is one circle for 9.'),
    (21.5, 'Way 1: tickets. Every partition gets five. A walk through plus\nand minus signs joins each ticket to one in the next hour.'),
    (29.5, 'Ticket 0 makes an offer and the lowest ticket reached says yes.\nRefused? Go back along the accepted pair and walk on.'),
    (39, 'Flipping the dots swaps hours 1 and 4, and hours 2 and 3.\nThat mirror closes every circle. Seven hours work too.'),
    (46, 'Way 2: counting. Trace the edge of the dots, one step at a time.\nThe new partition is built as an edge too.'),
    (53, 'At each step, count the partitions that can still be finished.\nThe counts choose the way until one partner is left.'),
    (60.5, 'Way 3: sliding. Move two or three dots between the top row and\nthe first column. This circle needs nothing else.'),
    (68.5, 'Sliding alone moves 83% of the partitions of 54, and 99% of\nthose of 254. The rest still use the tickets.'),
    (75.5, 'Next question: how far must the scores jump? Add up every jump\nin Way 2’s circles for 9 and the total is 108.'),
    (83, 'The paper finds the best circles. Sort the 30 scores into these\nsix sets. The total is 72, the least any mirrored circles can have.'),
    (91.5, 'This grows into a general theory. Take any finite collection with\nwhole-number scores and a mirror: one test says if tidy circles exist.'),
    (99.5, 'It gives answers for rows of 0s and 1s, and for another partition\nscore, the crank. It also helps show what some circles cannot do.'),
    (107.5, 'Lean, a proof-checking program, confirmed the circle rules of all\nthree ways. The paper is a preprint and has not been refereed.'),
    (113.5, 'Still open: one slide that works for every partition,\nand the exact cost when the test says no.'),
]
AT = [a for a,_ in CAPS]
SURVIVE = [6,6,5,5,5,4,2,1]                       # hour-1 partitions of 9 with biggest row at most 9, 8, ..., 2
STRIP = [(5,1,1,1,1),(3,)+(1,)*6,(6,1,1,1),(4,)+(1,)*5,(7,1,1)]
WAY2 = [5,-4,-8,-2,-6]                            # the scores round the Way 2 circle of 7 + 2
SHARE = [(4,0.0),(14,59.26),(24,65.71),(34,73.96),(44,78.97),(54,83.18),(64,86.65),(74,89.16),(84,91.16),(94,92.73),
         (104,93.96),(114,94.94),(124,95.72),(134,96.36),(144,96.89),(154,97.32),(164,97.69),(174,97.99),(184,98.25),
         (194,98.47),(204,98.66),(214,98.83),(224,98.97),(234,99.09),(244,99.19),(254,99.28),(264,99.36),(274,99.43),
         (284,99.49),(294,99.55),(304,99.59)]
TILES = [((-4,-3,-2,-1,0),8),((-2,-1,0,1,2),8),((0,1,2,3,4),8),((-8,-6,-5,-4,-2),16),((-3,-1,0,1,3),16),((2,4,5,6,8),16)]
TRIPLES = [((0,1,1,1,0),0),((0,1,1,0,1),1),((1,1,1,0,0),-3),((0,0,1,1,1),3),((1,0,1,1,0),-1)]


def minus(n): return str(n).replace('-','−')


def stage(t, n, last=False):
    """Fade scene n in and out. Returns the time since it began, or None outside it."""
    a, b = max(AT[n], TITLE), AT[n+1] if n+1 < len(AT) else LENGTH
    if not a <= t < b: return None
    film._ALPHA = smooth(t, a, .36)*(1 if last else 1-smooth(t, b-.32, .32))
    return t-a


def chip(s, a=1, color=GOLD): text(48, 40, s, 40, color, a, 'bold', align='left')


def draw(t):
    for n,f in enumerate((recap, circle_for_nine, None, None, mirror, edges, counting, sliding, share, jumps, tiles, theory, uses, checked, ending_card), 1):
        if n in (3,4):
            # The ticket picture stays up through both of its captions.
            if AT[3] <= t < AT[5]:
                film._ALPHA = smooth(t, AT[3], .36)*(1-smooth(t, AT[5]-.32, .32))
                tickets(t-AT[3]); return
            continue
        u = stage(t, n, n == len(CAPS)-1)
        if u is not None: f(u); return


def recap(u):
    x = 420
    dots(x, 330, (5,2,1,1), 54, CYAN, smooth(u,.1,.6))
    q = smooth(u, 1.0, .6)
    rect(x, 330-81, 5*54+4, 58, GOLD, 4, q, r=24)
    rect(x-108, 330, 58, 4*54+4, ORANGE, 4, smooth(u,1.7,.6), r=24)
    text(x, 165, 'biggest row 5', 46, GOLD, q)
    text(x, 520, '4 rows', 46, ORANGE, smooth(u,1.7,.6))
    text(x, 640, 'score = 5 − 4 = 1', 66, WHITE, smooth(u,2.5,.6))
    text(x, 735, 'hour 1', 56, GREEN, smooth(u,3.1,.6))
    text(1330, 95, 'The 30 partitions of 9', 50, GRAY, smooth(u,3.3,.5))
    for h in range(5):
        cx = 1330+(h-2)*210
        a = smooth(u, 3.4+.2*h, .5)
        rect(cx, 455, 188, 560, DIM, 3, a, r=18)
        text(cx, 215, 'hour '+str(h), 40, GREEN, a)
        for j,shape in enumerate(CLASS[h]):
            mine = shape == (5,2,1,1)
            dots(cx+(-44 if j%2==0 else 44), 325+165*(j//2), shape, 10.5, GOLD if mine else CYAN, a*smooth(u,3.7+.2*h+.07*j,.4))
        text(cx, 790, 6, 62, GOLD, smooth(u,5.3+.16*h,.5), 'math')


def circle_for_nine(u):
    cx,cy,R = 545,445,205
    circle(cx, cy, R, DIM, 3, 1, p=smooth(u,.1,.7))
    ring(cx, cy, R, FIVE, u, .2, 22)
    for k in range(5): arc_step(cx, cy, R, 5, k, u, 1.5+.65*k, dur=.6)
    if u > 5:
        ang = (u-5)/3*tau-pi/2
        dot(cx+R*cos(ang), cy+R*sin(ang), 17, GOLD, smooth(u,5,.3), WHITE)
    text(1420, 170, 'one step', 46, GRAY, smooth(u,1.3,.5))
    for k in range(5):
        q = smooth(u, 1.5+.65*k, .5); y = 265+92*k
        text(1290, y, words(FIVE[k]), 50, WHITE, q, 'math', align='right', maxw=560)
        text(1350, y, 'score', 40, GRAY, q, align='left')
        text(1530, y, minus(rank(FIVE[k])), 52, GOLD, q, 'math')
        text(1600, y, 'hour '+str(k), 44, GREEN, q, align='left')
    text(1420, 770, 'five steps bring it home', 50, GOLD, smooth(u,5.1,.6))


def tickets(u):
    """All thirty wires, the offers, then the two refused partitions walk on. The change of caption is at SECOND."""
    SECOND = AT[4]-AT[3]
    chip('Way 1')
    text(LX-190, 40, 'hour 0', 46, GREEN); text(RX+190, 40, 'hour 1', 46, GREEN)
    pairs = {0:0,1:4,2:2,3:5}
    S, Y, B, W = SECOND, SECOND+2.0, SECOND+4.5, SECOND+7.4   # offers, answers, walking back, the end
    for r in range(6):
        for side,shape in ((0,A[r]),(1,globals()['B'][r])):
            a = smooth(u, .1+.1*r, .5)
            done = side==0 and r in pairs or side==1 and r in pairs.values()
            dim = 1-.62*smooth(u,B,.5)*(1-smooth(u,W,.5))*(done and r != 2)
            dots((LX-190) if side==0 else (RX+190), ROWS[r], shape, 15, CYAN, a*dim)
            for i in range(5):
                x,y = ticket(side, r, i)
                dot(x, y, 7.5, GOLD if i==0 and side==0 else WHITE, smooth(u,.8+.08*r+.04*i,.35)*dim)
    for x in (LX+75, RX-75): text(x, 850, 'tickets 0 to 4', 40, GRAY, smooth(u,1.2,.5)*(1-smooth(u,S-.2,.4)))
    for r in range(6):
        for i,(c,j) in enumerate(WIRE[r]):
            k = smooth(u, 2.1+.5*r+.09*i, .9)
            low = smooth(u, S, .5)
            if i: curve(ticket(0,r,i), ticket(1,c,j), GRAY, 2.5, .62-.5*low, k); continue
            ok = pairs.get(r)==c
            yes = smooth(u, Y+.3*r, .5)
            curve(ticket(0,r,0), ticket(1,c,j), GRAY, 2.5, .62*(1-low), k)
            fadeout = 1-smooth(u,B,.5)*(0 if r==2 else .8 if ok else 1)
            curve(ticket(0,r,0), ticket(1,c,j), GOLD if yes < .5 else GREEN if ok else RED, 6, fadeout, smooth(u, S+.2+.22*r, .8))
            if yes > 0:
                text(LX-8, ROWS[r], '✓' if ok else '✗', 52, GREEN if ok else RED, yes*(1-smooth(u,B,.4)*(not ok)), 'fallback')
    if u > B:
        # (3,3,3) reaches 4+3+2 on ticket 3. Go back to its partner 4+3+1+1 on the same ticket, then on.
        legs = [(ticket(0,4,0),ticket(1,2,3)),(ticket(1,2,3),ticket(0,2,3)),(ticket(0,2,3),ticket(1,3,4))]
        for n,(p,q) in enumerate(legs):
            curve(p, q, (GOLD,ORANGE,GOLD)[n], 7, 1-.8*smooth(u,W,.5), smooth(u,B+.3+.8*n,.7))
        text(1000, 855, 'forward, back, forward', 42, ORANGE, smooth(u,B+.6,.4)*(1-smooth(u,W-.3,.3)))
        for n,r in enumerate((4,5)): text(LX-8, ROWS[r], '✓', 52, GREEN, smooth(u, B+2.6+.25*n, .4), 'fallback')
        for n,(r,c) in enumerate(sorted({**pairs,4:3,5:1}.items())):
            curve((LX+75,ROWS[r]), (RX-75,ROWS[c]), GREEN, 6, 1, smooth(u, W+.09*n, .6))
        text(1000, 855, 'six partners', 46, GREEN, smooth(u,W+.4,.4))


def mirror(u):
    chip('Way 1')
    cx,cy,R = 590,440,190
    circle(cx, cy, R, DIM, 3)
    ring(cx, cy, R, FIVE, u, -1.5, 20, colours=(CYAN,CYAN,CYAN,ORANGE,ORANGE))
    for k,(st,col) in enumerate(((.4,CYAN),(1.0,CYAN),(3.0,GOLD),(2.4,ORANGE),(1.9,ORANGE))): arc_step(cx, cy, R, 5, k, u, st, col, .55)
    q = smooth(u, 1.5, .5)
    line(cx, cy-R+75, cx, cy+R+120, WHITE, 3, q*.8, dash=True)
    text(cx+20, cy+R+118, 'mirror', 42, WHITE, q, align='left')
    a = smooth(u, 2.6, .5)
    text(1390, 130, 'and with a seven-hour clock', 50, WHITE, a)
    circle(1390, 490, 165, DIM, 3, a)
    ring(1390, 490, 165, SEVEN, u, 1.9, 19, size=36)
    for k in range(7): arc_step(1390, 490, 165, 7, k, u, 3.4+.32*k, dur=.4)


def edge_path(shape, x, y, s, wide=9):
    """The outline of a partition as a walk: left when the next row is shorter, down along each row."""
    pts, b = [(x+wide*s, y)], wide
    for r,n in enumerate(shape):
        while b > n: b -= 1; pts.append((x+b*s, y+r*s))
        pts.append((x+b*s, y+(r+1)*s))
    while b: b -= 1; pts.append((x+b*s, y+len(shape)*s))
    return pts


def block(shape, x, y, s, color=CYAN, a=1, show=99):
    """Dots inside the cells of a grid whose top left corner is (x, y)."""
    n = 0
    for r,w in enumerate(shape):
        for c in range(w):
            n += 1
            if n <= show: dot(x+(c+.5)*s, y+(r+.5)*s, s*.36, color, a)


def walk(pts, k, color, w=8):
    path(pts, color, w, 1, p=k)
    if k <= 0: return
    n = k*(len(pts)-1); i = min(int(n), len(pts)-2); f = n-i
    dot(lerp(pts[i][0],pts[i+1][0],f), lerp(pts[i][1],pts[i+1][1],f), 14, color, 1, WHITE)


def edges(u):
    chip('Way 2')
    s, x0, y0 = 62, 180, 300
    block((7,2), x0, y0, s, CYAN, smooth(u,.1,.6))
    line(x0, y0, x0+9*s, y0, DIM, 3, smooth(u,.1,.5)); line(x0, y0, x0, y0+6*s, DIM, 3, smooth(u,.1,.5))
    text(x0+4.5*s, 215, '7 + 2', 60, WHITE, smooth(u,.2,.6), 'math')
    walk(edge_path((7,2), x0, y0, s), linear(u, .9, 2.6), GOLD)
    text(x0+4.5*s, 560, 'read the edge', 46, GOLD, smooth(u,1.2,.5))
    arrow(860, 425, 1010, 425, GOLD, 7, smooth(u,3.4,.4), smooth(u,3.4,.6), 28)
    x1, y1 = 1150, 300
    text(x1+4.5*s, 215, '?', 74, WHITE, smooth(u,3.5,.5), 'bold')
    line(x1, y1, x1+9*s, y1, DIM, 3, smooth(u,3.5,.5)); line(x1, y1, x1, y1+6*s, DIM, 3, smooth(u,3.5,.5))
    walk(edge_path((2,2,2,1,1,1), x1, y1, s), linear(u, 4.0, 2.4), GREEN)
    text(x1+6.1*s, 560, 'build a new edge', 46, GREEN, smooth(u,4.2,.5))


def counting(u):
    chip('Way 2')
    text(960, 70, 'the partitions in hour 1', 46, GREEN, smooth(u,.1,.5))
    s = 28
    k = 0 if u < 1.5 else min(7, 1+int((u-1.5)/.5))
    slide = 0
    for n in range(7): slide += smooth(u, 1.5+.5*n, .32)
    order = sorted(B, reverse=True)
    for n,shape in enumerate(order):
        cx = 215+298*n; x, y = cx-4.5*s, 215
        out = smooth(u, 1.5+.5*(9-shape[0]), .35) if shape[0] > 2 else 0
        last = shape == (2,2,2,1,1,1)
        glow = smooth(u, 5.2, .5) if last else 0
        a = smooth(u, .15+.12*n, .5)
        rect(cx, 325, 284, 300, GREEN if glow > .5 else DIM, 3+3*glow, a*(1-.55*out), r=18)
        block(shape, x, y, s, GREEN if glow > .5 else CYAN, a*(1-.78*out))
        wall = x+(9-slide)*s
        line(wall, y-20, wall, y+7*s+12, GOLD, 5, a*smooth(u,.9,.4)*(1-.7*out))
    text(960, 610, 'the edge steps left, and partitions that are too wide drop out', 42, GOLD, smooth(u,1.0,.5)*(1-smooth(u,5.1,.3)))
    text(960, 850, 'this way starts from knowing that every hour holds equally many', 38, GRAY, smooth(u,5.7,.4))
    text(780, 750, 'still possible', 50, GRAY, smooth(u,1.0,.5), align='right')
    for n in range(k+1):
        q = smooth(u, 1.2 if n == 0 else 1.5+.5*(n-1)+.1, .3)
        text(850+88*n, 750, SURVIVE[n], 76, GREEN if n == 7 else GOLD, q, 'math')
    text(960, 600, '7 + 2  goes to  2 + 2 + 2 + 1 + 1 + 1', 58, GREEN, smooth(u,5.4,.5), 'math')


def hook_dots(a0, a1, q, x, y, s, base=CYAN):
    """A hook with 9 dots. The arm goes from a0 to a1 dots as q goes from 0 to 1; those that move are orange."""
    dot(x, y, s*.4, base)
    lo = min(a0,a1); b0, b1 = 8-a0, 8-a1
    for i in range(1, lo+1): dot(x+i*s, y, s*.4, base)
    for i in range(1, min(b0,b1)+1): dot(x, y+i*s, s*.4, base)
    m = abs(a1-a0)
    for i in range(m):
        arm = (x+(lo+1+i)*s, y); leg = (x, y+(min(b0,b1)+m-i)*s)
        p,r = (arm,leg) if a1 < a0 else (leg,arm)
        z = smooth(q, .12*i, 1-.12*(m-1))
        bend = sin(pi*z)*70
        dot(lerp(p[0],r[0],z)+bend, lerp(p[1],r[1],z)+bend, s*.4, ORANGE)


def sliding(u):
    chip('Way 3')
    n = max(0, min(5, int((u-1.0)/1.3)))
    q = smooth((u-1.0)-1.3*n, .1, .85) if u > 1.0 and n < 5 else 0
    arm = [len(x) and x[0]-1 for x in STRIP]
    i = n%5; k = (n+1)%5
    hook_dots(arm[i], arm[k] if n < 5 else arm[i], q, 190, 190, 72)
    now = k if q > .6 else i
    text(700, 560, 'score '+minus(rank(STRIP[now])), 64, GOLD); text(700, 650, 'hour '+str(now), 60, GREEN)
    if n < 5 and u > 1.0: text(700, 740, 'slide '+str(abs(arm[k]-arm[i])), 48, ORANGE, smooth(q,.02,.2)*(1-smooth(q,.9,.1)))
    cx,cy,R = 1410,440,180
    circle(cx, cy, R, DIM, 3, smooth(u,.1,.5))
    ring(cx, cy, R, STRIP, u, .1, 17, size=40)
    for j in range(5): arc_step(cx, cy, R, 5, j, u, 1.1+1.3*j, dur=.85)
    ang = (now)*tau/5-pi/2
    dot(cx+R*cos(ang), cy+R*sin(ang), 17, GOLD, smooth(u,.6,.4), WHITE)


def share(u):
    chip('Way 3')
    x0,x1,y0,y1 = 330,1640,770,150
    X = lambda n: x0+(x1-x0)*n/304
    Y = lambda v: y0-(y0-y1)*v/100
    a = smooth(u,.1,.5)
    for v in (0,50,100):
        line(x0, Y(v), x1, Y(v), DIM, 2 if v else 4, a*(.6 if v else 1)); text(x0-25, Y(v), str(v)+'%', 40, GRAY, a, align='right')
    for n in (54,104,154,204,254,304): text(X(n), y0+42, n, 38, GRAY, a, 'math')
    text(960, 95, 'share moved by sliding alone climbs towards 100%', 46, WHITE, a)
    text(x0+95, y0+42, 'size', 38, GRAY, a)
    k = linear(u, .8, 3.4)*(len(SHARE)+.5)
    for i,(n,v) in enumerate(SHARE):
        q = smooth(k, i-.5, .8)
        rect(X(n), (Y(0)+Y(v*q))/2, 26, Y(0)-Y(v*q), None, 0, .85*q, fill=CYAN)
    for n,v,st,s in ((54,83.18,1.6,'83%'),(254,99.28,3.9,'99%')):
        q = smooth(u, st, .4)
        rect(X(n), (Y(0)+Y(v))/2, 26, Y(0)-Y(v), None, 0, q, fill=GOLD)
        rect(X(n), 455, 160, 92, GOLD, 4, q, fill=BG, r=16)
        text(X(n), 455, s, 60, GOLD, q, 'bold')


SX = lambda r: 960+92*r
def number_line(y, a=1):
    line(SX(-8.6), y, SX(8.6), y, DIM, 4, a)
    for r in range(-8,9):
        line(SX(r), y-9, SX(r), y+9, DIM, 3, a); text(SX(r), y+44, minus(r), 38, GRAY, a, 'math')


def jumps(u):
    y = 640
    number_line(y, smooth(u,.1,.5))
    text(960, 70, 'the scores round one circle of Way 2', 46, WHITE, smooth(u,.1,.5))
    total = 0
    for k in range(5):
        a,b = WAY2[k], WAY2[(k+1)%5]
        st = .8+.72*k; q = smooth(u, st, .66)
        m, rx = (SX(a)+SX(b))/2, abs(SX(a)-SX(b))/2
        ry = 120+rx*.62
        pts = [(m+(SX(a)-m)*cos(pi*i/40), y-14-ry*sin(pi*i/40)) for i in range(41)]
        path(pts, GOLD if k < 4 else ORANGE, 6, q > 0, p=q)
        if 0 < q < 1:
            z = pi*q; dot(m+(SX(a)-m)*cos(z), y-14-ry*sin(z), 15, WHITE)
        text(m, y-14-ry+(36 if k not in (2,4) else -32), abs(a-b), 50, GOLD if k < 4 else ORANGE, smooth(u, st+.45, .3), 'math')
        dot(SX(a), y, 14, CYAN, smooth(u, .3+.08*k, .4), WHITE)
        if u > st+.4: total += abs(a-b)
    q = smooth(u, 1.2, .4)*(1-smooth(u,5.0,.3))
    text(960, 780, 'this circle: '+str(total), 60, GOLD, q)
    text(960, 780, 'all six circles together: 108', 60, GOLD, smooth(u,5.2,.4), 'bold')


def tiles(u):
    base = 800
    line(SX(-8.6), base, SX(8.6), base, DIM, 4)
    for r in range(-8,9): text(SX(r), base+42, minus(r), 36, GRAY, 1, 'math')
    seen = {}
    text(960, 52, 'the 30 scores for 9', 44, WHITE, smooth(u,.1,.4)*(1-smooth(u,1.7,.3)))
    text(960, 52, 'six sets, one for each circle', 44, WHITE, smooth(u,2.0,.4))
    for n,(rs,c) in enumerate(TILES):
        y = 140+107*n; col = GREEN if c == 8 else ORANGE
        st = 1.8+.42*n; q = smooth(u, st, .8)
        line(SX(rs[0]), y, SX(rs[-1]), y, col, 40, .22*smooth(u, st+.6, .4))
        for r in rs:
            h = seen.get(r,0); seen[r] = h+1
            a = smooth(u, .15+.05*(r+8)*.6+.08*h, .35)
            dot(SX(r), lerp(base-34-46*h, y, q), 19, CYAN if q < .5 else col, a)
        text(1812, y, c, 60, col, smooth(u, st+.7, .4), 'math')
    q = smooth(u, 5.6, .4)
    line(1762, 737, 1862, 737, WHITE, 4, q); text(1812, base-15, 72, 72, GOLD, q, 'bold')
    text(1812, 60, 'jumps', 40, GRAY, smooth(u,2.4,.4))


def theory(u):
    # left: a collection with scores and a mirror. middle: the test. right: what it decides.
    items = [(-3,1),(-1,2),(1,2),(3,1),(0,1),(-2,0),(2,0)]
    text(330, 95, 'any collection', 50, WHITE, smooth(u,.1,.4), 'bold')
    rect(330, 440, 540, 560, DIM, 3, smooth(u,.1,.5), r=30)
    f = smooth(u, 1.6, 1.1)                         # everything crosses the mirror once
    line(330, 185, 330, 640, WHITE, 3, .7*smooth(u,.9,.5), dash=True)
    text(330, 678, 'the mirror swaps + and −', 40, GRAY, smooth(u,.9,.5))
    for n,(r,row) in enumerate(items):
        x = 330+68*r*(1-2*f); y = 285+115*row+(18*sin(pi*f) if r else 0)
        a = smooth(u, .3+.07*n, .4)
        circle(x, y, 40, CYAN if r else GOLD, 4, a, fill='#16303a')
        text(x, y, minus(r) if r <= 0 else '+'+str(r), 40, WHITE, a, 'bold')
    arrow(625, 440, 745, 440, GOLD, 7, smooth(u,2.7,.3), smooth(u,2.7,.5), 28)
    q = smooth(u, 3.0, .5)
    rect(960, 440, 380, 330, GOLD, 5, q, fill='#1c1a10', r=30)
    text(960, 365, 'one exact test', 50, GOLD, q, 'bold')
    ps = (3,5,7,9,11,13); i = max(0, min(5, int((u-3.4)/.55)))
    text(960, 460, 'clock with '+str(ps[i])+' hours', 36, WHITE, smooth(u,3.3,.4))
    text(960, 525, 'any odd number', 38, GRAY, smooth(u,3.3,.4))
    arrow(1175, 440, 1295, 440, GOLD, 7, smooth(u,4.0,.3), smooth(u,4.0,.5), 28)
    for n,(big,small) in enumerate((('Can it be done tidily?','yes or no'),('If yes, one set of circles has','the smallest spread'),('','the smallest jump'),('','the smallest total'))):
        a = smooth(u, 4.4+.42*n, .4); y = (240,390,520,595)[n]
        if big: text(1330, y, big, 40, WHITE, a, align='left', maxw=555)
        text(1330 if n else 1330, y+58 if big else y, small, 48, GREEN, a, 'bold', align='left')


def uses(u):
    P = (330, 960, 1590)
    for n,(cx,name) in enumerate(zip(P, ('rows with three 1s','the crank','a limit'))):
        a = smooth(u, .1+2.1*n, .5)
        rect(cx, 430, 590, 740, DIM, 3, a, r=30)
        text(cx, 115, name, 52, WHITE, a, 'bold')
    # Five words with three ones. The score is the sum of the marked places.
    for i in range(5):
        cx = P[0]-55+(i-2)*82
        text(cx, 205, minus(i-2) if i <= 2 else '+'+str(i-2), 36, GRAY, smooth(u,.4,.4), 'math')
    for n,(w,v) in enumerate(TRIPLES):
        a = smooth(u, .6+.3*n, .4); y = 268+88*n
        for i in range(5):
            cx = P[0]-55+(i-2)*82
            rect(cx, y, 74, 70, CYAN if w[i] else DIM, 3, a, fill='#1d5b6b' if w[i] else None, r=8)
            text(cx, y, w[i], 42, WHITE if w[i] else GRAY, a, 'math')
        text(P[0]+222, y, minus(v), 50, GOLD, a, 'math')
    text(P[0], 745, 'score: add the places', 40, GRAY, smooth(u,.9,.4))
    # The crank on clocks with 5, 7 and 11 hours.
    for n,(p,y,R) in enumerate(((5,300,72),(7,300,72),(11,300,72))):
        cx = P[1]+(n-1)*185; a = smooth(u, 2.5+.3*n, .4)
        circle(cx, y, R, DIM, 3, a); text(cx, y, p, 60, GREEN, a, 'math')
        for k in range(p): dot(cx+R*sin(k*tau/p), y-R*cos(k*tau/p), 6, WHITE, a)
        z = max(0, u-3.0-.3*n)*p/2.2/p*tau
        dot(cx+R*sin(z), y-R*cos(z), 12, GOLD, a, WHITE)
    text(P[1], 455, 'another score', 46, WHITE, smooth(u,3.2,.4)); text(P[1], 515, 'for partitions', 46, WHITE, smooth(u,3.2,.4))
    text(P[1], 620, 'the best circles found', 46, GREEN, smooth(u,3.6,.4))
    text(P[1], 745, 'linked to OPAC-003 and 004', 40, GRAY, smooth(u,3.8,.4))
    # Eight circles that have to break the extra rule at size 34.
    for i in range(77):
        c,r = i%11, i//11
        bad = i in (3,13,19,28,42,48,62,75)
        a = smooth(u, 4.5+.012*i, .3); q = smooth(u, 5.5+.1*(i%8), .3) if bad else 0
        circle(P[2]+(c-5)*46, 215+r*46, 15+3*q, ORANGE if q > .5 else DIM, 3+3*q, a)
    text(P[2], 585, 'partitions of 34: with an', 42, WHITE, smooth(u,5.3,.4)); text(P[2], 640, 'extra rule to keep, at least', 42, WHITE, smooth(u,5.3,.4))
    text(P[2], 695, '8 circles must break it', 42, ORANGE, smooth(u,5.6,.4), 'bold')
    text(P[2], 757, 'linked to OPAC-005', 40, GRAY, smooth(u,5.9,.4))


def checked(u):
    text(960, 80, 'checked in Lean', 54, CYAN, smooth(u,.1,.4), 'bold')
    for n,s in enumerate(('Way 1: circle rules at every size','Way 2: circle rules at every size','Way 3: circle rules at every size','The general test and its smallest costs')):
        a = smooth(u, .4+.4*n, .4); y = 180+82*n
        text(440, y, '✓', 58, GREEN, smooth(u,.65+.4*n,.3), 'fallback'); text(510, y, s, 52, WHITE, a, align='left')
    q = smooth(u, 2.0, .4)
    line(380, 525, 1540, 525, DIM, 3, q)
    text(960, 585, 'Asked by Dennis Stanton, 2019', 44, GRAY, q)
    text(960, 660, 'Solved by Simon Watts, December 2026', 62, GREEN, smooth(u,2.3,.4), 'bold')
    text(960, 732, 'using AI tools extensively', 42, GRAY, smooth(u,2.6,.4))
    text(960, 825, 'On Hexagon as hexagon:2612.06793, a preprint, not refereed', 50, GOLD, smooth(u,2.9,.4))


def ending_card(u):
    for n,(s,col) in enumerate((('Three ways to solve it',GREEN),('One test for many problems',CYAN))):
        text(960, 160+120*n, s, 78, col, smooth(u,.1+.5*n,.5), 'bold')
    q = smooth(u, 1.2, .5)
    text(960, 400, 'and a general theory still being built', 56, WHITE, q)
    # Dots looking for one slide that always works.
    z = .5-.5*cos(max(0,u-1.8)*tau/3.1)
    a = smooth(u, 1.6, .5)
    keep, film_alpha = film._ALPHA, film._ALPHA*a
    film._ALPHA = film_alpha
    hook_dots(5, 3, z, 500, 520, 40)
    film._ALPHA = keep
    text(1130, 590, 'one slide for every partition?', 54, GOLD, a)
    text(1130, 675, 'the cost when the test says no?', 54, GOLD, smooth(u,2.1,.5))
    text(1130, 770, 'both still open', 50, WHITE, smooth(u,2.7,.5))


def parts(n, m=None):
    if n == 0: yield (); return
    for k in range(min(n, m or n), 0, -1):
        for r in parts(n-k, k): yield (k,)+r
CLASS = [[x for x in parts(9) if rank(x)%5==h] for h in range(5)]


def frame(t, scale=1):
    """film._render with this film's own title."""
    film._t, film._bounds, film._ALPHA = t, [], 1
    s = cr.ImageSurface(cr.FORMAT_RGB24, int(1920*scale), int(1080*scale))
    c = film._c = cr.Context(s)
    c.scale(scale, scale); c.set_line_join(cr.LINE_JOIN_ROUND); c.set_line_cap(cr.LINE_CAP_ROUND)
    o = cr.FontOptions(); o.set_hint_metrics(cr.HINT_METRICS_OFF); o.set_hint_style(cr.HINT_STYLE_NONE); c.set_font_options(o)
    film._source(BG, 1); c.paint()
    if t < TITLE:
        film._ALPHA = 1-smooth(t, TITLE-.5, .5)
        film._write_title('OPAC-001', t, 350)
        film._write_title('Solved!', t-.7, 495, 122, GREEN, 1.42)
        text(960, 640, 'three ways, and then some', 60, CYAN, smooth(t, 1.9, .5))
    else: draw(t)
    caption_band(t, CAPS)
    s.flush(); return s


def caption_band(t, caps):
    film._ALPHA = 1
    rect(960, 990, 1920, 180, None, 0, fill='#07090c')
    line(0, 899, 1920, 899, '#43484c', 2)
    n = max(i for i,(a,_) in enumerate(caps) if t >= a)
    q = smooth(t, .43, .63) if not n else smooth(t, caps[n][0], .32)
    if n and q < 1: film._caption(caps[n-1][1], 1-q)
    film._caption(caps[n][1], q)


def encode(out, frames, count):
    import av
    tmp = out.with_name(out.stem+'-render.mp4')
    with av.open(str(tmp), mode='w', options={'movflags':'+faststart'}) as box:
        st = box.add_stream('libx264', rate=30); c = st.codec_context
        c.width, c.height, c.pix_fmt, c.thread_count = 1920, 1080, 'yuv420p', 2
        c.options = {'preset':'veryfast','crf':'19','profile':'high','x264-params':'keyint=90:min-keyint=15:scenecut=0:ref=2:rc-lookahead=12'}
        rgb, sw = av.VideoFrame(1920,1080,'bgra'), av.video.reformatter.VideoReformatter()
        for i in range(count):
            rgb.planes[0].update(frames(i)); f = sw.reformat(rgb, format='yuv420p'); f.pts = i
            for p in st.encode(f): box.mux(p)
            if i%300 == 299: print(out.stem, i+1, flush=True)
        for p in st.encode(None): box.mux(p)
    tmp.replace(out)


def ending(old, preview=None):
    """Replace the words 'no such rule is known' and the last caption of the question film."""
    import av
    START = 56.0
    caps = [(0, 'OPAC-001 asks for a simple rule that moves every partition one hour forward,\nso that five steps bring it back home.'),
            (START, 'For 4 that is easy. But is there a rule for every size?\nSee the solution video.')]
    src = av.open(old); n = src.streams.video[0].frames
    it = src.decode(video=0)
    def one(i, f):
        t = i/30
        img = f.reformat(format='bgra').to_ndarray().copy(order='C')
        if t < START: return img.tobytes()
        s = cr.ImageSurface.create_for_data(memoryview(img.reshape(-1)), cr.FORMAT_RGB24, 1920, 1080)
        film._t, film._bounds, film._ALPHA, film._c = t, [], 1, cr.Context(s)
        rect(1520, 690, 790, 200, None, 0, fill='#0c1014')
        q = smooth(t, 57, .8)
        text(1512, 640, 'For 9, 14, 19, …', 58, WHITE, q)
        text(1512, 722, 'a rule for every size?', 62, GOLD, q, 'bold', maxw=760)
        caption_band(t, caps); s.flush()
        return img.tobytes()
    if preview:
        for i,f in enumerate(it):
            if i == int(preview*30):
                import numpy as np
                from PIL import Image
                Image.fromarray(np.frombuffer(one(i,f), 'uint8').reshape(1080,1920,4)[:,:,2::-1].copy()).save('/tmp/ending.png'); return
    encode(OUT/'opac-001-problem.mp4', lambda i: one(i, next(it)), n)


if __name__ == '__main__':
    p = argparse.ArgumentParser(description=__doc__)
    p.add_argument('--preview', action='store_true'); p.add_argument('--frame', type=float)
    p.add_argument('--at0', type=float, default=1.6); p.add_argument('--gap', type=float, default=3.35)
    p.add_argument('--ending'); p.add_argument('--at', type=float)
    o = p.parse_args(); check()
    if o.frame is not None: frame(o.frame).write_to_png('/tmp/opac001.png')
    elif o.preview:
        sheet = cr.ImageSurface(cr.FORMAT_RGB24, 1920, 270*9); c = cr.Context(sheet)
        for i in range(36):
            c.set_source_surface(frame(o.at0+i*o.gap, .25), 480*(i%4), 270*(i//4)); c.paint()
        sheet.write_to_png('/tmp/opac001-sheet.png')
    elif o.ending: ending(o.ending, o.at)
    else:
        out = OUT/(NAME+'.mp4')
        encode(out, lambda i: frame(i/30).get_data(), LENGTH*30)
        subprocess.run(['ffmpeg','-y','-loglevel','error','-ss','3.4','-i',str(out),'-frames:v','1','-vf','scale=960:540','-q:v','3',str(out.with_suffix('.jpg'))], check=True)
