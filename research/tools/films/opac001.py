"""The OPAC-001 solution film, and a new ending for the question film.

    python3 research/tools/films/opac001.py --preview     # contact sheet in /tmp
    python3 research/tools/films/opac001.py --frame 30    # one frame in /tmp
    python3 research/tools/films/opac001.py               # render the solution film
    python3 research/tools/films/opac001.py --ending OLD  # repaint the last scene of the question film

It uses the drawing helpers and colours in film.py. The wires, the accepted
pairs and the two circles are the output of the Lean functions
OPAC.Port.labelledMatch and OPAC.Port.Direct.turn5/turn7 at sizes 9 and 5.
"""
import argparse, subprocess, sys
from math import *
import film
from film import *

LENGTH = 68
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
LX, RX = 560, 1360
def ticket(side, r, i): return ((LX+75) if side==0 else (RX-75), ROWS[r]+(i-2)*19)
def curve(p, q, color, w, a, k):
    """A smooth wire between two tickets, drawn up to the share k."""
    if a <= 0 or k <= 0: return
    pts = []
    for j in range(41):
        u = j/40
        pts.append((lerp(p[0],q[0],u), lerp(p[1],q[1],u*u*(3-2*u))))
    path(pts, color, w, a, p=k)


def draw(t):
    pairs = {0:0,1:4,2:2,3:5}
    if t < 12.5:
        if not scene(t, 3.2, 12.5): return
        x = 420
        dots(x, 330, (5,2,1,1), 54, CYAN, smooth(t,3.3,.7))
        q = smooth(t, 4.6, .6)
        rect(x, 330-81, 5*54+4, 58, GOLD, 4, q, r=24)
        rect(x-108, 330, 58, 4*54+4, ORANGE, 4, smooth(t,5.4,.6), r=24)
        text(x, 165, 'biggest row 5', 46, GOLD, q)
        text(x, 520, '4 rows', 46, ORANGE, smooth(t,5.4,.6))
        text(x, 640, 'rank = 5 − 4 = 1', 66, WHITE, smooth(t,6.2,.6))
        text(x, 735, 'hour 1', 56, GREEN, smooth(t,6.9,.6))
        text(1330, 95, 'The 30 partitions of 9', 50, GRAY, smooth(t,7.2,.5))
        for h in range(5):
            cx = 1330+(h-2)*210
            a = smooth(t, 7.3+.2*h, .5)
            rect(cx, 455, 188, 560, DIM, 3, a, r=18)
            text(cx, 215, 'hour '+str(h), 40, GREEN, a)
            for j,shape in enumerate(CLASS[h]):
                dots(cx+(-44 if j%2==0 else 44), 325+165*(j//2), shape, 10.5, CYAN, a*smooth(t,7.6+.2*h+.07*j,.4))
            text(cx, 790, 6, 62, GOLD, smooth(t,9+.16*h,.5), 'math')
        return
    if t < 23:
        if not scene(t, 12.5, 23): return
        cx,cy,R = 545,445,205
        circle(cx, cy, R, DIM, 3, 1, p=smooth(t,12.6,.8))
        ring(cx, cy, R, FIVE, t, 12.8, 22)
        for k in range(5): arc_step(cx, cy, R, 5, k, t, 14.4+.8*k)
        if t > 18.7:
            ang = (t-18.7)/3.6*tau-pi/2
            dot(cx+R*cos(ang), cy+R*sin(ang), 17, GOLD, smooth(t,18.7,.3), WHITE)
        text(1420, 170, 'one step', 46, GRAY, smooth(t,14.2,.5))
        for k in range(5):
            q = smooth(t, 14.4+.8*k, .5)
            y = 265+92*k
            text(1290, y, words(FIVE[k]), 50, WHITE, q, 'math', align='right', maxw=560)
            text(1350, y, 'rank', 40, GRAY, q, align='left')
            text(1530, y, str(rank(FIVE[k])).replace('-','−'), 52, GOLD, q, 'math')
            text(1600, y, 'hour '+str(k), 44, GREEN, q, align='left')
        text(1420, 770, 'five steps bring it home', 50, GOLD, smooth(t,19.2,.6))
        return
    if t < 49:
        if not scene(t, 23, 49): return
        text(LX-190, 35, 'hour 0', 46, GREEN)
        text(RX+190, 35, 'hour 1', 46, GREEN)
        first, second = t >= 32.5, t >= 41
        for r in range(6):
            for side,shape in ((0,A[r]),(1,B[r])):
                a = smooth(t, 23.1+.12*r, .5)
                done = side==0 and r in pairs or side==1 and r in pairs.values()
                dim = 1-.62*smooth(t,41.1,.6)*(done and r not in ((2,) if side==0 else (2,)))
                dots((LX-190) if side==0 else (RX+190), ROWS[r], shape, 15, CYAN, a*dim)
                for i in range(5):
                    b = smooth(t, 23.9+.1*r+.05*i, .35)
                    x,y = ticket(side, r, i)
                    dot(x, y, 7.5, GOLD if i==0 and side==0 else WHITE, b*dim)
        text(LX+75, 850, 'tickets 0 to 4', 40, GRAY, smooth(t,24.5,.5)*(1-smooth(t,32.2,.4)))
        text(RX-75, 850, 'tickets 0 to 4', 40, GRAY, smooth(t,24.5,.5)*(1-smooth(t,32.2,.4)))
        # Every ticket has its own wire. All thirty appear, then ticket 0 stands out.
        for r in range(6):
            for i,(c,j) in enumerate(WIRE[r]):
                k = smooth(t, 26+.62*r+.1*i, 1.0)
                low = smooth(t, 32.5, .6)
                if i: curve(ticket(0,r,i), ticket(1,c,j), GRAY, 2.5, .62-.5*low, k)
                else:
                    ok = pairs.get(r)==c
                    yes = smooth(t, 35.6+.35*r, .6)
                    curve(ticket(0,r,0), ticket(1,c,j), GRAY, 2.5, (.62)*(1-low), k)
                    q = smooth(t, 32.8+.3*r, .9)
                    col = GOLD if yes < .5 else GREEN if ok else RED
                    fadeout = 1-smooth(t,41.1,.6)*(0 if r in (2,) else .8 if ok else 1)
                    curve(ticket(0,r,0), ticket(1,c,j), col, 6, fadeout, q)
                    if yes > 0:
                        text(LX-8, ROWS[r], '✓' if ok else '✗', 52, GREEN if ok else RED, yes*(1-smooth(t,41.1,.5)*(not ok)), 'fallback')
        if t > 41:
            # (3,3,3) reaches 4+3+2 on ticket 3. Go back to its partner 4+3+1+1 on the same ticket, then on.
            legs = [(ticket(0,4,0),ticket(1,2,3)),(ticket(1,2,3),ticket(0,2,3)),(ticket(0,2,3),ticket(1,3,4))]
            for n,(p,q) in enumerate(legs):
                curve(p, q, (GOLD,ORANGE,GOLD)[n], 7, 1-.75*smooth(t,46,.5), smooth(t,41.5+1.1*n,.95))
            text(960, 860, 'forward, back, forward', 42, ORANGE, smooth(t,42.4,.5)*(1-smooth(t,45.6,.4)))
            for n,(r,c) in enumerate(((4,3),(5,1))):
                q = smooth(t, 45.2+.7*n, .6)
                text(LX-8, ROWS[r], '✓', 52, GREEN, q, 'fallback')
            for n,(r,c) in enumerate(sorted({**pairs,4:3,5:1}.items())):
                q = smooth(t, 46.3+.12*n, .7)
                curve((LX+75,ROWS[r]), (RX-75,ROWS[c]), GREEN, 6, 1, q)
            text(960, 860, 'six partners', 46, GREEN, smooth(t,47,.5))
        return
    if t < 57.5:
        if not scene(t, 49, 57.5): return
        cx,cy,R = 590,440,190
        circle(cx, cy, R, DIM, 3)
        left = (CYAN,CYAN,CYAN,ORANGE,ORANGE)
        ring(cx, cy, R, FIVE, t, 48.2, 20, colours=left)
        for k,(st,col) in enumerate(((49.6,CYAN),(50.3,CYAN),(53.1,GOLD),(51.9,ORANGE),(51.3,ORANGE))):
            arc_step(cx, cy, R, 5, k, t, st, col)
        q = smooth(t, 50.9, .5)
        line(cx, cy-R+75, cx, cy+R+120, WHITE, 3, q*.8, dash=True)
        text(cx+66, cy+R+118, 'mirror', 42, WHITE, q, align='left')
        text(1390, 130, 'and with a seven-hour clock', 50, WHITE, smooth(t,53.6,.5))
        a = smooth(t, 53.6, .5)
        circle(1390, 490, 165, DIM, 3, a)
        ring(1390, 490, 165, SEVEN, t, 53.6, 19, size=36)
        for k in range(7): arc_step(1390, 490, 165, 7, k, t, 54.2+.32*k, dur=.4)
        return
    if t < 62.5:
        if not scene(t, 57.5, 62.5): return
        text(960, 210, 'Asked by Dennis Stanton, 2019', 58, GRAY, smooth(t,57.6,.5))
        text(960, 345, 'Solved by Simon Watts, December 2026', 74, GREEN, smooth(t,58.1,.5), 'bold')
        text(960, 480, 'preprint, not yet reviewed by a journal', 58, GOLD, smooth(t,58.8,.5))
        text(960, 615, 'circle rules checked by computer in Lean', 58, CYAN, smooth(t,59.5,.5))
        return
    # The last scene stays on screen until the end.
    film._ALPHA = smooth(t, 62.5, .36)
    text(960, 300, 'Yes: every partition of 4, 9, 14, … and 5, 12, 19, …', 62, WHITE, smooth(t,62.6,.5), 'bold')
    text(960, 395, 'has an exact next partition.', 62, WHITE, smooth(t,62.6,.5), 'bold')
    text(960, 580, 'One simple move on the picture for all of them?', 56, GOLD, smooth(t,64,.5))
    text(960, 670, 'Still open.', 56, GOLD, smooth(t,64,.5))


def parts(n, m=None):
    if n == 0: yield (); return
    for k in range(min(n, m or n), 0, -1):
        for r in parts(n-k, k): yield (k,)+r
CLASS = [[x for x in parts(9) if rank(x)%5==h] for h in range(5)]

CAPS = [
    (0, 'OPAC-001 asked for a rule that moves every partition\none hour forward round a clock with five hours.'),
    (3.6, 'Recap: rank = biggest row − number of rows. On a five-hour clock\nevery hour holds equally many partitions of 4, 9, 14, …'),
    (12.5, 'Simon Watts (December 2026) gives an exact rule for every size.\nHere is one of its circles for the number 9.'),
    (23, 'Step 1: give each partition five numbered tickets. A walk through\nplus and minus signs joins every ticket to one in the next hour.'),
    (32.5, 'Step 2: ticket 0 makes an offer. Each partition on the right\naccepts the offer that lands on its lowest ticket.'),
    (41, 'Refused? Go back along the accepted pair and walk on.\nIn the end everyone has exactly one partner.'),
    (49, 'Step 3: flipping the dots swaps hours 1 and 4, and hours 2 and 3.\nThis mirror closes every circle.'),
    (57.5, 'This is in a preprint that has not yet been reviewed by a journal.\nIts circle rules were checked by computer in the Lean proof assistant.'),
    (62.5, 'In everyday words: an exact rule now exists for every size.\nWhether one simple move on the picture is enough is still open.'),
]


def frame(t, scale=1):
    """film._render with this film's own title."""
    film._t, film._bounds, film._ALPHA = t, [], 1
    s = cr.ImageSurface(cr.FORMAT_RGB24, int(1920*scale), int(1080*scale))
    c = film._c = cr.Context(s)
    c.scale(scale, scale); c.set_line_join(cr.LINE_JOIN_ROUND); c.set_line_cap(cr.LINE_CAP_ROUND)
    o = cr.FontOptions(); o.set_hint_metrics(cr.HINT_METRICS_OFF); o.set_hint_style(cr.HINT_STYLE_NONE); c.set_font_options(o)
    film._source(BG, 1); c.paint()
    if t < 3.2:
        film._ALPHA = 1-smooth(t, 2.63, .57)
        film._write_title('OPAC-001', t)
        film._write_title('Solved!', t-.7, 544, 122, GREEN, 1.42)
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
    p.add_argument('--ending'); p.add_argument('--at', type=float)
    o = p.parse_args(); check()
    if o.frame is not None: frame(o.frame).write_to_png('/tmp/opac001.png')
    elif o.preview:
        sheet = cr.ImageSurface(cr.FORMAT_RGB24, 1920, 270*7); c = cr.Context(sheet)
        for i in range(28):
            c.set_source_surface(frame(2.2+i*2.42, .25), 480*(i%4), 270*(i//4)); c.paint()
        sheet.write_to_png('/tmp/opac001-sheet.png')
    elif o.ending: ending(o.ending, o.at)
    else:
        out = OUT/(NAME+'.mp4')
        encode(out, lambda i: frame(i/30).get_data(), LENGTH*30)
        subprocess.run(['ffmpeg','-y','-loglevel','error','-ss','2.32','-i',str(out),'-frames:v','1','-vf','scale=960:540','-q:v','3',str(out.with_suffix('.jpg'))], check=True)
