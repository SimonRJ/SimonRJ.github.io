"""One-minute "partly solved" films: what is known about a problem and what is still open.

    python3 research/tools/films/partial.py --list
    python3 research/tools/films/partial.py --preview other-08        # contact sheet in /tmp
    python3 research/tools/films/partial.py --frame other-08 24.5     # one frame in /tmp
    python3 research/tools/films/partial.py other-08 opac-017         # render <id>-partial.mp4
    python3 research/tools/films/film.py --captions                   # export every caption list

It uses the drawing helpers in film.py. Every film ends with the same board: "Solved so far" on
the left and "Still open" on the right. partial_check.py recalculates the examples and numbers.
"""
import argparse, importlib, subprocess, sys
import film
from film import *

BOARD = 42
def scripts():
    out = {}
    for m in ('partial_a','partial_b','partial_c'): out.update(importlib.import_module(m).scripts)
    return out


def wrap(s, size, width, style='regular'):
    lines, cur = [], ''
    for w in s.split():
        q = (cur+' '+w).strip()
        if cur and film._metrics(q, size, film._font(q, style))[2] > width: lines.append(cur); cur = w
        else: cur = q
    return lines+[cur]


def para(x, y, s, size=46, color=WHITE, a=1, width=760, gap=1.28, style='regular'):
    for l in wrap(s, size, width, style):
        text(x, y, l, size, color, a, style, align='left'); y += size*gap
    return y


def board(t, done, todo, start=BOARD, half=9):
    """done and todo are lists of (statement, who) pairs. 'who' may be empty."""
    if not scene(t, start, 60): return
    u = t-start
    line(960, 60, 960, 850, DIM, 3, p=smooth(u,.1,.8))
    for x,head,c,mark,items,at in ((90,'Solved so far',GREEN,'✓',done,.2),(1030,'Still open',GOLD,'?',todo,half)):
        q = smooth(u, at, .5)
        text(x, 92, head, 66, c, max(q,.25 if at > 1 else 0), 'bold', align='left')
        line(x, 142, x+800, 142, c, 4, p=q)
        y = 210
        step = (half-1.6)/max(1,len(items))
        for i,(s,who) in enumerate(items):
            a = smooth(u, at+.6+i*step, .5)
            text(x+22, y, mark, 56, c, a, 'fallback' if mark == '✓' else 'bold')
            y = para(x+70, y, s, 50, WHITE, a, 745)
            if who: y = para(x+70, y+2, who, 40, GRAY, a, 745)
            y += 36
        if y-36 > 890: film._warning('Board too long: '+head)


def shape(x, y, rows, s=52, color=CYAN, a=1, fill=.16, w=3, mark=None):
    """Boxes of a partition with top left corner (x, y). mark(r, c) may return another colour."""
    for r,n in enumerate(rows):
        for c in range(n):
            k = mark(r,c) if mark else None
            rect(x+(c+.5)*s, y+(r+.5)*s, s, s, k or color, w, a, fade(k or color, fill))


def pill(x, y, s, size=48, color=CYAN, a=1, pad=26, style='regular'):
    w = film._metrics(s, size, film._font(s, style))[2]
    rect(x, y, w+2*pad, size*1.62, color, 3, a, fade(color,.13), r=18)
    text(x, y, s, size, WHITE, a, style)


def pulse(t, start, stop, d=.4): return smooth(t,start,d)*(1-smooth(t,stop-d,d))


def frame(key, script, t, scale=1):
    title, caps, draw = script
    film._t, film._bounds, film._ALPHA = t, [], 1
    s = cr.ImageSurface(cr.FORMAT_RGB24, int(1920*scale), int(1080*scale))
    c = film._c = cr.Context(s)
    c.scale(scale, scale); c.set_line_join(cr.LINE_JOIN_ROUND); c.set_line_cap(cr.LINE_CAP_ROUND)
    o = cr.FontOptions(); o.set_hint_metrics(cr.HINT_METRICS_OFF); o.set_hint_style(cr.HINT_STYLE_NONE); c.set_font_options(o)
    film._source(BG, 1); c.paint()
    if t < 3.2:
        film._ALPHA = 1-smooth(t, 2.63, .57)
        a,b = key.split('-')
        film._write_title(('OPAC' if a == 'opac' else a.title())+'-'+b, t, 330)
        film._write_title('Partly solved', t-.6, 480, 112, GOLD, 1.42)
        text(960, 630, title, 62, CYAN, smooth(t,.31,.85), maxw=1710)
    else: draw(t)
    film._ALPHA = 1
    rect(960, 990, 1920, 180, None, 0, fill='#07090c')
    line(0, 899, 1920, 899, '#43484c', 2)
    n = max(i for i,(z,_) in enumerate(caps) if t >= z)
    q = smooth(t,.43,.63) if not n else smooth(t, caps[n][0], .32)
    if n and q < 1: film._caption(caps[n-1][1], 1-q)
    film._caption(caps[n][1], q)
    s.flush(); return s


def preview(key, script):
    sheet = cr.ImageSurface(cr.FORMAT_RGB24, 1920, 270*6); c = cr.Context(sheet)
    for i in range(24):
        c.set_source_surface(frame(key, script, 2.1+i*2.5, .25), 480*(i%4), 270*(i//4)); c.paint()
    sheet.write_to_png(f'/tmp/{key}-sheet.png')


def main():
    p = argparse.ArgumentParser(description=__doc__, formatter_class=argparse.RawDescriptionHelpFormatter)
    p.add_argument('--list', action='store_true'); p.add_argument('--preview', action='store_true')
    p.add_argument('--frame', nargs=2, metavar=('ID','SECONDS')); p.add_argument('ids', nargs='*')
    o = p.parse_args(); S = scripts()
    if o.list: print('\n'.join(S))
    if o.frame: frame(o.frame[0], S[o.frame[0]], float(o.frame[1])).write_to_png(f'/tmp/{o.frame[0]}-frame.png')
    for k in o.ids:
        if o.preview: preview(k, S[k]); continue
        from opac001 import encode
        out = OUT/(k+'-partial.mp4')
        encode(out, lambda i: frame(k, S[k], i/30).get_data(), 1800)
        subprocess.run(['ffmpeg','-y','-loglevel','error','-ss','2.32','-i',str(out),'-frames:v','1','-vf','scale=960:540','-q:v','3',str(out.with_suffix('.jpg'))], check=True)


if __name__ == '__main__':
    sys.modules['partial'] = sys.modules[__name__]
    main()
