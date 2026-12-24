"""Original 60-second vector animations for the Combinatorics Library.

Install cairocffi, av, numpy and fonttools. Requires libcairo, Inter, Latin
Modern Math, DejaVu Sans, and FFmpeg. See README.md for the format of a scene.
"""
import sys, math, itertools, subprocess, importlib, time, argparse, json
from math import *
from functools import lru_cache
from pathlib import Path
import cairocffi as cr
import numpy as np
from fontTools.ttLib import TTFont

ROOT=Path(__file__).resolve().parents[3]
OUT=ROOT/'problems/videos'
BG='#0d1115'
WHITE='#ffffff'
CYAN='#58c4dd'
BLUE='#58a6f2'
GRAY='#b7c2c8'
DIM='#62727e'
GOLD='#ffdf67'
GREEN='#90c36b'
MINT='#83c9b8'
PURPLE='#b28bca'
RED='#ed6559'
ORANGE='#ff862f'
_ALPHA=1
_c=cr.Context(cr.ImageSurface(cr.FORMAT_RGB24,1,1))
_SOL=False
_warned=set()
_t=0
_bounds=[]
def linear(t,start,duration=.6):
    return min(1.,max(0.,(t-start)/duration)) if duration else float(t>=start)
def smooth(t,start,duration=.6):
    p=linear(t,start,duration)
    return p*p*(3-2*p)
def lerp(x,y,p):
    return x+(y-x)*p
def scene(t,start,stop):
    global _ALPHA
    _ALPHA=smooth(t,start,.36)*(1 if stop>=60 else (1-smooth(t,stop-.32,.32)))
    return _ALPHA>0
@lru_cache(None)
def _rgb(c):
    if isinstance(c,tuple):return c
    v=c.lstrip('#')
    if len(v)==3:v=''.join(x*2 for x in v)
    return tuple(int(v[i:i+2],16)/255 for i in [0,2,4])+(1.,)
def fade(c,a):
    r,g,b,f=_rgb(c)
    return r,g,b,f*a
def _source(col,a):
    r,g,b,f=_rgb(col)
    _c.set_source_rgba(r,g,b,max(0.,min(1.,a*f*_ALPHA)))
def _paint(color,w,a,fill=None):
    if fill:
        _source(fill,a)
        _c.fill_preserve()
    if color and w>0:
        _source(color,a)
        _c.set_line_width(w)
        _c.stroke()
    else:_c.new_path()
def line(x1,y1,x2,y2,color=GRAY,w=4,a=1,p=1,dash=False):
    if p<=0 or a<=0:return
    if dash:_c.set_dash([19,17])
    _c.move_to(x1,y1)
    _c.line_to(lerp(x1,x2,p),lerp(y1,y2,p))
    _paint(color,w,a)
    if dash:_c.set_dash([])
def path(points,color=WHITE,w=4,a=1,p=1,closed=False,fill=None):
    if p<=0 or a<=0:return
    pts=list(points)
    if not pts:return
    _c.move_to(*pts[0])
    if closed:pts.append(pts[0])
    if p>=1:
        for x,y in pts[1:]:_c.line_to(x,y)
        if closed:_c.close_path()
    else:
        left=sum(dist(u,v) for u,v in zip(pts,pts[1:]))*p
        for u,v in zip(pts,pts[1:]):
            d=dist(u,v)
            if d>left:
                _c.line_to(lerp(u[0],v[0],left/d),lerp(u[1],v[1],left/d))
                break
            _c.line_to(*v)
            left-=d
    _paint(color,w,a,fill)
def arrow(x1,y1,x2,y2,color=GOLD,w=4,a=1,p=1,head=19):
    if a<=0 or p<=0:return
    x,y=lerp(x1,x2,p),lerp(y1,y2,p)
    d=hypot(x-x1,y-y1)
    if d<.1:return
    h=min(d,head)
    dx,dy=h*(x-x1)/d,h*(y-y1)/d
    line(x1,y1,x-dx*.8,y-dy*.8,color,w,a)
    path([(x,y),(x-dx-.44*dy,y-dy+.44*dx),(x-dx+.44*dy,y-dy-.44*dx)],None,0,a,closed=True,fill=color)
def rect(x,y,width,height,color=WHITE,w=4,a=1,fill=None,r=0):
    if a<=0 or width<=0 or height<=0:return
    l,t=x-width*.5,y-height*.5
    r=min(r,width*.5,height*.5)
    if r>0:
        for i,(u,v) in enumerate([(l+width-r,t+r),(l+width-r,t+height-r),(l+r,t+height-r),(l+r,t+r)]):
            _c.arc(u,v,r,(i-1)*pi/2,i*pi/2)
        _c.close_path()
    else:_c.rectangle(l,t,width,height)
    _paint(color,w,a,fill)
def dot(x,y,r,color=CYAN,a=1,edge=None,w=3):
    if r<=0 or a<=0:return
    _c.arc(x,y,r,0,tau)
    _paint(edge,w,a,color)
def circle(x,y,r,color=WHITE,w=4,a=1,p=1,fill=None):
    if r<=0 or a<=0 or p<=0:return
    _c.arc(x,y,r,0,tau*p)
    _paint(color,w,a,fill)
def arc(x,y,r,startAngle,endAngle,color=WHITE,w=4,a=1,p=1):
    if r<=0 or a<=0 or p<=0:return
    (_c.arc if endAngle>startAngle else _c.arc_negative)(x,y,r,startAngle,lerp(startAngle,endAngle,p))
    _paint(color,w,a)

_fonts={'regular':('Inter',0,0),'bold':('Inter',0,1),'italic':('Inter',1,0),'math':('Latin Modern Math',0,0),'fallback':('DejaVu Sans',0,0)}
@lru_cache(None)
def _chars(style):
    path=subprocess.check_output(['fc-match','-f','%{file}',_fonts[style][0]],text=True)
    with TTFont(path) as f:return set(f.getBestCmap())
def _warning(s):
    if s not in _warned:
        _warned.add(s)
        print(f'{_t:.2f}: {s}',file=sys.stderr,flush=True)
@lru_cache(4096)
def _font(s,style):
    for face in (style,'regular','math','fallback'):
        if all(ord(q) in _chars(face) for q in s):return face
    _warning('Missing character in '+s)
    return style
@lru_cache(8192)
def _metrics(s,size,style):
    _c.select_font_face(*_fonts[style])
    _c.set_font_size(size)
    return _c.text_extents(s)
def text(x,y,s,size=56,color=WHITE,a=1,style='regular',maxw=1780,align='center'):
    s=str(s)
    if not s or a<=0:return
    style=_font(s,style)
    dx,dy,w,h,_,_=_metrics(s,size,style)
    if w>maxw:
        size*=maxw/w
        dx,dy,w,h,_,_=_metrics(s,size,style)
    x-=w*(.5 if align=='center' else 1 if align=='right' else 0)
    y-=h/2
    if a*_ALPHA>.5:
        if x<14 or x+w>1906 or y<10 or y+h>891:_warning('Off canvas: '+s)
        _bounds.append((x,y,x+w,y+h,s))
    _c.select_font_face(*_fonts[style])
    _c.set_font_size(size)
    _source(color,a)
    _c.move_to(x-dx,y-dy)
    _c.show_text(s)
    _c.new_path()
def end(n,title):
    text(960,75,'Other-%02d'%n,75,GOLD,style='bold')
    text(960,245,title,80,WHITE,style='bold',maxw=1700)


def _caption(s,a=1):
    if a<=0:return
    lines=s.split('\n')
    if len(lines)>2:raise ValueError('Caption must fit two lines: '+s)
    size=56
    def measure():
        return [_metrics(q,size,_font(q,'regular')) for q in lines]
    dims=measure()
    wid=max(d[2] for d in dims)
    if wid>1760:
        size*=1760/wid
        dims=measure()
    if size<48:_warning(f'Small caption ({size:.0f}): '+s)
    x=(1920-max(d[2] for d in dims))*.5
    y=1006 if len(lines)==1 else 966
    for q,(dx,dy,w,h,_,_) in zip(lines,dims):
        _c.select_font_face(*_fonts[_font(q,'regular')])
        _c.set_font_size(size)
        _source(WHITE,a)
        _c.move_to(x-dx,y+(56-size)*.32)
        _c.show_text(q)
        y+=78
def _write_title(s,t,y=399,size=150,color=WHITE,duration=1.76):
    face='bold'
    dx,dy,w,h,adv,_=_metrics(s,size,face)
    _c.select_font_face(*_fonts[face])
    _c.set_font_size(size)
    x=960-w/2-dx
    for i,ch in enumerate(s):
        k=t/duration*2.3-i/(len(s)-1)*1.27
        if k>0:
            _c.move_to(x,y-h/2-dy)
            _c.text_path(ch)
            if k<1:
                _c.set_dash([max(.03,k*950),1200])
                _c.set_line_width(2.1)
                _source(color,1-smooth(k,.84,.16))
                _c.stroke_preserve()
                _c.set_dash([])
            _source(color,smooth(k,.53,.47))
            _c.fill()
        x+=_c.text_extents(ch)[4]
def _render(n,script,t,scale=1):
    global _c,_ALPHA,_t,_SOL,_bounds
    _t=t
    _SOL=n>=100
    _bounds=[]
    title,caps,draw=script
    surface=cr.ImageSurface(cr.FORMAT_RGB24,int(1920*scale),int(1080*scale))
    _c=cr.Context(surface)
    _c.scale(scale,scale)
    _c.set_line_join(cr.LINE_JOIN_ROUND)
    _c.set_line_cap(cr.LINE_CAP_ROUND)
    opt=cr.FontOptions()
    opt.set_hint_metrics(cr.HINT_METRICS_OFF)
    opt.set_hint_style(cr.HINT_STYLE_NONE)
    _c.set_font_options(opt)
    _ALPHA=1
    _source(BG,1)
    _c.paint()
    if t<3.2:
        _ALPHA=1-smooth(t,2.63,.57)
        _write_title('Other-%02d'%(n%100),t)
        if _SOL:_write_title('Solved!',t-.7,544,122,GREEN,1.42)
        else:text(960,541,title,68,CYAN,smooth(t,.31,.85),maxw=1710)
    else:draw(t)
    _ALPHA=1
    rect(960,990,1920,180,None,0,fill='#07090c')
    line(0,899,1920,899,'#43484c',2)
    idx=max(i for i,(start,s) in enumerate(caps) if t>=start)
    st,s=caps[idx]
    progress=smooth(t,.43,.63) if not idx else smooth(t,st,.32)
    if idx and progress<1:_caption(caps[idx-1][1],1-progress)
    _caption(s,progress)
    surface.flush()
    return surface
def _load(n):
    letter=next(letter for letter,lo,hi in [('a',5,8),('b',9,12),('c',13,15),('d',16,19)] if lo<=n%100<=hi)
    return importlib.import_module('group_'+letter).scripts[n]
def captions():
    """Export the same lines drawn on the films for the accessible text view."""
    opac = importlib.import_module('opac001')
    data={opac.NAME:[[t, s.replace('\n',' ')] for t,s in opac.CAPS]}
    for letter in 'abcd':
        for n, (_, cues, _) in importlib.import_module('group_'+letter).scripts.items():
            stem='other-%02d-'%(n%100)+('solution' if n>=100 else 'problem')
            times=[t for t,_ in cues]
            if stem in data or not times or times[0]!=0 or times!=sorted(set(times)) or times[-1]>=60:
                raise ValueError('Invalid cue list: '+stem)
            data[stem]=[[t, s.replace('\n',' ')] for t,s in cues]
    # The partly solved films, with their closing boards as text for the problem pages.
    partial = importlib.import_module('partial')
    boards = {}
    for key, (_, cues, draw) in partial.scripts().items():
        data[key+'-partial'] = [[t, s.replace('\n',' ')] for t,s in cues]
        module = importlib.import_module(draw.__module__)
        keep, module.board = module.board, lambda t, done, todo: boards.__setitem__(key, {'solved':done, 'open':todo})
        draw(43); module.board = keep
    (OUT.parent/'partial-results.json').write_text(
        json.dumps(boards,ensure_ascii=False,sort_keys=True,indent=1)+'\n',encoding='utf-8')
    (OUT.parent/'film-captions.json').write_text(
        json.dumps(data,ensure_ascii=False,sort_keys=True,indent=1)+'\n',encoding='utf-8')
def preview(n):
    script=_load(n)
    sheet=cr.ImageSurface(cr.FORMAT_RGB24,1920,1620)
    ctx=cr.Context(sheet)
    for i in range(24):
        ctx.set_source_surface(_render(n,script,2.10+i*2.5,.25),480*(i%4),270*(i//4))
        ctx.paint()
    tmp=f'/tmp/film{n:02d}'
    sheet.write_to_png(tmp+'.png')
    subprocess.run(['ffmpeg','-v','error','-y','-i',tmp+'.png','-q:v','2',tmp+'.jpg'],check=True)
def render(n):
    import av
    script=_load(n)
    name='other-%02d-'%(n%100)+('solution' if n>=100 else 'problem')
    out=OUT/(name+'.mp4')
    tmp=OUT/(name+'-render.mp4')
    OUT.mkdir(exist_ok=True,parents=True)
    print('Starting',name,flush=True)
    tic=time.monotonic()
    with av.open(str(tmp),mode='w',options={'movflags':'+faststart'}) as container:
        stream=container.add_stream('libx264',rate=30)
        codec=stream.codec_context
        codec.width,codec.height=1920,1080
        codec.pix_fmt='yuv420p'
        codec.thread_count=2
        codec.options={'preset':'veryfast','crf':'19','profile':'high','x264-params':'keyint=90:min-keyint=15:scenecut=0:ref=2:rc-lookahead=12'}
        # Reuse the swscale context and video planes for efficient rendering.
        rgb=av.VideoFrame(1920,1080,'bgra')
        sw=av.video.reformatter.VideoReformatter()
        for i in range(1800):
            surface=_render(n,script,i/30)
            rgb.planes[0].update(surface.get_data())
            f=sw.reformat(rgb,format='yuv420p')
            f.pts=i
            for pkt in stream.encode(f):container.mux(pkt)
            if i%450==449:print(n,i+1,round(time.monotonic()-tic,2),flush=True)
        for pkt in stream.encode(None):container.mux(pkt)
    tmp.replace(out)
    subprocess.run(['ffmpeg','-y','-loglevel','error','-ss','2.32','-i',str(out),'-frames:v','1','-vf','scale=960:540','-q:v','3',str(out.with_suffix('.jpg'))],check=True)
    print('Rendered',out,out.stat().st_size,flush=True)
if __name__=='__main__':
    sys.modules['film']=sys.modules[__name__]
    args=argparse.ArgumentParser(description=__doc__)
    args.add_argument('--frame',nargs=2)
    args.add_argument('--preview',action='store_true')
    args.add_argument('--captions',action='store_true',help='Export captions for the website')
    args.add_argument('numbers',type=int,nargs='*')
    opts=args.parse_args()
    if opts.captions:captions()
    if opts.frame:
        n=int(opts.frame[0])
        _render(n,_load(n),float(opts.frame[1])).write_to_png(f'/tmp/frame{n:02d}.png')
    for n in opts.numbers:
        (preview if opts.preview else render)(n)

