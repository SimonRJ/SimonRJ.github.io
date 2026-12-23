"""One-minute animations for the four counting questions Other-16 to Other-19."""
from film import *

scripts = {}


def _on(t, start, stop, d=.43):
    return smooth(t,start,d)*(1-smooth(t,stop-d,d))


def _mix(a,b,p):
    return tuple(lerp(x,y,p) for x,y in zip(a,b))


def _diamond16(x,y,s):
    return [(x,y+s),(x-1.19*s,y),(x+1.19*s,y),(x,y-s)]


def _mini16(x,y,s,hot,a,lit):
    pts = _diamond16(x,y,s)
    for i,j in ((0,1),(0,2),(1,3),(2,3)):
        line(*pts[i],*pts[j],DIM,3,a)
    for i,pt in enumerate(pts):
        dot(*pt,12,DIM,a)
        if i in hot:
            dot(*pt,20*lit,GOLD,a)
            circle(*pt,32,GOLD,3,a*sin(pi*lit))


def _middle16(t,y,size,start):
    # One cell per 5-element subset of a 10-element set, 21 columns by 12 rows.
    for i in range(252):
        x=960+(i%21-10)*size
        yy=y+(i//21-5.5)*size
        a=smooth(t,start+.0048*i,.33)
        p=smooth(t,start+1.35+.007*i,.42)
        flip=smooth(t,start+3.8+.004*i,.4)
        f0,f1=bool(i*i%13<4),bool((i+3)**3%17<9)
        v=lerp(f0,f1,flip)*p
        rect(x,yy,.8*size,.8*size,DIM,1.7,a,fade(CYAN,v))


def draw16(t):
    if t<18:
        if not scene(t,3.2,18):return
        # Hasse diagram of all subsets of a two-element set.
        move=smooth(t,6.9,1.25)
        pts=_diamond16(960-365*move,440,281)
        edges=[(0,1),(0,2),(1,3),(2,3)]
        for i,(u,v) in enumerate(edges):
            line(*pts[u],*pts[v],DIM,4,p=smooth(t,4+.37*i,1))
        bad=_on(t,7.2,12.95)
        good=smooth(t,13,.65)
        line(*pts[1],*pts[3],RED,7,bad,p=smooth(t,8.4,1.2))
        for i,(x,y) in enumerate(pts):
            a=smooth(t,3.3+i*.56,.62)
            s=['∅','{1}','{2}','{1, 2}'][i]
            color=CYAN
            r=83 if i==3 else 72
            dot(x,y,r,BG,a)
            circle(x,y,r,color,4,a,fill=fade(color,.1))
            if i in (1,3):
                circle(x,y,r+12,RED,6,bad,p=smooth(t,7.6+1.6*(i==3),.9))
            if i in (1,2):
                circle(x,y,r+12,MINT,6,good,p=smooth(t,13.1+.86*(i==2),1))
            text(x,y,s,55,WHITE,a,'math')
        text(1420,306,'{1}  ⊂  {1, 2}',77,RED,bad,'math')
        text(1420,458,'One contains the other',51,WHITE,_on(t,9.3,12.95))
        text(1420,600,'Not allowed',59,RED,_on(t,10.8,12.95))
        text(1420,306,'{1}   and   {2}',76,MINT,good,'math')
        text(1420,458,'Neither contains the other',51,WHITE,smooth(t,14.25))
        text(1420,600,'An antichain',61,MINT,smooth(t,15.45))
        return
    if t<33:
        if not scene(t,18,33):return
        for i,hot in enumerate([(),(0,),(1,),(2,),(3,),(1,2)]):
            x=430+530*(i%3)
            y=230+328*(i//3)
            start=[18.1,20.0,21.5,23,24.5,26.35][i]
            p=smooth(t,start,.7)
            _mini16(x,y+24*(1-p),95,hot,p,smooth(t,start+.36,.67))
            text(x,y+151,['Choose none','One set','One set','One set','One set','Two sets'][i],44,GRAY,p)
        for i,label in enumerate(('1','+','4','+','1','=','6')):
            text(960+102*(i-3),796,label,70,GOLD if i==6 else WHITE,smooth(t,28.45+.39*i,.5),'math')
        return
    if t<41:
        if not scene(t,33,41):return
        text(960,105,'Antichains on three elements',60,CYAN)
        # All 20 antichains in 2^[3], each shown exactly once.
        for i,choice in enumerate(_choices16):
            x=300+330*(i%5)
            y=235+152*(i//5)
            p=smooth(t,33.35+i*.215,.45)
            for u,v in _edges16:
                x1,y1=_pts16[u]
                x2,y2=_pts16[v]
                line(x+x1,y+y1,x+x2,y+y2,DIM,2,p*.65)
            for j,(u,v) in enumerate(_pts16):
                selected=j in choice
                dot(x+u,y+v,(11 if selected else 7)*p,GOLD if selected else DIM,p)
        text(960,816,'M(3) = 20',63,GOLD,smooth(t,38.15,.9),'math')
        return
    if t<46:
        if not scene(t,41,46):return
        text(960,151,'Nine elements',62,CYAN)
        text(960,308,'M(9)',85,WHITE,style='math')
        for i,s in enumerate('286386577668298411128469151667598498812366'):
            a=smooth(t,41.6+.055*i,.46)
            text(960+40*(i-20.5),481+30*(1-a),s,59,GOLD,a,'math')
        line(120,566,1800,566,DIM,3,p=smooth(t,41.7,2.45))
        text(960,680,'42 digits',66,WHITE,smooth(t,44,.6))
        return
    if t<52:
        if not scene(t,46,52):return
        text(960,104,'Ten elements',62,CYAN)
        _middle16(t,438,41,46.25)
        text(960,784,'252 sets of size five',59,WHITE,smooth(t,47.7,.65))
        return
    if scene(t,52,60):
        end(16,'How many antichains on ten elements?')
        _middle16(t,513,24,52.1)
        text(960,757,'M(10)  ≥  2²⁵²',78,GOLD,smooth(t,54.5,.8))


_pts16=[(0,58),(-84,20),(0,20),(-84,-20),(84,20),(0,-20),(84,-20),(0,-58)]
_edges16=[(i,j) for i in range(8) for j in range(8) if i&j==i and (i^j).bit_count()==1]
_choices16=[s for k in range(4) for s in itertools.combinations(range(8),k)
            if all(i&j!=i for i,j in itertools.combinations(s,2))]
assert len(_choices16)==20

scripts[16]=('Dedekind numbers',[
    (0,'Start with two numbers, 1 and 2. Here are all\nfour subsets, including the empty set.'),
    (7,'Choose some of the sets. The rule is that no\nchosen set can contain another one.'),
    (13,'You can choose the two sets in the middle\ntogether. A selection like this is an antichain.'),
    (18,'Choosing nothing counts. You can also choose\nany one of the four sets on its own.'),
    (25,'Add the one allowed pair. That makes six\nantichains, the second Dedekind number.'),
    (33,'With three numbers there are eight subsets.\nThe gold dots show all twenty antichains.'),
    (41,'With nine numbers, even writing down the\nanswer takes forty-two digits.'),
    (46,'With ten, there are 252 sets of size five.\nYou can choose or skip each one freely.'),
    (52,'That alone gives two to the power 252 choices.\nHow many are there when all sizes are allowed?')
],draw16)


def _regular17(x,y,r,n,rot=-pi/2):
    return [(x+r*cos(rot+tau*i/n),y+r*sin(rot+tau*i/n)) for i in range(n)]


def _vertices17(pts,t,start,d=.25,a=1,r=19):
    for i,pt in enumerate(pts):
        dot(*pt,r*smooth(t,start+i*d,.4),WHITE,a)


def _clique17(pts,t,start,c,d=.18,w=5):
    for i,(u,v) in enumerate(itertools.combinations(pts,2)):
        line(*u,*v,c,w,p=smooth(t,start+i*d,.52))
    _vertices17(pts,t,start-.2,.09)


def draw17(t):
    if t<14:
        if not scene(t,3.2,14):return
        # K5 as the union of two edge-disjoint five-cycles.
        wide=smooth(t,8.0,1.3)
        x=960-wide*434
        pts=_regular17(x,427,328,5)
        for i in range(5):
            line(*pts[i],*pts[(i+1)%5],RED,7,p=smooth(t,3.65+.39*i,.48))
            line(*pts[2*i%5],*pts[(2*i+2)%5],BLUE,7,p=smooth(t,5.65+.39*i,.48))
        _vertices17(pts,t,3.2,.23)
        text(x,801,'Five points',50,GRAY,smooth(t,4.3))
        for i,c in enumerate([RED,BLUE]):
            start=8.45+i*2.15
            ys=225+i*388
            side=_regular17(1235,ys,145,5)
            seq=[side[(1+i)*j%5] for j in range(5)]
            path(seq,c,5,p=smooth(t,start,1.55),closed=True)
            _vertices17(side,t,start,.11,r=11)
            text(1610,ys,'No triangle',49,c,smooth(t,start+1.16))
        return
    if t<28:
        if not scene(t,14,28):return
        p=_regular17(629,446,343,6,pi)
        # Five edges from a chosen vertex. The opposed three are red.
        for i,j in itertools.combinations(range(1,6),2):
            line(*p[i],*p[j],DIM,3,.47*(1-smooth(t,19.3)),smooth(t,14.9+i*.15,.9))
        for i in range(1,6):
            c=BLUE if i in (1,5) else RED
            line(*p[0],*p[i],c,6,p=smooth(t,16.25+(i-1)*.7,.78))
        _vertices17(p,t,14.08,.23)
        circle(*p[0],39,GOLD,5,p=smooth(t,15.25,.7))
        text(1427,212,'Five edges',63,WHITE,smooth(t,16.2))
        for i in range(5):
            c=BLUE if i in (0,4) else RED
            x=1217+i*105
            line(x,335,x,428,c,8,p=smooth(t,16.83+i*.7,.47))
            dot(x,335,11,WHITE,smooth(t,16.83+i*.7,.4))
            dot(x,428,11,WHITE,smooth(t,17.15+i*.7,.4))
        for i in range(1,6):
            if i in (1,5):continue
            circle(*p[i],41,GOLD,5,p=smooth(t,21.2+(i-2)*1.08,.8))
            circle(1217+105*(i-1),380,35,GOLD,4,p=smooth(t,21.2+(i-2)*1.08,.8))
        text(1427,563,'At least three',55,GOLD,smooth(t,23.32))
        text(1427,652,'of one colour',55,GOLD,smooth(t,23.85))
        for k,(i,j) in enumerate(((2,3),(3,4),(4,2))):
            line(*p[i],*p[j],GOLD,4,p=smooth(t,24.8+.65*k,.72),dash=True)
        return
    if t<40.5:
        if not scene(t,28,40.5):return
        # Keep exactly the three selected neighbours, then compare both cases.
        for i,x in enumerate((520,1400)):
            a=smooth(t,28 if not i else 33.5,.8)
            if a<=0:continue
            hub=(x-300,436)
            u,v,w=(x+50,176),(x+300,436),(x+50,696)
            for j,pt in enumerate((u,v,w)):
                line(*hub,*pt,RED,6,a)
            for j,(s,e) in enumerate(((u,v),(v,w),(w,u))):
                line(*s,*e,DIM,3,a,p=1,dash=True)
                if i or j==0:
                    line(*s,*e,BLUE if i else RED,7,a,p=smooth(t,34.1+.77*j if i else 29.1,1))
            triangle=(u,v,w) if i else (hub,u,v)
            col=BLUE if i else RED
            b=smooth(t,36.44 if i else 30.3,1)
            path(triangle,col,8,b,closed=True,fill=fade(col,.23))
            for dot_xy in (hub,u,v,w):dot(*dot_xy,19,WHITE,a)
            circle(*hub,39,GOLD,5,a)
            text(x,785,'Three blue edges' if i else 'One red edge suffices',51,col,b)
        return
    if t<46.5:
        if not scene(t,40.5,46.5):return
        # A concrete two-colouring of K6 extending the pentagon.
        pts=_regular17(504,438,317,5)+[(504,438)]
        for i in range(5):
            line(*pts[i],*pts[(i+1)%5],RED,4,p=smooth(t,40.6,.9))
            line(*pts[i],*pts[(i+2)%5],BLUE,4,p=smooth(t,40.75,.9))
            line(*pts[5],*pts[i],RED if i in (0,1,3) else BLUE,5,p=smooth(t,41.75+i*.17,.62))
        path([pts[i] for i in (0,1,5)],RED,9,smooth(t,42.95,.8),closed=True,fill=fade(RED,.34))
        _vertices17(pts,t,40.51,.22)
        text(1365,325,'R(3, 3) = 6',99,GOLD,smooth(t,42.05,.7),'math')
        text(1365,510,'The first size that',51,WHITE,smooth(t,43.12))
        text(1365,594,'forces a triangle',51,WHITE,smooth(t,43.86))
        return
    if t<52:
        if not scene(t,46.5,52):return
        for i,(x,c) in enumerate(((487,RED),(1433,BLUE))):
            pts=_regular17(x,431,306,5)
            _clique17(pts,t,46.78+i*1.75,c,.195,6)
            text(x,784,'All ten edges '+('red' if i==0 else 'blue'),52,c,smooth(t,48.65+i*1.72))
        text(960,431,'or',54,GRAY,smooth(t,48.2))
        return
    if scene(t,52,60):
        end(17,'When must five points agree?')
        text(960,410,'R(5, 5)',78,CYAN,smooth(t,52.42),'math')
        line(305,641,1615,641,DIM,3,p=smooth(t,53.2,1.94))
        for i in range(4):
            x=350+407*i
            start=53.3+i*.82
            a=smooth(t,start,.59)
            dot(x,641,16*a,GOLD)
            text(x,758,43+i,76,WHITE,a,'math')
        line(350,547,1571,547,GOLD,4,p=smooth(t,56.5,1.28))
        for i in (0,1):line(350+1221*i,547,350+1221*i,584,GOLD,4,p=smooth(t,56.5+i*1.28,.45))


scripts[17]=('Ramsey numbers and their growth',[
    (0,'Put five points in a ring. Join every pair,\nusing red around the edge and blue inside.'),
    (7.8,'Look for a triangle with all three sides\nthe same colour. Neither colour has one.'),
    (14,'Now take six points. Pick any one of them\nand look at its five connections.'),
    (20.8,'At least three must share a colour. Say they\nare red. Look at their three far ends.'),
    (28,'If even one edge between those ends is red,\nit completes a red triangle.'),
    (33.5,'Otherwise all three edges between them are\nblue, so they form a blue triangle.'),
    (40.5,'Six points always work. Five can fail.\nWe write this as R(3, 3) = 6.'),
    (46.5,'Now ask for five points with all ten edges\nthe same colour.'),
    (52,'The answer lies between 43 and 46. Which is it?\nHow fast does the answer grow for larger groups?')
],draw17)


# Colourings indexed from 1. Enumerate all 256 eight-letter words, and remove
# those with a monochromatic progression of each possible common difference.
def _has18(word,d):
    return any(word[i]==word[i+d]==word[i+2*d] for i in range(len(word)-2*d))


_words18=[''.join(row) for row in itertools.product('RB',repeat=8)]
_alive18=[_words18]
for _d in range(1,4):
    _alive18.append([w for w in _alive18[-1] if not _has18(w,_d)])
assert list(map(len,_alive18))==[256,68,44,6]
assert all(any(_has18(w+c,d) for d in range(1,5))
           for w in _alive18[-1] for c in 'RB')


def _row18(t,on,word,x,y,dx,r,step=.18,labels=True):
    for i,c in enumerate(word):
        p=smooth(t,on+step*i,.42)
        dot(x+dx*i,y,r*p,RED if c=='R' else BLUE)
        if labels:text(x+dx*i,y+102,str(i+1),60,WHITE,p,'math')


def _mark18(t,start,x,y,dx,r,idx,col,a=1,d=.31):
    for k,j in enumerate(idx):
        at=start+k*d
        xx=x+(j-1)*dx
        circle(xx,y,r+10,GOLD,4,a,p=smooth(t,at,d))
        if k<2:
            x2=x+(idx[k+1]-1)*dx
            line(xx+r+12,y,x2-r-12,y,col,4,a,p=smooth(t,at+d/2,d))


def draw18(t):
    if t<13:
        if not scene(t,3.2,13):return
        _row18(t,3.3,'BRRBRBBR',281,466,194,39,.27)
        text(960,103,'Three equally spaced numbers',62,WHITE)
        _mark18(t,5.57,281,466,194,39,[2,5,8],RED,d=.81)
        for i in (0,1):
            x=475+582*i
            a=smooth(t,7.97+i*1.5,.4)
            # Two identical translated arcs make the equal gaps visible.
            arc(x+291,466,291,pi,2*pi,GOLD,4,a,p=smooth(t,8+i*1.5,1.28))
            text(x+291,273,'+3',62,GOLD,smooth(t,8.76+i*1.5))
        text(960,761,'2,   5,   8',76,RED,smooth(t,10.72),'math')
        return
    if t<22:
        if not scene(t,13,22):return
        text(960,128,'Can we avoid all such triples?',61,WHITE)
        _row18(t,13.15,'RRBBRRBB',281,425,194,39,.12)
        for d in range(1,4):
            start=[14.3,17.45,19.85][d-1]
            interval=[.52,.58,.75][d-1]
            for i in range(8-2*d):
                time=start+interval*i
                p=_on(t,time,time+interval,.12)
                idx=[i+1,i+1+d,i+1+2*d]
                _mark18(t,time,281,425,194,39,idx,GOLD,p,.052)
            x=460+500*(d-1)
            text(x,696,'Gap '+str(d),54,GRAY,smooth(t,start))
            text(x,788,'all mixed',48,MINT,smooth(t,start+(8-2*d)*interval-.36))
        return
    if t<31:
        if not scene(t,22,31):return
        # One dot per colouring. Repack survivors on the right in the next scene.
        text(620,108,'Eight numbers',59,WHITE)
        for i,word in enumerate(_words18):
            tint=CYAN
            a=smooth(t,22+(i//16)*.061,.37)
            for d in range(1,4):
                if word not in _alive18[d]:
                    a*=1-.84*smooth(t,22.95+1.87*(d-1)+(i%16)*.044,.6)
                    break
            else:
                if t>28.2:tint=GOLD
            dot(309+41.5*(i%16),202+(i//16)*40,12,tint,a)
        for i,(cap,count) in enumerate(zip(['All choices','Avoid gap 1','Also gap 2','Also gap 3'],[256,68,44,6])):
            y=221+i*158
            at=[22.3,23.5,25.37,27.24][i]
            text(1117,y,cap,50,GRAY,smooth(t,at),align='left')
            text(1698,y,str(count),72,CYAN if i<3 else GOLD,smooth(t,at+.65),'math',align='right')
        for i,s in enumerate(_alive18[-1]):
            j=_words18.index(s)
            circle(309+41.5*(j%16),202+40*(j//16),19,GOLD,3,p=smooth(t,28.33+.25*i,.49))
        return
    if t<43.5:
        if not scene(t,31,43.5):return
        # The six survivors in the two possible extensions. Ring the exact
        # arithmetic progression created by either choice of the ninth dot.
        for k,c in enumerate('RB'):
            col=RED if not k else BLUE
            x=171+k*897
            a=31.08+k*.84
            text(x+340,88,'Add '+('red' if k==0 else 'blue'),58,col,smooth(t,a+.7))
            for j in range(9):
                text(x+85*j,175,str(j+1),47,GOLD if j==8 else GRAY,smooth(t,a+j*.078),'math')
            for i,w in enumerate(_alive18[-1]):
                y=263+i*101
                _row18(t,a+i*.29,w,x,y,85,18,.045,False)
                start=33.89+k*4.5+i*.64
                dot(x+680,y,18*smooth(t,start,.25),col)
                d=next(d for d in range(1,5) if w[8-2*d]==w[8-d]==c)
                idx=[9-2*d,9-d,9]
                # Connect above the dots so intervening colours remain legible.
                xx=x+(8-2*d)*85
                line(xx,y-32,x+680,y-32,GOLD,3,.85,p=smooth(t,start+.13,.5))
                for j in range(3):
                    circle(x+(idx[j]-1)*85,y,27,GOLD,4,p=smooth(t,start+.08+j*.13,.29))
        return
    if t<52:
        if not scene(t,43.5,52):return
        text(960,151,'W(2, 3) = 9',92,GOLD,smooth(t,43.6),'math')
        text(844,332,'two colours',43,GRAY,smooth(t,44.35),align='right')
        text(1060,332,'three terms',43,GRAY,smooth(t,44.82),align='left')
        arrow(784,283,866,202,CYAN,3,p=smooth(t,44.37,.58))
        arrow(1135,283,969,202,CYAN,3,p=smooth(t,44.83,.58))
        line(225,616,1695,616,DIM,3,p=smooth(t,45.72,1.6))
        text(445,519,'Terms',52,GRAY,smooth(t,45.5))
        text(445,714,'Numbers needed',49,GRAY,smooth(t,45.83))
        for i,s in enumerate([9,35,178,1132,'?']):
            x=810+i*193
            b=smooth(t,46.23+i*.79,.54)
            text(x,519,i+3,64,WHITE,b,'math')
            text(x,714,s,70,GOLD if i in (0,4) else CYAN,b,'math')
        return
    if scene(t,52,60):
        end(18,'When must seven terms share a colour?')
        _row18(t,52.25,'RBBRBBRBBRBBRBBRBBR',204,534,84,21,.086,False)
        _mark18(t,54.1,204,534,84,21,list(range(1,20,3)),RED,1,.4)
        text(960,739,'W(2, 7)  ≥  3704',76,GOLD,smooth(t,56.54,.8),'math')


scripts[18]=('Van der Waerden numbers',[
    (0,'Colour the numbers from one to eight red or blue.\nCan you spot three equally spaced red numbers?'),
    (7.6,'Here they are. From two to five we add three.\nFrom five to eight we add three again.'),
    (13,'Try a different colouring. Check every triple\nat gaps of one, two and three. All mix colours.'),
    (22,'Each dot now stands for a whole colouring.\nRemove those with a single-colour triple.'),
    (27.5,'Only six of the 256 choices survive.\nCan any of them stretch to nine numbers?'),
    (33.5,'Put red at the end of each row. Every time,\nthree equally spaced red numbers appear.'),
    (38.5,'Try blue instead. All six rows now contain\na blue triple.'),
    (43.5,'Nine numbers force a triple. Longer patterns\ncan require many more numbers.'),
    (52,'For seven terms we need at least 3704 numbers.\nWhat is the exact threshold?')
],draw18)


# Generate all short walks in lattice coordinates so every miniature corresponds
# to a distinct choice of ordered steps. Rotations and reflections are retained.
_dirs19=[(1,0),(0,-1),(-1,0),(0,1)]
_walks19=[ [((0,0),)] ]
for _k in range(4):
    _next19=[]
    for _walk in _walks19[-1]:
        for _vx,_vy in _dirs19:
            _last=(_walk[-1][0]+_vx,_walk[-1][1]+_vy)
            if _last not in _walk:_next19.append(_walk+(_last,))
    _walks19.append(_next19)
assert list(map(len,_walks19))==[1,4,12,36,100]


def _grid19(t,on,x,y,n,m,ds):
    for i in range(m+1):
        line(x,y+i*ds,x+n*ds,y+i*ds,DIM,2,.43,p=smooth(t,on+i*.064,.6))
    for j in range(n+1):
        line(x+j*ds,y,x+j*ds,y+m*ds,DIM,2,.43,p=smooth(t,on+j*.042,.6))
        for i in range(m+1):
            dot(x+j*ds,y+i*ds,5,GRAY,.72*smooth(t,on+.23+.047*(i+j),.48))


def _tracer19(t,pts,on,speed,col=CYAN,r=18,w=8):
    dot(*pts[0],r,GOLD,smooth(t,on-.47,.47))
    for i,(u,v) in enumerate(zip(pts,pts[1:])):
        p=smooth(t,on+i*speed,speed)
        if p<=0:break
        line(*u,*v,col,w,p=p)
        if p<1:dot(*_mix(u,v,p),r,col)
        dot(*v,r*.7,col,p)
    circle(*pts[0],r+6,GOLD,3,smooth(t,on-.47,.47))
    return on+(len(pts)-1)*speed


def _turn19(v,i):
    x,y=v
    return ((x,y),(-y,x),(-x,-y),(y,-x))[i%4]


def draw19(t):
    if t<14:
        if not scene(t,3.2,14):return
        _grid19(t,3.21,162,166,8,5,116)
        pts=[(278,630),(394,630),(394,514),(510,514),(626,514),
             (626,398),(742,398),(742,514)]
        _tracer19(t,pts,4.1,.46)
        text(1455,251,'One step at a time',54,WHITE,smooth(t,4.14))
        text(1455,372,'Up, down, left or right',45,GRAY,smooth(t,5.32))
        danger=_on(t,7.56,11.1,.54)
        circle(*pts[4],40,RED,5,danger,p=smooth(t,7.61,.64))
        arrow(725,514,648,514,RED,7,danger,smooth(t,8.38,.72))
        text(1455,526,'Already visited',55,RED,danger)
        for ss in (-1,1):
            line(598,514+ss*28,654,514-ss*28,RED,6,danger,smooth(t,9.24,.48))
        more=[pts[-1],(858,514),(858,398),(974,398),(974,282)]
        for i,(u,v) in enumerate(zip(more,more[1:])):
            p=smooth(t,10.93+.49*i,.49)
            line(*u,*v,MINT,8,p=p)
            dot(*_mix(u,v,p),13,MINT,p)
        text(1455,526,'New points only',56,MINT,smooth(t,11.3))
        return
    if t<28:
        if not scene(t,14,28):return
        # Four possible first steps from a common point. The twelve choices
        # of two steps separate into four small diagrams, then twelve paths.
        sep=smooth(t,18.02,1.67)
        for i in range(4):
            x=lerp(960,309+434*i,sep)
            y=lerp(438,434,sep)
            size=lerp(199,105,sep)
            def pt(v):
                dx,dy=_turn19(v,i)
                return (x+dx*size,y+dy*size)
            u,v=pt((-1,0)),pt((0,0))
            # At the start all four gold dots coincide in the centre.
            start=_mix((960,438),u,sep)
            initial=_turn19((199,0),i)
            target=_mix((960+initial[0],438+initial[1]),v,sep)
            arrow(*start,*target,CYAN,7,p=smooth(t,14.4+i*.67,.7),head=23)
            dot(*start,14,GOLD,smooth(t,14.02,.25))
            for j,d in enumerate(((1,0),(0,1),(0,-1))):
                endpt=pt(d)
                arrow(*v,*endpt,MINT,6,p=smooth(t,19.7+i*.64+j*.35,.56))
            dot(*v,8,CYAN,smooth(t,19.78,.28))
        text(960,95,'First step',57,WHITE,_on(t,14.04,18.95))
        text(960,95,'Second step',57,WHITE,_on(t,19,24.1))
        text(960,95,'Third step',57,WHITE,smooth(t,24.12))
        text(960,776,'4 choices',62,CYAN,_on(t,16.85,19.57))
        text(960,776,'4 × 3 = 12',77,GOLD,_on(t,21.96,24.08),'math')
        if t>24:
            for i in range(4):
                for j,d in enumerate(((1,0),(0,1),(0,-1))):
                    dx,dy=_turn19(d,i)
                    x,y=309+434*i+105*dx,434+105*dy
                    for k in (-1,0,1):
                        tx,ty=_turn19((dx,dy),k)
                        arrow(x,y,x+67*tx,y+67*ty,PURPLE,4,p=smooth(t,24+i*.32+j*.16+k*.03,.52),head=14)
        text(960,776,'4 × 3 × 3 = 36',77,GOLD,smooth(t,25.42),'math')
        return
    if t<39.5:
        if not scene(t,28,39.5):return
        text(960,116,'36 × 3 = 108',80,WHITE,smooth(t,28.2),'math')
        text(960,222,'Possible fourth steps',48,GRAY,smooth(t,29.17))
        for i in range(8):
            x,y=329+420*(i%4),398+244*(i//4)
            start=29.75+.57*i
            pts=[(-1,1),(1,1),(1,-1),(-1,-1)]
            if i>=4:pts=[(-u,v) for u,v in pts]
            pts=[(x+66*u,y+66*v) for u,v in [_turn19(v,i) for v in pts]]
            for j in range(3):
                arrow(*pts[j],*pts[j+1],CYAN,5,p=smooth(t,start+j*.27,.27),head=22)
            dot(*pts[0],13,GOLD,smooth(t,start-.26,.34))
            arrow(*pts[-1],*pts[0],RED,6,p=smooth(t,start+.81,.42),head=27)
            circle(*pts[0],25,RED,4,p=smooth(t,start+1.23,.48))
        text(960,799,'108 − 8 = 100',70,GOLD,smooth(t,36.5,.9),'math')
        return
    if t<46:
        if not scene(t,39.5,46):return
        text(960,95,'All 100 four-step walks',63,WHITE)
        for i,walk in enumerate(_walks19[4]):
            xx,yy=zip(*walk)
            dx=(min(xx)+max(xx))/2
            dy=(min(yy)+max(yy))/2
            x,y=221+164*(i%10),186+70*(i//10)
            pts=[(x+13*(x0-dx),y+13*(y0-dy)) for x0,y0 in walk]
            on=39.76+.042*i
            dot(*pts[0],5,GOLD,smooth(t,on,.2))
            path(pts,CYAN,3.5,p=smooth(t,on,.62))
            dot(*pts[-1],3.4,CYAN,smooth(t,on+.44,.22))
        return
    if t<52:
        if not scene(t,46,52):return
        text(960,94,'Longer walks',57,WHITE)
        line(200,743,1720,743,DIM,3,p=smooth(t,46.12,.76))
        for i,n in enumerate([100,284,780,2172,5916,16268]):
            start=46.42+i*.73
            x=327+237*i
            h=530*n/16268*smooth(t,start,.83)
            rect(x,743-h/2,138,h,None,0,1,fade(CYAN,.9))
            text(x,743-h-55,f'{n:,}',48,GOLD,smooth(t,start+.42,.48))
            text(x,810,str(i+4)+' steps',42,GRAY,smooth(t,start,.4))
        return
    if scene(t,52,60):
        end(19,'How many walks have n steps?')
        _grid19(t,52.28,240,393,20,6,72)
        cells=[(0,5),(1,5),(2,5),(2,4),(2,3),(3,3),(3,2),(4,2),(4,3),(4,4),
               (4,5),(5,5),(6,5),(6,4),(6,3),(7,3),(8,3),(8,2),(7,2),(7,1),
               (8,1),(9,1),(10,1),(10,2),(10,3),(10,4),(10,5),(11,5),(12,5),
               (12,4),(12,3),(13,3),(13,4),(14,4),(15,4),(15,3),(15,2),
               (16,2),(17,2),(18,2),(18,3),(19,3),(19,4),(20,4)]
        _tracer19(t,[(240+72*x,393+72*y) for x,y in cells],53.06,.137)


scripts[19]=('Counting self-avoiding walks',[
    (0,'Start at the gold dot. Move one step at\na time along the grid lines.'),
    (7.5,'Never visit a point twice. This red arrow\nleads to a point we already used.'),
    (14,'How many walks can you make? The first\nstep has four possible directions.'),
    (19,'Going straight back is forbidden. That leaves\nthree choices for the second step.'),
    (24,'The third step also has three choices.\nSo there are 36 walks of three steps.'),
    (29,'A fourth step suggests 108 walks.\nBut watch these eight paths close a square.'),
    (34.5,'Each lands back on its starting point.\nTake away those eight and 100 remain.'),
    (40,'Here are all 100. We count different directions\nseparately, even when the shapes match.'),
    (46,'As walks get longer, more of the old path\ncan get in the way.'),
    (52,'Can we find a formula for the count and\npredict how fast it grows?')
],draw19)
