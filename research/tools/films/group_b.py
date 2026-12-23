"""Films about words, folded maps, lattices and squares in progressions."""
from film import *

scripts={}

def _during(t,start,stop,d=.4):
    return smooth(t,start,d)*(1-smooth(t,stop-d,d))

def _digit(x,y,k,a=1,size=98,c=None):
    text(x,y,k,size,c or [CYAN,GOLD,PURPLE][int(k)-1],a,'math')

def draw09(t):
    orders=['123','231','312','213','132','321']
    starts=[0,1,2,4,5,6]
    word='123121321'
    if t<32:
        if not scene(t,3.2,32): return
        # Compress an 18-letter concatenation into a word with overlaps.
        scale=smooth(t,6.7,1.35)
        heading=smooth(t,6.85,.4)
        text(960,109,'Six orders of three symbols',62,WHITE,1-heading)
        text(960,109,'18 symbols',62,WHITE,_during(t,7.25,13.5))
        text(960,109,'9 symbols',62,WHITE,smooth(t,13.5,.6))
        merge=smooth(t,12,3.6)
        for j,s in enumerate(orders):
            x=lerp(490+(j%3)*470,270+j*276,scale)
            y=lerp(334+(j//3)*316,679,scale)
            a=smooth(t,3.32+j*.42,.66)
            for k,c in enumerate(s):
                _digit(x+(k-1)*(95-30*scale),y+40*(1-a),c,a,106-scale*24)
                b=smooth(t,8.1+j*.46,1)
                xx=lerp(x+65*(k-1),960+(j*3+k-8.5)*88,b)
                yy=lerp(y,343,b)
                # Later copies land directly over their predecessors.
                dx=lerp(xx,960+(starts[j]+k-4)*148,merge)
                if b and (merge<1 or j==0 or k==2 or (j==3 and k==1)):
                    offs = (k == 0 or (k == 1 and j != 3)) and j != 0
                    _digit(dx,yy+(1 if k==0 else -1)*(104*sin(pi*merge) if offs else 0),c,b,84+26*merge)
            if 7<t<12.8:
                line(960+(j*3-8.5)*88-35,423,960+(j*3-6.5)*88+35,423,GRAY,3,
                     _during(t,8.65+j*.46,12.8),smooth(t,8.65+j*.46,.6))
        if t>=15.5:
            line(131,534,1789,534,DIM,3,p=smooth(t,15.5,1.5))
            pos=sum(smooth(t,at,.77) for at in [18,19.95,21.9,24.85,26.85,28.85])
            bad=_during(t,22.28,25.37)
            xc=960+(pos-3)*148
            rect(xc,343,422,169,GOLD,4,smooth(t,15.52)*(1-bad),r=20)
            rect(xc,343,422,169,RED,4,bad,r=20)
            text(960,482,'1 repeats',43,RED,bad)
            for j,at in enumerate([16.1,18.75,20.7,25.55,27.55,29.55]):
                x=270+j*276
                p=smooth(t,at,1.04)
                line(x-96,758,x+96,758,MINT,6,p=p)
                for k in range(3):
                    dot(960+(starts[j]+k-4)*148,446,8,MINT,_during(t,at,at+1.18,.22))
                    if 0<p<1:
                        dot(lerp(960+(starts[j]+k-4)*148,x+(k-1)*65,p),
                            lerp(446,758,p),7,MINT,sin(p*pi))
        return
    if t<46:
        if not scene(t,32,46): return
        text(960,106,'Could 8 symbols be enough?',62)
        for i,c in enumerate('12312312'):
            x=960+(i-3.5)*161
            text(x,300,'?',86,DIM,1-smooth(t,38 if i<3 else 39.45+.85*(i-3),.34),'math')
            _digit(x,300,c,smooth(t,38 if i<3 else 39.45+.85*(i-3),.44),105)
        for j in range(6):
            x=960+(j-2.5)*161
            p=smooth(t,32.5+j*.68,.85)
            line(x-222,411+49*j,x+222,411+49*j,GOLD,5,1-smooth(t,37.6),p)
        text(960,775,'6 windows for 6 different orders',51,GOLD,_during(t,36,38.3))
        for j in range(4):
            x=960+(j-2.5)*161
            p=_during(t,38+j*.88,40+j*.88,.42)
            rect(x,300,469,164,GOLD,4,p,r=14)
            if j<3:
                u=x-161
                path([(u+483*k/39,409+110*sin(pi*k/39)) for k in range(40)],
                     CYAN,4,p,smooth(t,38.5+j*.85,1.02))
        for j in [0,3]:
            x=960+(j-2.5)*161
            a=smooth(t,42.32+(j/3)*.45)
            rect(x,300,465,164,ORANGE,5,a,r=14)
            text(x,470,'123',65,ORANGE,a,'math')
        text(960,692,'One order repeats',60,ORANGE,smooth(t,43.5))
        return
    if t<52:
        if not scene(t,46,52):return
        text(960,129,'The shortest possible lengths',58)
        text(450,342,'symbols',50,GRAY,align='right')
        text(450,586,'length',50,GRAY,align='right')
        line(515,224,515,706,DIM,4,p=smooth(t,46,.65))
        for i,k in enumerate(['1','3','9','33','153','872','?']):
            x=644+178*i
            a=smooth(t,46.45+i*.61,.7)
            text(x,342,i+1,74,CYAN,a,'math')
            text(x,586,k,82,GOLD if i==6 else WHITE,smooth(t,46.88+i*.61,.7),'math')
        line(150,457,1800,457,DIM,4,p=smooth(t,46.4,3.7))
        return
    if scene(t,52,60):
        end(9,'How short can a superpermutation be?')
        text(960,422,'For seven symbols',54,CYAN,smooth(t,52.35))
        for i in range(6):
            x=325+254*i
            a=smooth(t,53.1+.62*i,.72)
            line(x,587,x,630,GRAY,4,a)
            text(x,709,f'{5900+i:,}',66,GOLD,a,'math')
        line(325,608,1595,608,GOLD,5,p=smooth(t,53.4,3.1))
        text(960,812,'Bounds recorded in December 2026',40,GRAY,smooth(t,57.2))

scripts[9]=('Shortest superpermutations',[
    (0,'You can arrange the digits 1, 2 and 3\nin six different orders.'),
    (7,'Write the six orders one after another.\nThat takes eighteen digits. Can we save space?'),
    (13,'Let neighbouring orders share digits.\nNow the whole string is only nine digits long.'),
    (18,'Slide a window along the string. Each step\ndrops one digit and brings in the next.'),
    (23,'Skip 121 because it repeats a digit.\nThe other windows give all six orders!'),
    (31.5,'Eight digits would give exactly six windows.\nEvery window would have to count.'),
    (38,'Then each new digit must replace the one\nthat left. The same orders start repeating.'),
    (46,'So nine is best. We know the shortest lengths\nfor up to six symbols.'),
    (52,'For seven symbols, six lengths remain possible.\nWhich is the shortest that works?')
],draw09)


# For a strip, a legal layer order is equivalent to noncrossing same-side arcs.
def _legal4(order):
    paired=tuple(sorted([order.index(1),order.index(2)]))
    return paired not in ((0,2),(1,3))

_FOLD4=[p for p in itertools.permutations(range(1,5)) if _legal4(p)]
_INK=[CYAN,GOLD,PURPLE,MINT]

def _strip10(x,order,t,begin):
    for i,v in enumerate(order):
        y=210+i*167
        a=smooth(t,begin+i*.23,.46)
        line(x-166,y,x+166,y,_INK[v-1],10,a)
        text(x,y-54,v,60,_INK[v-1],a,'math')
    for k in range(3):
        i,j=[order.index(v) for v in (k+1,k+2)]
        r=83.5*abs(j-i)
        sign=1 if k!=1 else -1
        side=x+166*sign
        y=210+83.5*(i+j)
        v=smooth(t,begin+1.35+1.3*k,1.15)
        arc(side,y,r,-pi/2,-pi/2+pi*sign,ORANGE if sign==1 else BLUE,6,p=v)

def draw10(t):
    if t<12.8:
        if not scene(t,3.2,12.8):return
        # Orthographic projection of a four-panel concertina. The hinge ends
        # are shared: every edge has constant 3D length during the motion.
        fold=smooth(t,6,5.85)
        theta=1.28*fold
        s=329
        pts=[(s*cos(theta)*(k-2),s*sin(theta)*(k%2-.5)) for k in range(5)]
        # Tilt the camera only while the folds lift off the table.
        tilt=.055*fold
        def project(i,d):
            x,z=pts[i]
            return (960+x*cos(tilt)+z*sin(tilt)+d*(48-38*fold),
                    452+.77*(z*cos(tilt)-x*sin(tilt))+d*128)
        for i in range(4):
            p=smooth(t,3.3+.32*i,.65)
            poly=[project(i,-1),project(i+1,-1),project(i+1,1),project(i,1)]
            path(poly,_INK[i],4,p,closed=True,fill=fade(_INK[i],.15))
            u,v=project(i,-1)
            a,b=project(i+1,1)
            text((u+a)/2,(v+b)/2,i+1,76,_INK[i],p,'math')
            if i>0:line(*project(i,-1),*project(i,1),WHITE,4,p,dash=True)
        text(960,93,'A strip of four stamps',56,WHITE,1-smooth(t,6))
        text(960,93,'Fold back and forth',56,WHITE,smooth(t,6.6))
        return
    if t<30:
        if not scene(t,12.8,30):return
        step=smooth(t,17.9,1.75)
        x=960-456*step
        text(x,82,'A legal stack',56,MINT)
        _strip10(x,[1,2,3,4],t,12.9)
        line(960,124,960,800,DIM,3,p=smooth(t,19.45,.9))
        text(1416,82,'Swap 2 and 3',56,CYAN,_during(t,19.72,25.7))
        _strip10(1416,[1,3,2,4],t,19.83)
        text(1416,82,'A crossing',56,ORANGE,smooth(t,25.7))
        cross=1416+166+sqrt(3)*83.5
        circ=smooth(t,25.3,1.1)
        circle(cross,460.5,44+9*sin(4*t),GOLD,5,p=circ)
        dot(cross,460.5,11,GOLD,smooth(t,26.6))
        for j,s in enumerate(['1   2   3   4','1   3   2   4']):
            text(x if j==0 else 1416,813,s,53,MINT if j==0 else RED,smooth(t,27+j*.7),'math')
        return
    if t<39:
        if not scene(t,30,39): return
        text(960,105,'Four stamps',59,WHITE)
        for i,order in enumerate(_FOLD4):
            x=378+388*(i%4)
            y=252+120*(i//4)
            for k,v in enumerate(order):
                p=smooth(t,30.48+i*.32+.07*k,.46)
                text(x+(k-1.5)*62,y+(1-p)*35,v,74,_INK[v-1],p,'math')
        text(960,780,'16 legal orders out of 24',55,MINT,smooth(t,36.2))
        return
    if t<52:
        if not scene(t,39,52): return
        text(960,93,'A two-by-two map',58)
        xy={1:(320,341),2:(579,341),3:(320,600),4:(579,600)}
        for k,(x,y) in xy.items():
            a=smooth(t,39.12+.21*k,.67)
            rect(x,y,259,259,WHITE,3,a,fill=fade(_INK[k-1],.16))
            text(x,y,k,82,_INK[k-1],a,'math')
        ring=[1,2,4,3]
        for j in range(8):
            cc=(ring if j<4 else [1,3,4,2])
            pathorder=(cc+cc)[j%4:j%4+4]
            t0=40.65+1.19*j
            active=_during(t,t0,t0+1.38,.25)
            x=1127+(j//4)*433
            y=260+(j%4)*126
            for k,v in enumerate(pathorder):
                text(x+64*(k-1.5),y,v,72,_INK[v-1],smooth(t,t0+.16*k,.38),'math')
                if k:
                    u,z=xy[pathorder[k-1]]
                    v1,z1=xy[v]
                    dx,dy=(v1-u)/259,(z1-z)/259
                    arrow(u+53*dx,z+53*dy,v1-53*dx,z1-53*dy,WHITE,4,active,
                          smooth(t,t0+.16*(k-1),.29))
            rect(x,y,333,110,GOLD,4,active,r=18)
        text(1337,771,'8 legal orders',54,MINT,smooth(t,49.9))
        return
    if scene(t,52,60):
        end(10,'How many different stacks can we make?')
        for j,(rows,cols,s) in enumerate([(1,4,'16'),(2,2,'8'),(3,3,'1,368'),(4,4,'300,608')]):
            x=324+424*j
            for i in range(rows):
                for k in range(cols):
                    b=74 if rows<4 else 63
                    a=smooth(t,52.43+1.38*j+.14*(i+k))
                    rect(x+(k-(cols-1)/2)*b,523+(i-(rows-1)/2)*b,b,b,CYAN,3,a,fill=fade(CYAN,.19))
            text(x,759,s,76,GOLD,smooth(t,53.4+j*1.38,.68),'math')

scripts[10]=('Map and stamp folding',[
    (0,'Imagine a strip of four stamps. Give each one\na number so you can tell them apart.'),
    (6,'Fold along the joins until the stamps sit\nin a single stack.'),
    (13,'Look from the side. The first fold goes right,\nthe next goes left, then right again.'),
    (19,'What if the middle two stamps swap places?\nThe same neighbours must still be joined.'),
    (25,'Now two folds cross on the right. The paper\nwould have to pass through itself.'),
    (31,'Of the 24 possible orders, just 16 work.\nCount each stack once, from top to bottom.'),
    (39,'Arrange the same four stamps in a square.\nNow they join in two directions.'),
    (45,'You can start at any corner and go either\nway round. That gives eight stacks.'),
    (52,'The counts grow quickly. Can we predict them\nfor any strip or rectangular map?')
],draw10)


# Two configurations found by a finite search. Check all triples independently.
_FIVE=[(0,0),(1,0),(0,1),(3,1),(3,2),(4,2),(1,3),(2,3),(2,4),(4,4)]
_EIGHT=[(0,0),(2,0),(3,1),(5,1),(0,2),(3,2),(6,3),(7,3),
        (5,4),(7,4),(1,5),(2,5),(4,6),(6,6),(1,7),(4,7)]

def _triples(pts):
    return [(a,b,c) for a,b,c in itertools.combinations(pts,3)
            if (a[0]-c[0])*(b[1]-c[1])==(b[0]-c[0])*(a[1]-c[1])]

assert not _triples(_FIVE) and not _triples(_EIGHT)

def _grid11(n,cx,cy,d,a=1):
    r=(n-1)*d/2
    for i in range(n):
        x=cx-r+i*d
        y=cy-r+i*d
        line(x,cy-r,x,cy+r,DIM,2,a*.65)
        line(cx-r,y,cx+r,y,DIM,2,a*.65)
        for j in range(n):dot(x,cy-r+j*d,6,GRAY,a)
    return lambda p:(cx-r+p[0]*d,cy-r+p[1]*d)

def draw11(t):
    if t<13:
        if not scene(t,3.2,13):return
        g=_grid11(5,545,448,155)
        text(1388,158,'Three on a line',59,WHITE,smooth(t,3.5))
        for j,(start,stop,lbl,trip) in enumerate([
           (3.3,6.2,'across',[(0,2),(2,2),(4,2)]),
           (6.15,9.2,'diagonally',[(0,0),(2,2),(4,4)]),
           (9.15,13,'any slope',[(0,1),(2,2),(4,3)])]):
            a=_during(t,start,stop)
            text(1388,380+111*j,lbl,54,ORANGE,smooth(t,start))
            line(1120,430+111*j,1656,430+111*j,ORANGE,3,a,smooth(t,start+.38,.89))
            x,y=g(trip[0])
            u,v=g(trip[2])
            line(x-33,y-(v-y)*33/620,u+33,v+(v-y)*33/620,ORANGE,5,a,smooth(t,start+.95,1.05))
            for k,p in enumerate(trip):
                dot(*g(p),26,ORANGE,a*smooth(t,start+.39*k,.42))
        return
    if t<45:
        if not scene(t,13,45):return
        g=_grid11(5,545,449,150)
        # Swap two columns in two of the rows: all row and column counts
        # remain the same but the starting set has one collinear triple.
        fixed=smooth(t,32.75,2.22)
        places=[(lerp(3,1,fixed),0) if i==1 else
                (lerp(1,3,fixed),1) if i==3 else xy for i,xy in enumerate(_FIVE)]
        conflict=_during(t,26.05,32.96)
        line(193,97,897,801,ORANGE,6,conflict,smooth(t,26.32,1.6))
        for j in range(5):
            a=13.25+1.12*j
            b=20+.92*j
            x,y=g((j,j))
            line(180,y,900,y,CYAN,6,_during(t,a,a+1.54),smooth(t,a,.87))
            line(x,90,x,799,PURPLE,6,_during(t,b,b+1.22),smooth(t,b,.78))
            text(956,y,'2',52,CYAN,smooth(t,a+.83,.43),'math')
            text(x,77,'2',52,PURPLE,smooth(t,b+.57,.5),'math')
        text(1429,193,'5 × 5 grid',57,WHITE)
        text(1429,377,'2 per row',56,CYAN,smooth(t,13.5))
        text(1429,504,'2 per column',56,PURPLE,smooth(t,20.4))
        text(1429,689,'10 points',58,GOLD,_during(t,18.5,26))
        text(1429,689,'3 on a diagonal',57,ORANGE,conflict)
        text(1429,689,'Exchange two points',49,GOLD,_during(t,33,36.6))
        if 36<t:
            pairs=list(itertools.combinations(range(10),2))
            q=linear(t,36.35,6)
            n=int(q*45)
            for i,(k,m) in enumerate(pairs):
                x,y=g(_FIVE[k])
                u,v=g(_FIVE[m])
                a=max(0,min(1,45*q-i))
                if a>0: line(x,y,u,v,MINT,3,.15+.85*max(0,1-(45*q-i)*.24),a)
            text(1429,689,f'{n} of 45 pairs',52,MINT,_during(t,36.6,42.8))
            text(1429,689,'10 points work',56,MINT,smooth(t,42.8))
        for i,p in enumerate(places):
            x,y=g(p)
            a=smooth(t,13.32+.56*i,.41)
            dot(x,y,25,CYAN,a,edge=BG)
            if i in (0,3,9):
                dot(x,y,25,ORANGE,conflict)
                circle(x,y,39,ORANGE,4,conflict,p=smooth(t,27+.49*(0,3,9).index(i),.67))
            if i in (1,3):
                dot(x,y,25,GOLD,_during(t,31.81,36))
                circle(x,y,40,GOLD,4,_during(t,31.7,36))
        return
    if t<52:
        if not scene(t,45,52):return
        g=_grid11(8,575,445,96)
        for i,p in enumerate(_EIGHT):
            a=smooth(t,45.14+.29*i,.44)
            dot(*g(p),21,CYAN,a,edge=BG)
        text(1410,260,'8 × 8 grid',61)
        text(1410,439,'16 points',70,GOLD,smooth(t,47.28))
        text(1410,608,'No three in line',55,MINT,smooth(t,49.95))
        return
    if scene(t,52,60):
        end(11,'Can we fit two points in each row?')
        text(960,461,'With no three in a straight line',55,CYAN,smooth(t,52.52))
        text(960,645,'D(n)  ≤  2n',102,GOLD,smooth(t,53.83,1.15),'math')
        line(687,744,1233,744,GOLD,4,p=smooth(t,55.42,1.8))
        text(960,814,'Can we always reach the bound?',45,GRAY,smooth(t,57.26))

scripts[11]=('The no-three-in-line problem',[
 (0,'Pick points on a square grid. Three on the same\nstraight line spoil your arrangement.'),
 (6.5,'Watch out for diagonals, too. Even a line that\ngoes two across and one down counts.'),
 (13,'A row can hold at most two points. With five\nrows, that gives a ceiling of ten.'),
 (20,'To reach ten, we also need exactly two points\nin each column. Is that enough?'),
 (26,'Look along the long diagonal. Three of the\npoints still line up.'),
 (32,'Move these two gold points across their rows.\nEach column still has two points.'),
 (37,'Try every pair. This time, none of their lines\nhits a third point. Ten works!'),
 (45,'On a chessboard we can even fit sixteen.\nAgain, every row has two.'),
 (52,'For an n by n grid with n at least 2,\ncan we always fit twice the side length?')
],draw11)


def _sq12(n):
    return isqrt(n)**2==n

def _six12(t):
    x0=232
    step=291
    for i,v in enumerate([1,25,49,73,97,121]):
        x=x0+step*i
        a=smooth(t,13+i*.84)
        if i:
            b=smooth(t,12.58+i*.84,.56)
            arrow(x-step+54,213,x-54,213,GOLD,4,p=b)
            text(x-step/2,145,'+24',56,GOLD,b,'math')
        text(x,357,v,94,WHITE,a,'math')
        if _sq12(v):
            m=isqrt(v)
            b=smooth(t,19.2+i*.77,.67)
            rect(x,357,208,155,CYAN,4,b,r=20)
            text(x,516,str(m)+'²',77,CYAN,b)
            for j in range(m):
                for k in range(m):
                    p=smooth(t,19.36+i*.77+.073*(j+k),.44)
                    dot(x+17*(j-(m-1)/2),702+17*(k-(m-1)/2),6,CYAN,p)
        else:
            a=smooth(t,19.3+i*.77,.5)
            text(x,519,'—',60,DIM,a)

def _chart12(t):
    # Exact counts for the two illustrated progressions.
    def xy(n,q): return 190+14.9*n,755-32*q
    for n in (0,25,50,75,100):
        x,y=xy(n,0)
        line(x,y,x,y+15,GRAY,3)
        text(x,y+63,str(n),49,GRAY,style='math')
    for q in (0,5,10,15):
        x,y=xy(0,q)
        line(x-16,y,x,y,GRAY,3)
        text(x-69,y,str(q),47,GRAY,style='math')
    line(190,114,190,755,GRAY,4)
    line(190,755,1760,755,GRAY,4)
    text(1793,805,'N',51,WHITE,style='math')
    text(170,63,'squares',43,WHITE)
    for i,(d,color) in enumerate([(1,CYAN),(24,GOLD)]):
        a=smooth(t,39+i*4,.5)
        if not a:continue
        n=100*linear(t,39+i*4,4)
        count=0
        pts=[xy(0,0)]
        for k in range(1,int(n)+1):
            pts.append(xy(k,count))
            if _sq12(1+(k-1)*d):
                count+=1
                pts.append(xy(k,count))
        pts.append(xy(n,count))
        path(pts,color,6,a)
        x,y=pts[-1]
        dot(x,y,12,color,a)
        text(636,157+i*94,f'step {d}',47,color,a)
        if n>=100:
            text(x+76,y,str(count),62,color,smooth(t,43+i*4,.5),'math')
    p=smooth(t,47.5,2.65)
    if p:
        path([xy(i,2*sqrt(i)) for i in range(101)],MINT,4,p=p)
        text(1182,97,'2√N',60,MINT,smooth(t,49.7))

def draw12(t):
    if t<13:
        if not scene(t,3.2,13): return
        text(960,104,'The first sixteen numbers',57)
        for i in range(16):
            x=253+153*(i%4)
            y=269+145*(i//4)
            p=smooth(t,3.28+.17*i,.39)
            text(x,y,i+1,77,WHITE,p,'math')
            if _sq12(i+1):
                v=isqrt(i+1)
                b=smooth(t,5.9+1.58*(v-1),.44)
                rect(x,y,132,114,CYAN,4,b,r=16)
                c=_during(t,5.9+1.58*(v-1),5.9+1.58*v) if v<4 else b
                text(1313,761,f'{v} × {v}  =  {v*v}',67,CYAN,c,'math')
        for j in range(4):
            for k in range(4):
                v=max(j,k)
                a=smooth(t,6+v*1.58+.11*min(j,k),.57)
                x=1321+(k-1.5)*102
                y=431+(j-1.5)*102
                rect(x,y,92,92,CYAN,3,a,fill=fade(CYAN,.25))
        return
    if t<26:
        if scene(t,13,26): _six12(t)
        return
    if t<39:
        if not scene(t,26,39): return
        text(960,90,'36 terms, starting at 1',57)
        for k,(d,c) in enumerate([(1,CYAN),(24,GOLD)]):
            x0=217+863*k
            a=smooth(t,26.28+5.48*k,.71)
            text(x0+302,199,f'step {d}',49,c,a)
            if not a:continue
            hits=0
            for j in range(36):
                x=x0+121*(j%6)
                y=297+79*(j//6)
                v=1+d*j
                b=smooth(t,26.56+5.48*k+.098*j,.38)
                if _sq12(v):
                    rect(x,y,109,68,c,3,b,fill=fade(c,.16),r=12)
                    hits+=1
                text(x,y,v,51,c if _sq12(v) else GRAY,b,'math')
            text(x0+302,805,f'{hits} squares',52,c,smooth(t,30.49+k*5.48))
        return
    if t<52:
        if scene(t,39,52):_chart12(t)
        return
    if scene(t,52,60):
        end(12,'How many squares can we hit?')
        text(960,435,'Any start, any nonzero step',56,CYAN,smooth(t,52.4))
        text(960,596,'square count',71,WHITE,smooth(t,53.4),align='right')
        text(1110,596,'≤',83,WHITE,smooth(t,54.18),'math')
        text(1307,596,'C√N',89,GOLD,smooth(t,55))
        line(1198,683,1416,683,GOLD,4,p=smooth(t,55.95,1.22))
        text(960,787,'One constant C for every progression',51,GOLD,smooth(t,57.2))

scripts[12]=('Rudin’s conjecture on squares',[
 (0,'Count from 1 to 16. Which numbers can you\nmake by multiplying a whole number by itself?'),
 (6,'There are four squares. Each new border of\ntiles turns one square into the next.'),
 (13,'Now start at 1 and take equal jumps of 24.\nThis is an arithmetic progression.'),
 (19,'Four of the first six terms are squares.\nLook at their side lengths.'),
 (26,'Compare longer lists. Counting by ones,\nwe get six squares in 36 terms.'),
 (32,'Keep the length the same, but count by 24.\nNow ten numbers are squares.'),
 (39,'Each rise marks another square.\nWatch the gold staircase climb faster.'),
 (46,'Both examples stay below twice the square\nroot of the list length. Other steps may differ.'),
 (52,'Rudin asked if one multiple of the square root\nworks for every progression of N terms.')
],draw12)


def _circle112(t):
    # A concrete circle with six different pairs of positive integer roots.
    # Each square is 1 modulo 24. This illustrates the repeated sums only.
    pairs=[(5,155),(43,149),(55,145),(83,131),(89,127),(97,121)]
    assert all(u*u+v*v==24050 and u*u%24==v*v%24==1 for u,v in pairs)
    x0,y0=196,750
    r=598
    d=r/sqrt(24050)
    text(1354,99,'One total, six pairs',55,CYAN)
    line(x0,y0,x0+645,y0,GRAY,3,p=smooth(t,17,.8))
    line(x0,y0,x0,y0-648,GRAY,3,p=smooth(t,17,.8))
    for n in [50,100,150]:
        x=x0+n*d
        y=y0-n*d
        line(x,y0-10,x,y0+10,GRAY,3,smooth(t,17.5))
        line(x0-10,y,x0+10,y,GRAY,3,smooth(t,17.5))
        text(x,807,n,43,GRAY,smooth(t,17.65),'math')
        text(x0-72,y,n,43,GRAY,smooth(t,17.65),'math')
    arc(x0,y0,r,-pi/2,0,CYAN,4,p=smooth(t,17.72,1.3))
    for k,(u,v) in enumerate(pairs):
        onset=18.4+k*.9
        x,y=x0+d*u,y0-d*v
        p=smooth(t,onset,.58)
        line(x0,y0,x,y,GOLD,4,_during(t,onset,onset+1.58)+.16*smooth(t,onset+.9),p)
        dot(x,y,10,GOLD,p,BG,3)
        text(1354,228+102*k,f'{u}²  +  {v}²  =  24,050',54,GOLD,p)
    text(606,84,'square roots',44,GRAY,smooth(t,17.7))

def draw112(t):
    if t<17:
        if not scene(t,3.2,17):return
        text(960,87,'Step 24',60,WHITE)
        for k in range(8):
            x=213+213*k
            v=1+24*k
            a=smooth(t,3.38+.31*k,.41)
            text(x,367,v,76,WHITE if _sq12(v) else DIM,a,'math')
            if _sq12(v):
                line(x-65,427,x+65,427,CYAN,5,p=smooth(t,4.9+.32*k))
        for k,(i,j,c) in enumerate([(0,7,GOLD),(2,5,MINT)]):
            a=6.45+2.9*k
            xl=213+i*213
            xr=213+j*213
            ht=146 if k==0 else 73
            p=smooth(t,a,1.7)
            path([(xl+(xr-xl)*s/60,295-ht*sin(pi*s/60)) for s in range(61)],c,5,p=p)
            for j2,x in enumerate([xl,xr]):
                dot(x,295,10,c,smooth(t,a+1.48*j2))
            u=isqrt(1+24*i)
            v=isqrt(1+24*j)
            text(960,566+k*144,f'{u}²   +   {v}²   =   170',78,c,smooth(t,a+1.1))
        text(960,821,'Equally far from the middle',47,GRAY,smooth(t,13.4))
        return
    if t<25:
        if scene(t,17,25): _circle112(t)
        return
    if t<38:
        if not scene(t,25,38):return
        text(960,100,'Suppose there are m positive squares',58)
        text(960,228,'in a progression of N terms',54,GRAY)
        for j,(s,formula,c) in enumerate([
             ('pairs of squares','m(m − 1) / 2',CYAN),
             ('possible totals','at most  2N − 1',MINT)]):
            x=558+804*j
            a=smooth(t,25.34+2.3*j,.65)
            text(x,380,s,54,c,a)
            line(x-270,441,x+270,441,DIM,3,p=smooth(t,25.54+2.3*j,.92))
            text(x,522,formula,65,WHITE,smooth(t,26.1+2.3*j,.87))
        text(960,668,'If   m > 5√N',60,GOLD,smooth(t,30.3,.85))
        text(960,799,'at least five pairs have the same total',55,GOLD,smooth(t,32.3,.75))
        for i in range(5):
            dot(960+(i-2)*48,733,9,GOLD,smooth(t,33.2+i*.68,.39))
        return
    if t<52:
        if not scene(t,38,52):return
        # A dependency diagram, not a derivation of the number theory.
        stages=[('Five pairs with equal sums',CYAN,38.1),
                ('Equations with fourth powers',CYAN,39.72),
                ('Bound on the reduced step',GOLD,43.22),
                ('Count square roots modulo that step',MINT,46.36),
                ('At most C√N squares',MINT,49.26)]
        for i,(s,c,start) in enumerate(stages):
            y=88+i*174
            text(812,y,s,55,c,smooth(t,start,.73))
            if i:
                arrow(812,y-119,812,y-57,GRAY,4,p=smooth(t,start-.69,.65))
        text(1578,351,'abc theorem',48,GOLD,smooth(t,41.4))
        arrow(1390,351,858,351,GOLD,4,p=smooth(t,42.11,1.05))
        return
    if scene(t,52,60):
        end(12,'Rudin’s square-root bound holds')
        text(960,439,'Number of squares   ≤   C√N',78,MINT,smooth(t,52.32))
        text(960,610,'Alexey Kravatskiy and OpenAI',51,WHITE,smooth(t,53.95))
        text(960,746,'Combined Lean proof  ·  13 December 2026',46,GRAY,smooth(t,55.47))
        path([(878,815),(906,836),(1002,800)],GREEN,6,p=smooth(t,57.08,1.35))

scripts[112]=('Rudin’s square-root bound',[
 (0,'In 2026 a Lean proof settled the square-root\nbound. Here is one idea behind it.'),
 (6.5,'Pick the square terms at the two ends of\nthis list. They add up to 170.'),
 (11.5,'Another pair makes the same total.\nThat works because the spacing is constant.'),
 (17,'In a longer list, six pairs can even share a sum.\nTheir square roots lie on one circle.'),
 (25,'The number of pairs grows quickly, but there\nare fewer than twice as many totals as terms.'),
 (31,'With enough squares, at least five pairs must\nshare one total. That is the key to the proof.'),
 (38,'Kravatskiy used equations with fourth powers\nand the abc theorem to bound the reduced step.'),
 (45,'Counting the possible remainders of the\nsquare roots gives the final bound.'),
 (52,'The combined proof uses OpenAI’s abc result.\nThe exact maximum is a separate question.')
],draw112)

