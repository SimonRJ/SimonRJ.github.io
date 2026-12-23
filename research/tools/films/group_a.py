"""Four one-minute films for the Combinatorics Library."""
from film import *

scripts = {}


def _during(t, start, stop, d=.45):
    return smooth(t, start, d)*(1-smooth(t, stop-d, d))


def _token(x, y, s, a=1, scale=1):
    c = {'A': CYAN, 'B': PURPLE, 'C': GOLD}[s]
    circle(x, y, 54*scale, c, 4, a, fill=fade(c,.14))
    text(x, y, s, 63*scale, c, a, 'bold')


def _axis05(t, start, y):
    a = smooth(t, start, 1)
    line(252,y,1668,y,GRAY,4,p=a)
    for i,s in enumerate(['0','1/3','2/3','1']):
        x=252+472*i
        b=smooth(t,start+.3*i,.4)
        line(x,y-20,x,y+20,WHITE,4,b)
        text(x,y+85,s,60,WHITE,b,'math')
    b = smooth(t,start+1.3,1.1)
    if b:
        rect(960,y,b*472,58,None,0,1,fade(GOLD,.3))
        for k in (-1,1):
            line(960+k*236*b,y-30,960+k*236*b,y+30,GOLD,4,b)


def draw05(t):
    # The three ordered lists remain in place for the successive comparisons.
    if t < 34:
        if not scene(t,3.2,34): return
        shift=smooth(t,5.7,1.7)
        x=960-488*shift
        y0 = 343-213*shift
        _token(x-172,y0,'A')
        _token(x+172,y0,'B')
        arrow(x-102,y0,x+102,y0,WHITE,4,p=smooth(t,3.7,1.1))
        text(x,y0+96,'A before B',44,GRAY,smooth(t,4.4,.8))
        _token(x+415,y0,'C',smooth(t,5.2,.7))
        text(x+415,y0+96,'free',44,GOLD,smooth(t,5.8))
        orders=['ABC','ACB','CAB']
        for r,order in enumerate(orders):
            yy=372+r*182
            onset=7.1+r*1.78
            p=smooth(t,onset,1.2)
            b=smooth(t,onset,.37)
            if not b: continue
            text(175,yy,str(r+1)+'.',48,GRAY,b)
            line(250,yy+76,850,yy+76,DIM,2,b,p=p)
            for i,s in enumerate(order):
                xx=[345,555,765][i]
                xp=xx+110*(1-i)
                _token(lerp(xp,xx,p),lerp(yy-55,yy,p),s,b,.92)
        p=smooth(t,12.1,1.4)
        line(986,280,986,830,DIM,3,p=p)
        for col,s in enumerate('AB'):
            xx=1226+400*col
            onset=13.2+col*7
            text(xx,192,s+' before C?',52,CYAN if s=='A' else PURPLE,smooth(t,onset))
            for r,order in enumerate(orders):
                yy=372+r*182
                yes=order.index(s)<order.index('C')
                hi=onset+1+r*1.51
                a=_during(t,hi,hi+1.5,.35)
                line(254,yy+76,850,yy+76,GOLD,5,a,p=smooth(t,hi,.52))
                for letter in s+'C':
                    circle(345+210*order.index(letter),yy,65,GOLD,4,a)
                color=MINT if yes else ORANGE
                text(xx,yy,'yes' if yes else 'no',62,color,smooth(t,hi+.35,.45))
        # Collect the counts into exact fractions.
        for col,label in enumerate(('2/3','1/3')):
            xx=1226+400*col
            start=26.2+1.4*col
            b=smooth(t,start,1.05)
            c=(CYAN,PURPLE)[col]
            text(xx,95,label,78,c,b,'math')
            for i in range(2-col):
                rect(xx,372+182*i,211,104,c,4,smooth(t,start+.5*i,.7),r=22)
            line(xx-110,275,xx+110,275,c,3,p=b)
        a=smooth(t,29.9)
        if a:
            line(175,277,865,277,GRAY,3,a)
            for r in range(3):
                b=smooth(t,30+r*.85,.65)
                line(255,448+r*182,850,448+r*182,GOLD,4,p=b)
        return
    if t < 52:
        if not scene(t,34,52): return
        text(960,104,'Chance of coming first in a pair',58,WHITE)
        _axis05(t,34.1,485)
        for j,(s,c,x) in enumerate([('A before C',CYAN,1196),('B before C',PURPLE,724),('A before B',ORANGE,1668)]):
            z=36.6+j*2.3
            a=smooth(t,z,.5)
            b=smooth(t,z,1.4)
            xp=lerp(x+(-80 if j!=1 else 80),x,b)
            text(xp,278,s,50,c,a)
            arrow(xp,338,xp,445,c,4,a,b,17)
            dot(xp,485,17,c,a)
        a=_during(t,42.5,47)
        line(960,370,960,517,GRAY,3,a,dash=True)
        text(960,700,'No exact half in three lists',57,GOLD,a)
        a=smooth(t,47)
        text(960,700,'Both endpoints count',57,GOLD,a)
        for j,x in enumerate((724,1196)):
            circle(x,485,34,GOLD,4,a,p=smooth(t,47.6+j*1.4,.9))
        return
    if scene(t,52,60):
        end(5,'Is there always a balanced pair?')
        _axis05(t,52.4,603)
        text(960,435,'1/3  ≤  p  ≤  2/3',78,GOLD,smooth(t,54.2,.8),'math')
        for j in range(2):
            circle(724+j*472,603,27,GOLD,4,p=smooth(t,55.3+j*1.6,1.2))


scripts[5]=('The 1/3–2/3 conjecture',[
    (0,'Three jobs need doing. A must come before B.\nYou can do C whenever you like.'),
    (7,'Put C last, in the middle or first.\nThose are all the orders that obey the rule.'),
    (13,'Pick one of the three lists at random.\nHow often does A come before C?'),
    (20,'Now compare B with C instead.\nOnly the top list puts B first in that pair.'),
    (26,'So A beats C two thirds of the time,\nand B beats C one third of the time.'),
    (34,'Both comparisons land on the gold band.\nBut A always comes before B.'),
    (41,'Three lists cannot split exactly in half.\nOne against two is as close as we can get.'),
    (47,'Now take any finite set of jobs whose\nbefore-and-after rules allow several orders.'),
    (52,'Must some pair come in each possible order\nat least one third of the time?')
],draw05)


def _pair06(x,y,v,sy=1):
    return x+v%2*240, y+(v//2)*205*sy


def _matrix06(t,x,y,labels,fadein=0):
    for i in range(4):
        u,v=_pair06(x,y,i)
        a=smooth(t,fadein+.28*i,.62) if fadein else 1
        rect(u,v,240,205,GRAY,3,a,fade(CYAN,.05))
        text(u,v,labels[i],78,WHITE,a,'math')


def _even06(t,start,x,y,n,side=138):
    # An n by n array whose n^2 entries are all 1/n.
    for r in range(n):
        for c in range(n):
            a=smooth(t,start+(r+c)*.25,.55)
            u=x+(c-(n-1)/2)*side
            v=y+(r-(n-1)/2)*side
            rect(u,v,side,side,CYAN,3,a,fade(CYAN,.11))
            text(u,v,'1/'+str(n),side*.38,WHITE,a,'math')


def draw06(t):
    if t<29.5:
        if not scene(t,3.2,29.5): return
        x=343+440*(1-smooth(t,5.75,1.45))
        y=300
        text(x+120,103,'Total  =  2',60,WHITE,smooth(t,4.55,.65),'math')
        _matrix06(t,x,y,['0.8','0.4','0.2','0.6'],3.2)
        for j in range(2):
            for col in range(2):
                start=7.1+6.1*col+1.4*j
                c=CYAN if not col else MINT
                a=_during(t,start,start+1.9)
                b=smooth(t,start+.55,.73)
                u,v=(x+240*j,y+102.5) if col else (x+120,y+j*205)
                rect(u,v,226 if col else 465,394 if col else 190,c,5,a,fade(c,.12),r=18)
                if col:
                    arrow(u,626,u,689,c,4,b)
                    text(u,757,'1',65,c,b,'math')
                else:
                    arrow(x+382,v,x+453,v,c,4,b)
                    text(x+540,v,['1.2','0.8'][j],66,c,b,'math')
        for col,st in enumerate([9.8,15.8]):
            c=(CYAN,MINT)[col]
            yy=149+186*col
            a=smooth(t,st)
            text(1400,yy-39,('Row totals','Column totals')[col],48,c,a)
            text(1400,yy+45,('1.2 × 0.8  =  0.96','1 × 1  =  1')[col],64,WHITE,smooth(t,st+.64),'math')
        for j,st in enumerate([19.15,22.45]):
            a=_during(t,st,st+4.0)
            c=(GOLD,ORANGE)[j]
            u,v=_pair06(x,y,j)
            h,k=_pair06(x,y,3-j)
            line(u,y,h,y+205,c,7,.7*a,p=smooth(t,st,.75))
            for m in [j,3-j]:
                u,v=_pair06(x,y,m)
                rect(u,v,158,135,c,5,a,fill=BG,r=19)
                text(u,v,['0.8','0.4','0.2','0.6'][m],78,c,a,'math')
            text(1400,547+88*j,['0.8 × 0.6  =  0.48','0.4 × 0.2  =  0.08'][j],61,c,smooth(t,st+.95),'math')
        text(1400,468,'Permanent',48,GOLD,smooth(t,19))
        line(1090,704,1710,704,GRAY,3,p=smooth(t,26))
        text(1400,777,'0.48 + 0.08  =  0.56',62,GOLD,smooth(t,26.7),'math')
        return
    if t<39:
        if not scene(t,29.5,39): return
        text(960,148,'Dittert’s score',66,WHITE)
        for j,(x0,tag,num,c) in enumerate([(370,'rows','0.96',CYAN),(960,'columns','1',MINT),(1550,'permanent','0.56',GOLD)]):
            s=29.4+1.12*j
            b=smooth(t,s,.7)
            text(x0,312,tag,52,c,b)
            text(x0,440,num,96,c,b,'math')
            if j:
                text(x0-295,440,'+' if j==1 else '−',92,WHITE,b,'math')
        line(220,555,1700,555,GRAY,3,p=smooth(t,33.2,1.1))
        text(960,698,'=  1.40',107,WHITE,smooth(t,34.4,.86),'math')
        line(875,790,1125,790,GOLD,5,p=smooth(t,36,1.6))
        return
    if t<52:
        if not scene(t,39,52):return
        p=smooth(t,40,5.7)
        e=1-p
        x,y=388,315
        d1,d2=round(.3*e,2),round(.1*e,2)
        vals=(.5+d1,.5-d2,.5-d1,.5+d2)
        score=1.50-d1*d1-d2*d2
        _matrix06(t,x,y,[f'{v:.2f}' for v in vals])
        text(x+120,128,'Total  =  2',62,WHITE,style='math')
        for i,val in enumerate(vals):
            u,v=_pair06(x,y,i)
            line(u-88,v+72,u+88,v+72,DIM,5)
            line(u-88,v+72,u+88,v+72,CYAN,10,p=val)
        text(1370,183,'Score',57,GRAY)
        text(1370,362,f'{score:.3f}',112,GOLD,style='math')
        line(990,535,1750,535,GRAY,4)
        for i in range(6):
            xx=990+152*i
            line(xx,516,xx,554,GRAY,4)
            if i in (0,5):
                text(xx,610,['1.40','1.50'][i//5],53,WHITE,style='math')
        line(990,535,1750,535,GOLD,10,p=1-e*e)
        dot(990+760*(1-e*e),535,17,GOLD)
        text(960,760,'1  +  1  −  (0.25 + 0.25)  =  1.50',71,MINT,smooth(t,46.1,1.1),'math')
        for i in range(4):
            u,v=_pair06(x,y,i)
            rect(u,v,210,125,GOLD,4,_during(t,47.8+i*.65,49.7+i*.65),r=14)
        return
    if scene(t,52,60):
        end(6,'Does only the equal split win?')
        for j,n in enumerate((2,3,4)):
            x=397+j*563
            start=52.55+j*1.76
            _even06(t,start,x,545,n,320/n)
            text(x,776,'total  =  '+str(n),50,GOLD,smooth(t,start+1.2),'math')


scripts[6]=('The Dittert conjecture',[
    (0,'Fill a square with numbers, all zero or bigger.\nHere the four numbers must add up to 2.'),
    (7,'Add across each row. Multiply the two totals\nand you get 0.96.'),
    (13,'Do the same down the columns.\nBoth columns add to 1, so their product is 1.'),
    (19,'Now pick one number from each row and column.\nThere are two ways. Multiply each pair.'),
    (26,'Add those products. The result, 0.56,\nis called the permanent.'),
    (32,'Add the row and column products and subtract\nthe permanent. That gives a score of 1.40.'),
    (39,'Slide every entry towards one half.\nWatch the score rise while the total stays 2.'),
    (46,'The even split scores 1.50. Can we beat it?\nAnd what happens in bigger squares?'),
    (52,'When the total equals the number of rows,\ndoes splitting it equally win every time?')
],draw06)



def draw106(t):
    # Every pair of entries survives exactly once in the 2-by-2 expansion.
    if t<23:
        if not scene(t,3.2,23):return
        _matrix06(t,400,326,'abcd',3.23)
        text(520,116,'a + b + c + d = 2',64,GRAY,smooth(t,4.42),'math')
        for j,(label,eq,exp,c,start) in enumerate([
            ('Rows','(a + b)(c + d)',['ac','ad','bc','bd'],CYAN,6.1),
            ('Columns','(a + c)(b + d)',['ab','ad','bc','cd'],MINT,9.4),
            ('Subtract the permanent','− (ad + bc)',['−ad','−bc'],ORANGE,13)]):
            pos=115+205*j
            a=smooth(t,start)
            text(1320,pos,label,47,c,a)
            b=smooth(t,start+1.44,.45)
            text(1320,pos+87,eq,70,WHITE,(1-smooth(t,start+1.07,.37))*a,'math')
            for u,v in enumerate(exp):
                xx=1320+185*(u-(len(exp)-1)/2)
                text(xx,pos+87,v,68,c,b,'math')
                if u and j<2:text(xx-92.5,pos+87,'+',48,WHITE,b,'math')
                if j==0 and u in (1,2) or j==2:
                    line(xx-67,pos+113,xx+67,pos+56,RED,5,p=smooth(t,15.55+u*.26,.64))
            for i in range(2):
                h=_during(t,start+.52*i,start+1.30+.52*i)
                if j==2:
                    for u in [i,3-i]:
                        rect(*_pair06(400,326,u),185,170,c,5,h,r=20)
                elif j==0:
                    rect(520,326+205*i,458,182,c,5,h,r=15)
                else:
                    rect(400+240*i,428,220,386,c,5,h,r=15)
        a=smooth(t,17)
        line(300,677,1620,677,GRAY,4,p=a)
        text(470,774,'Score  =',60,WHITE,a)
        for j,v in enumerate(['ab','ac','ad','bc','bd','cd']):
            b=smooth(t,17.2+j*.71,.55)
            xx=731+j*158
            if j:text(xx-80,774,'+',58,WHITE,b,'math')
            text(xx,774,v,68,GOLD,b,'math')
            u,v=['abcd'.index(ch) for ch in v]
            U,V=_pair06(400,326,u),_pair06(400,326,v)
            line(*(lerp(i,k,.22) for i,k in zip(U,V)),*(lerp(i,k,.78) for i,k in zip(U,V)),GOLD,5,_during(t,17.2+j*.71,18.2+j*.71,.25))
        return
    if t<38:
        if not scene(t,23,38):return
        text(960,102,'The two-by-two case',60,CYAN)
        text(960,235,'Score  =  1.5  −  half the sum of the squared gaps',56,WHITE,smooth(t,23.6,.68))
        b=smooth(t,30.1,4.85)
        line(272,535,1648,535,DIM,3,p=smooth(t,24.4,.8))
        for j,value in enumerate([.8,.4,.2,.6]):
            p=smooth(t,24.6+j*.85,.68)
            x=405+j*370
            c=[CYAN,PURPLE,MINT,ORANGE][j]
            d=(value-.5)*(1-b)
            y=535-463*d
            dot(x,y,15,c,p)
            line(x,535,x,y,c,8,p)
            text(x,y+(-64 if value>.5 else 64),f'{.5+d:.2f}',56,c,p,'math')
        text(202,535,'0.5',54,GRAY,smooth(t,24.52),'math')
        text(960,790,'Score  =  '+f'{1.5-.1*(1-b)**2:.3f}',63,GOLD,smooth(t,28.1,.75))
        line(272,535,1648,535,GOLD,3,smooth(t,34.8,.84),p=smooth(t,34.8,1.8))
        return
    if t<52:
        if not scene(t,38,52):return
        text(960,109,'Which square could win?',66,WHITE)
        texts=['All entries positive','At least one zero']
        for j in (0,1):
            x=494+930*j
            text(x,225,texts[j],52,[CYAN,ORANGE][j],smooth(t,38+j*.48))
            for i in range(9):
                c=[CYAN,ORANGE][j]
                a=smooth(t,38.65+i*.17)
                u=x+(i%3-1)*143
                v=510+(i//3-1)*141
                z=j and i==4
                rect(u,v,143,141,GRAY,3,a)
                if z:text(u,v,'0',69,ORANGE,a,'math')
                else:
                    al=smooth(t,42.1,1.36) if not j else 0
                    text(u,v,'+',58,c,(1-al)*a,'math')
                    text(u,v,'1/3',55,c,al,'math')
            if j:
                line(x-195,315,x+195,705,RED,7,p=smooth(t,46.3,1))
                line(x-195,705,x+195,315,RED,7,p=smooth(t,47.3,1))
            text(x,795,['Hwang','Dai and co-authors'][j],51,[MINT,ORANGE][j],smooth(t,42.1+6.1*j))
        return
    if scene(t,52,60):
        text(960,115,'The equal split wins',79,WHITE,style='bold')
        path([(1440,112),(1470,140),(1545,60)],GREEN,9,p=smooth(t,52.7,.8))
        text(960,264,'Every entry is 1/n',62,CYAN,smooth(t,53.5))
        _even06(t,54.1,545,532,4,81)
        text(1260,454,'Maximum score',54,GRAY,smooth(t,55.1))
        text(1260,594,'2  −  n! / nⁿ',92,GOLD,smooth(t,55.75),'math')
        text(960,795,'Dai, Deng, Shi, Wu and Yang (2026)   ·   Separate Lean proof at tadamcz/dittert',40,GRAY,smooth(t,56.9))


scripts[106]=('The Dittert conjecture',[
    (0,'The equal split wins. To see why in a small\nsquare, call its four numbers a, b, c and d.'),
    (6,'Multiply the row totals, then the column totals.\nExpand each product into four terms.'),
    (13,'Now subtract the permanent. That cancels\none copy of each diagonal product.'),
    (18,'Six products survive. Each possible pair\nof entries appears exactly once.'),
    (23,'Since the entries add to 2, we can rewrite this\nusing their distances from one half.'),
    (30,'Any gap costs points. To score 1.5,\nall four entries must equal one half.'),
    (38,'For larger squares, Hwang showed that a winner\nwith only positive entries has to be uniform.'),
    (45,'Dai and co-authors rule out the other case.\nNo square containing a zero can win.'),
    (52,'So the equal split wins for every size.\nA separate Lean proof reaches the same result.')
],draw106)



_latcols=[CYAN,GOLD,MINT,PURPLE,ORANGE,BLUE,WHITE]


def _latin(t,start,n,x,y,size,chosen=(),hi=MINT):
    """Cyclic addition table of order n with highlighted cells."""
    for r in range(n):
        for c in range(n):
            u=x+(c-(n-1)/2)*size
            v=y+(r-(n-1)/2)*size
            a=smooth(t,start+.10*(r*n+c),.5)
            b=next((g for i,j,g in chosen if (i,j)==(r,c)),0)
            rect(u,v,size,size,GRAY,3,a,fill=fade(hi,.21*b))
            s=(r+c)%n
            text(u,v,str(s+1),size*.52,_latcols[s],a,'math')
            rect(u,v,size-12,size-12,hi,5,b,r=18)


def _pick07(t,seq,start,hold=60,pace=1.05):
    return [(r,c,_during(t,start+i*pace,hold,.6)) for i,(r,c) in enumerate(seq)]


def _result07(n,items,x,y,step=152):
    for i,(r,c,a) in enumerate(items):
        j=(r+c)%n
        text(x+step*(i-(len(items)-1)/2),y,str(j+1),92,_latcols[j],a,'math')


def draw07(t):
    if t < 28:
        if not scene(t,3.2,28):return
        x,y=960-402*smooth(t,9.45,2),450
        size=194
        wrong=_pick07(t,[(0,2),(1,1),(2,0)],12,19.1)
        right=_pick07(t,[(0,0),(1,1),(2,2)],19.3,29,1.45)
        _latin(t,3.2,3,x,y,size,wrong if t<19.1 else right,RED if t<19.1 else GOLD)
        for k in range(2):
            for i in range(3):
                start=4.45+3.45*k+1.0*i
                b=_during(t,start,start+1.45,.40)
                u,v=(x+size*(i-1),y) if k else (x,y+size*(i-1))
                if b:
                    rect(u,v,size*(1 if k else 3)-12,size*(3 if k else 1)-12,GOLD,6,b,fade(GOLD,.1),r=17)
        text(1360,231,'One in each row',56,WHITE,smooth(t,11.75,.76))
        text(1360,326,'One in each column',56,WHITE,smooth(t,13.45,.76))
        _result07(3,wrong,1360,504)
        text(1360,707,'Same symbol three times',50,ORANGE,_during(t,15.5,19.1))
        line(1105,597,1615,597,RED,6,_during(t,15.4,19.1),p=smooth(t,15.45,.7))
        _result07(3,right,1360,504)
        line(1105,597,1615,597,MINT,6,p=smooth(t,23.3,.87))
        text(1360,707,'A full transversal',58,MINT,smooth(t,24.3))
        return
    if t < 39.5:
        if not scene(t,28,39.5):return
        text(960,100,'Why does the size matter?',62,WHITE)
        text(490,244,'3 by 3',56,CYAN,smooth(t,28.4))
        text(1430,244,'2 by 2',56,CYAN,smooth(t,29.6))
        _latin(t,28.44,3,490,516,128,_pick07(t,[(0,0),(1,1),(2,2)],29.6,41,.79))
        p=_pick07(t,[(0,0),(1,1)],31.58,35.1,.77)
        q=_pick07(t,[(0,1),(1,0)],35.18,40,.77)
        _latin(t,29.78,2,1430,516,192,p if t<35.1 else q,RED)
        _result07(2,p,1430,793)
        _result07(2,q,1430,793)
        text(490,792,'All different',48,MINT,smooth(t,31.64))
        return
    if t < 52:
        if not scene(t,39.5,52):return
        text(960,105,'Leave one out',61,WHITE)
        chosen=_pick07(t,[(0,0),(1,1),(2,3)],41,54,1.35)
        _latin(t,39.5,4,535,492,150,chosen,GOLD)
        _result07(4,chosen,1348,229)
        for i,s in enumerate(['One unused row','One unused column','One unused symbol']):
            c=(CYAN,MINT,PURPLE)[i]
            a=smooth(t,45.4+i*1.62,.76)
            text(1348,412+132*i,s,51,c,a)
            if i==0:arrow(170,717,216,717,c,6,a)
            elif i==1:arrow(610,120,610,174,c,6,a)
            else:
                for r in range(4):
                    circle(760-150*r,267+150*r,53,c,4,a,p=smooth(t,48.8+r*.38,.6))
        return
    if scene(t,52,60):
        end(7,'How many cells can we always choose?')
        for i,n in enumerate([3,4,5]):
            x=403+557*i
            pairs=[(0,0),(1,1),(2,3)] if i==1 else [(j,j) for j in range(n)]
            a=52.48+.49*i
            chosen=_pick07(t,pairs,54.6+.4*i,61,.67)
            _latin(t,a,n,x,541,326/n,chosen)
            text(x,788,['3 of 3','3 of 4','5 of 5'][i],54,GOLD,smooth(t,56+i*1.1))


scripts[7]=('Problems in Latin squares',[
    (0,'Write 1, 2 and 3 in a square so that each\nnumber appears once in every row.'),
    (7,'Each column must contain all three numbers too.\nThat makes this a Latin square.'),
    (12,'Pick one cell in each row and column.\nThese three all show the same number.'),
    (19,'Try the other diagonal. Every number appears\nexactly once. This is a full transversal.'),
    (26,'Ryser asked whether every Latin square\nof odd size has a full transversal.'),
    (32,'Even sizes can fail. In this two-by-two square,\nboth ways to choose two cells repeat a number.'),
    (39.5,'What if we allow one fewer cell?\nHere we can choose three cells out of four rows.'),
    (46,'One row, one column and one symbol go unused.\nBrualdi asked whether this always works.'),
    (52,'Can we always get all but one,\nand all of them when the size is odd?')
],draw07)



_speeds08 = (1,2,4)
_col08 = (CYAN,ORANGE,MINT)


def _track08(x,y,r,clock,speeds=_speeds08,selected=None,h=0,a=1):
    # Angles are measured clockwise in laps from the top of the track.
    circle(x,y,r,GRAY,4,a)
    def polar(z,rad):
        return (x+rad*sin(tau*z),y-rad*cos(tau*z))
    for i in range(12):
        u,v=polar(i/12,r-9)
        w,z=polar(i/12,r+9)
        line(u,v,w,z,GRAY,3,a)
    if h and selected is not None:
        centre=tau*clock*speeds[selected]-pi/2
        for sign in (-1,1):
            angle=centre+sign*tau/len(speeds)
            arc(x,y,r,centre,angle,GOLD,11,a,p=h)
            line(*polar(angle/tau+.25,r-27),*polar(angle/tau+.25,r+27),GOLD,5,h*a)
    for i in reversed(range(len(speeds))):
        u,v=polar(speeds[i]*clock,r)
        # Concentric markers keep coincident runners visible at the same point.
        overlap=any(abs((clock*(speeds[i]-speeds[j])+.5)%1-.5)<.00001 for j in range(i))
        size=r*(.08+.036*i*overlap)
        dot(u,v,size,_latcols[i] if len(speeds)!=3 else _col08[i],a,edge=BG,w=2)
        if selected==i and h:
            circle(u,v,.155*r,WHITE,4,h*a)


def draw08(t):
    if t<46:
        if not scene(t,3.2,46):return
        # Pause successively at 1/6, 1/3, and 1/2 of a minute.
        z=smooth(t,4.8,10.8)+smooth(t,21.5,5.65)+smooth(t,32.3,5.6)
        clock=z/6
        step=0 if t<24 else 1 if t<34.9 else 2
        sel=2-step
        h=(_during(t,10.1,21.5,1.26)+_during(t,26.6,32.4,.94)+_during(t,37.35,46,1.1))
        x,y,r=558,453,310
        _track08(x,y,r,clock,selected=sel,h=h)
        text(x,y-18,str(round(clock*60)),90,WHITE,style='math')
        text(x,y+69,'seconds',46,GRAY)
        text(1390,123,'Laps per minute',57,WHITE)
        line(1080,185,1700,185,DIM,3,p=smooth(t,3.5,.77))
        for i,c in enumerate(_col08):
            u=1160+230*i
            a=smooth(t,3.5+.45*i)
            dot(u,258,21,c,a)
            text(u,352,str(_speeds08[i]),76,c,a,'math')
            if i==sel:
                circle(u,258,41,WHITE,4,h)
        # The exact nearest-neighbour distance of each runner at the three stops.
        b=smooth(t,8.7,.84)
        text(1390,477,'Gap to nearest runner',49,WHITE,b)
        for i,c in enumerate(_col08):
            u=1160+230*i
            text(u,592,[('1/6','1/6','1/3'),('0','1/3','0'),('1/2','0','0')][step][i],
                 69,c,smooth(t,[15.5,27.12,38.0][step]+i*.35,.48)
                 *(1-smooth(t,[20.85,31.65,46.2][step],.61)),'math')
        text(1390,753,'Target gap  ≥  1/3',57,GOLD,smooth(t,9.6,.98))
        b=_during(t,[16.9,28.3,38.8][step],[21.25,32.25,46.0][step])
        rect(1160+230*sel,592,164,124,GOLD,4,b,r=21)
        if t>40:
            # At 30 seconds the faster pair coincide opposite the slowest.
            a=_during(t,40.7,45.6,.7)
            line(x,212,x,688,MINT,4,a,smooth(t,40.7,2.3),dash=True)
            rect(x,y+27,314,232,None,0,a,fill=BG)
            text(x,y-18,'30',90,WHITE,a,'math')
            text(x,y+69,'seconds',46,GRAY,a)
            text(x+188,y,'1/2 lap',47,MINT,smooth(t,42.9,.7)*a)
        return
    if t<52:
        if not scene(t,46,52):return
        text(960,139,'Three runners, three different moments',63,WHITE)
        for i in range(3):
            x=421+539*i
            b=smooth(t,46.3+i*1.42,.84)
            _track08(x,474,199,(i+1)/6,selected=2-i,h=b,a=b)
            text(x,775,str(10*(i+1))+' seconds',56,_col08[2-i],b)
        return
    if scene(t,52,60):
        end(8,'Will every runner get a lonely moment?')
        for j,n in enumerate((3,4,5)):
            x=395+j*565
            b=smooth(t,52.5+j*1.15)
            p=smooth(t,52.55+j*1.15,2.96)
            _track08(x,538,163,p/n,list(range(1,n+1)),selected=0,h=smooth(t,55.7+j*1.1),a=b)
            text(x,538,'1/'+str(n),65,GOLD,b,'math')
            text(x,791,str(n)+' runners',47,WHITE,b)


scripts[8]=('The lonely runner conjecture',[
    (0,'Three runners start together on a circular track.\nThey run 1, 2 and 4 laps per minute.'),
    (8,'Pick the fastest runner. Mark a third of a lap\non either side of her.'),
    (15,'At 10 seconds the nearest runner is exactly\na third of a lap away. She is lonely.'),
    (21.5,'Keep going. Now watch the orange runner\nwho runs two laps per minute.'),
    (27,'At 20 seconds the other two meet.\nOrange is a third of a lap from both.'),
    (32.5,'One runner left. Can the slowest runner\nget far enough away too?'),
    (38,'Yes. At 30 seconds both faster runners\nare half a lap away.'),
    (46,'Each had a lonely moment.\nThey did not need to be lonely together.'),
    (52,'For k runners with distinct constant speeds,\nwill each get a gap of at least 1/k of a lap?')
],draw08)

