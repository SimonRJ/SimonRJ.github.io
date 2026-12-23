"""Set systems, illustrated with finite examples."""
from film import *

scripts = {}
tints = (CYAN, ORANGE, PURPLE)


def flower(t, x, y, scale, start, count=3, distance=137, gap=0, labels=True):
    """One ellipse per member. Pull them apart when removing the core."""
    for i in range(count):
        angle = -pi/2 + i*tau/count
        c,s = cos(angle),sin(angle)
        col = (CYAN,ORANGE,PURPLE,MINT,GOLD)[i]
        p = smooth(t,start+.54*i,1.1)
        q = smooth(t,start+.54*i+.6,.55)
        pts=[]
        for j in range(96):
            a=j*tau/96
            u=(distance+221*cos(a)+gap)*scale
            v=143*sin(a)*scale
            pts.append((x+c*u-s*v,y+s*u+c*v))
        path(pts,col,4,p=p,closed=True,fill=fade(col,.13*q))
        if labels:
            for side in [-1,1]:
                u=(225+gap)*scale
                v=side*53*scale
                text(x+c*u-s*v,y+s*u+c*v,2+2*i+(side+1)//2,66*scale,col,q,'math')
    if labels:
        text(x,y,'1',70*scale,GOLD,smooth(t,start,.5)*max(0,1-gap/60),'math')


def draw13(t):
    if t<26:
        if not scene(t,3.2,26):return
        apart=smooth(t,20,2.5)
        flower(t,1380,445,1-.24*apart,3.38,gap=140*apart)
        # Write the same three sets and then highlight all three copies of 1.
        for i,col in enumerate(tints):
            y=227+i*162
            a=smooth(t,3.25+.54*i,.68)
            q=smooth(t,6.65+i*.68,.85)
            text(191,y,'ABC'[i],70,col,a,'math')
            text(275,y,'=',62,GRAY,a,'math')
            text(369+72*apart,y,'{',78,WHITE,a,'math')
            text(440,y,1,74,GOLD,a*(1-apart),'math')
            text(500,y+22,',',68,WHITE,a*(1-apart),'math')
            text(575-42*apart,y,2+i*2,74,col,a,'math')
            text(646-42*apart,y+22,',',68,WHITE,a,'math')
            text(720-42*apart,y,3+i*2,74,col,a,'math')
            text(798-42*apart,y,'}',78,WHITE,a,'math')
            circle(440,y,47,GOLD,3,1-apart,p=q)
            pulse=smooth(t,13.4+i*1.26,.8)*(1-smooth(t,18.25,.7))
            line(535,y+55,760,y+55,col,4,pulse,p=pulse)
        circle(1380,445,49,GOLD,4,(1-apart),p=smooth(t,8.18,.85))
        q=smooth(t,9.1,.7)*(1-smooth(t,19.2,.7))
        text(483,752,'A ∩ B = B ∩ C = C ∩ A = {1}',55,GOLD,q,'math',810)
        text(483,752,'A ∩ B = B ∩ C = C ∩ A = ∅',55,GOLD,apart,'math',810)
        text(1380,774,'core',53,GOLD,smooth(t,9.6,.7)*(1-smooth(t,12.6,.4)))
        arrow(1380,717,1380,513,GOLD,4,1-smooth(t,12.6,.4),p=smooth(t,9.95,1.6))
        text(1380,774,'three petals',53,WHITE,smooth(t,13.3,.55)*(1-smooth(t,19.2,.6)))
        text(1380,774,'empty core',53,GOLD,smooth(t,22.45,.7))
        return
    if t<45.5:
        if not scene(t,26,45.5):return
        text(550,105,'Choose one from each pair',50,WHITE)
        words=list(itertools.product('ab','cd','ef'))
        pick=(0,2,7)
        k=linear(t,28,5.2)*8
        current=min(7,int(k))
        out=smooth(t,33.25,.85)
        focus=smooth(t,39,.75)
        for i in range(3):
            x=250+300*i
            for j,y in enumerate((310,560)):
                ch='abcdef'[2*i+j]
                a=smooth(t,26.18+i*.43+j*.1,.57)
                mark=ch==words[current][i]
                circle(x,y,73,tints[i],4,a,fill=fade(tints[i],.28*(1-out)) if mark else None)
                text(x,y,ch,76,tints[i],a,'math')
                if mark:
                    circle(x,y,90,GOLD,4,a*(1-out)*smooth(t,27.8,.35))
        for i,word in enumerate(words):
            y=140+i*91
            a=smooth(t,28+.65*i,.48)
            b=a*(1-.8*out*(i not in pick))
            for j,ch in enumerate(word):
                x=1260+182*j
                left=250+300*j
                top=310+250*('bdf'.find(ch)>=0)
                # A rising copy of each choice forms a new row in the list.
                arc_y=top if i<3 else top+25
                text(lerp(left,x,a),lerp(arc_y,y,a)-73*sin(pi*a),ch,59,tints[j],min(1,a*4)*b,'math')
            if i in pick:
                q=smooth(t,33.4+pick.index(i)*.67,.65)
                arrow(1083,y,1172,y,GOLD,5,p=q)
                if i!=7:
                    circle(1260,y,40,GOLD,4,p=smooth(t,36.25+pick.index(i)*.55,.8))
                else:
                    circle(1260,y,40,RED,4,p=smooth(t,37.45,.8))
        line(1010,73,1010,816,DIM,3,p=smooth(t,26.2,1.45))
        text(550,753,'2 × 2 × 2 = 8',80,GOLD,smooth(t,30.25,1.4)*(1-out),'math')
        text(550,753,'a, a, b',73,GOLD,out*(1-focus),'math')
        text(550,753,'3 rows, only 2 options',53,GOLD,focus)
        for i,x in enumerate((250,550,850)):
            start=39.15+i*1.65
            rect(x,435,212,482,GOLD,3,smooth(t,start,.55)*(1-smooth(t,start+1.55,.65)),r=100)
        text(1442,66,'8 sets',46,WHITE,smooth(t,32.45,.6))
        return
    if t<52:
        if not scene(t,45.5,52):return
        text(960,92,'One choice from each of k pairs',56,WHITE)
        # Branches are the binary choices in each successive pair.
        for level in range(6):
            x=235+290*level
            n=2**level
            a=smooth(t,45.62+level*.83,.67)
            for j in range(n):
                y=454+508*((j+.5)/n-.5)
                if level:
                    py=454+508*((j//2+.5)/(n//2)-.5)
                    line(x-290,py,x,y,(CYAN,ORANGE)[j%2],3,.8,a)
                dot(x,y,min(9,153/n),WHITE,a)
            if level:
                text(x,788,n,55,GOLD,a,'math')
                text(x,157,'k = '+str(level),42,GRAY,a,'math')
        text(233,788,'sets',43,GRAY)
        return
    if scene(t,52,60):
        end(13,'How many sets force a sunflower?')
        flower(t,540,587,.60,52.32,labels=False)
        dot(540,587,22,GOLD,smooth(t,54,.7))
        text(1250,488,'fixed number of petals',51,CYAN,smooth(t,53.4,.75))
        text(1250,640,'more than  B',75,WHITE,smooth(t,54.9,1),'math')
        text(1487,595,'k',48,GOLD,smooth(t,55.65,.6),'math')
        text(1250,779,'one base for every k?',53,GOLD,smooth(t,56.6,1))

scripts[13]=('The sunflower conjecture',[
    (0,'Take three sets of three numbers.\nLook at the numbers they share.'),
    (6.5,'Every pair shares just the number 1.\nThat common part is called the core.'),
    (13,'Each set has two numbers of its own.\nThese separate parts are the petals.'),
    (19.5,'Together they form a sunflower. Even three\ndisjoint sets work. Their core is empty.'),
    (26,'How many sets can avoid a sunflower?\nTry choosing one letter from each pair.'),
    (32.5,'Here are eight sets. In these three, only\ntwo share the letter a. That spoils it.'),
    (39,'Any three distinct rows differ in some column.\nWith two options, exactly two must agree there.'),
    (45.5,'Every extra pair doubles the count. We get\n2ᵏ sets with no three-petal sunflower.'),
    (52,'For any fixed number of petals, can a constant\nraised to the set size force a sunflower?'),
],draw13)


def draw113(t):
    """The transversal reduction, then the column test on 3^3 ordered triples."""
    if t<32.5:
        if not scene(t,3.2,32.5):return
        x0=512
        xs=[x0-218,x0,x0+218]
        ys=[226,386,546,706]
        original=((2,1,3),(1,5,4),(6,1,7),(2,4,6))
        colors=(WHITE,GOLD,CYAN,PURPLE,CYAN,PURPLE,CYAN,PURPLE)
        sort=smooth(t,13.6,2.25)
        change=smooth(t,26.6,1.1)
        text(x0,92,'Sets of size 3',56,WHITE,1-smooth(t,12.4,.6))
        for i,col in enumerate([GOLD,CYAN,PURPLE]):
            text(xs[i],92,'colour '+str(i+1),42,col,smooth(t,13+i*.22,.55))
        for row,values in enumerate(original):
            a=smooth(t,3.23+row*.17,.47)*(1-(row==3)*smooth(t,10,1.4))
            y=ys[row]
            act=smooth(t,6.95+row*.75,.65)*(1-smooth(t,12.1,.8))
            text(148,y,'{',79,GRAY,a*(1-sort),'math')
            text(876,y,'}',79,GRAY,a*(1-sort),'math')
            if row!=3:
                path([(932,y),(949,y+20),(987,y-26)],MINT,6,p=act)
            else:
                line(940,y-18,982,y+18,RED,5,a,p=act)
                line(940,y+18,982,y-18,RED,5,a,p=act)
            for j,v in enumerate(values):
                target=(0 if v==1 else (1 if v%2==0 else 2))
                x=lerp(xs[j],xs[target],sort)
                yy=y+(57 if j>target else -57)*sin(pi*sort)*(j!=target)
                tint=smooth(t,4.34+(v-1)*.23,.55)
                dot(x,yy,55,colors[v],a*tint*.13)
                circle(x,yy,55,colors[v],3,a,p=tint)
                text(x,yy,v,70,WHITE,a*(1-tint),'math')
                if v==6 and row==2:
                    text(x,yy-30*change,'6',70,CYAN,a*tint*(1-change),'math')
                    text(x,yy+30*(1-change),'4',70,CYAN,a*tint*change,'math')
                else:
                    text(x,yy,v,70,colors[v],a*tint,'math')
        # Three independent random choices give 3! good colour orders out of 27.
        pre=1-smooth(t,12.35,.6)
        text(1418,238,'all three colours',55,WHITE,smooth(t,6.67,.7)*pre)
        for i,cs in enumerate(itertools.permutations((GOLD,CYAN,PURPLE))):
            x,y=1260+340*(i%2),370+96*(i//2)
            for j,col in enumerate(cs):
                dot(x+72*(j-1),y,24,col,smooth(t,7.5+i*.25,.6)*pre)
        text(1418,708,'6 out of 27',63,MINT,smooth(t,9.95,.83)*pre)
        for i,c in enumerate((GOLD,CYAN,PURPLE)):
            a=smooth(t,18.9+i*1.45,.8)*(1-smooth(t,25.6,.4))
            rect(xs[i],386,152,486,c,4,a,r=66)
            text(xs[i],701,('equal','different','different')[i],43,c,a)
        ok=smooth(t,13.45,.73)*(1-smooth(t,25.3,.71))
        if t < 26:
            flower(t,1410,424,.9,14.3)
        # Replace the drawing during the partial repetition demonstration.
        if t>=25.45:
            # Mask only the diagram as its sets have changed.
            rect(1410,430,798,733,None,a=smooth(t,25.45,.54),fill=BG)
        text(1410,780,'sunflower',55,MINT,smooth(t,22.55,.65)*ok)
        q=smooth(t,27.57,1.05)
        rect(xs[1],466,153,314,RED,5,q,r=63)
        text(1418,227,'Two copies of 4',58,RED,q)
        text(1418,396,'1st ∩ 2nd = {1}',57,WHITE,smooth(t,28.6,.6),'math')
        text(1418,527,'2nd ∩ 3rd = {1, 4}',57,WHITE,smooth(t,29.67,.6),'math')
        text(1418,701,'different intersections',51,RED,smooth(t,30.64,.65))
        return
    if t<45.5:
        if not scene(t,32.5,45.5):return
        # Letter counts in the second and third columns detect partial repeats.
        W=('123','145','143')
        st=(39.15,41.54)
        text(239,103,'words',49,WHITE)
        for i,j in enumerate('ABC'):
            y=270+i*146
            a=smooth(t,32.75+i*.38,.6)
            text(132,y,j,58,WHITE,a,'math')
            for k,col in enumerate((GOLD,CYAN,PURPLE)):
                text(232+k*82,y,W[i][k],65,col,a,'math')
        for k in (1,2):
            q=smooth(t,st[k-1],.5)*(1-smooth(t,st[k-1]+2.06,.3))
            rect(232+k*82,416,68,407,(CYAN,PURPLE)[k-1],4,q,r=28)
        line(500,70,500,802,DIM,3,p=smooth(t,32.66,.9))
        text(1175,103,'Three choices, with repetition',49,WHITE)
        # Each table fixes the first row. Its cells enumerate the 2nd and 3rd.
        for i,j in enumerate('ABC'):
            x=739+453*i
            a=smooth(t,34.15+.9*i,.8)
            text(x,238,'first row '+j,46,GOLD,a)
            for u,v in itertools.product(range(3),repeat=2):
                cx,cy=x+(v-1)*132,481+(u-1)*107
                triple=''.join('ABC'[k] for k in (i,u,v))
                gate=smooth(t,34.22+.9*i+.065*(3*u+v),.38)
                f=0
                for k in (1,2):
                    if len({W[q][k] for q in (i,u,v)})==2:
                        f=smooth(t,st[k-1]+.075*(3*u+v)+.25,.65)
                        break
                text(cx,cy,triple,46,WHITE,gate*(1-.87*f),'math')
                if i==u==v:
                    rect(cx,cy,119,83,MINT,4,smooth(t,42.8+.38*i,.6),r=14)
        for val,a,b in [(27,36.8,40.23),(9,40.23,42.63),(3,42.63,45.5)]:
            alpha=smooth(t,a,.55)*(1-smooth(t,b,.26))
            text(1186,750,str(val)+' triples',62,MINT,alpha)
        return
    if t<52:
        if not scene(t,45.5,52):return
        text(960,103,'N words with no sunflower',56,WHITE)
        for i in range(5):
            x=478+241*i
            p=smooth(t,45.85+.29*i,.5)
            for j in range(3):
                text(x,269+92*j,'abcde'[i],65,(GOLD,CYAN)[i%2],p,'math')
            rect(x,363,139,299,MINT,3,p*(1-smooth(t,47.85,.6)),r=44)
            arrow(x,542,x,618,MINT,4,p=smooth(t,47.72+.16*i,.64))
        text(960,705,'log₂ N  ≤  C × k',78,GOLD,smooth(t,48.45,.86))
        text(960,805,'C depends only on the number of petals',46,MINT,smooth(t,49.56,.92))
        return
    if scene(t,52,60):
        end(13,'Yes, an exponential bound works')
        text(960,426,'Without a sunflower',52,GRAY,smooth(t,52.35,.65))
        text(549,578,'number of sets',65,WHITE,smooth(t,52.91,.66))
        text(890,578,'≤',78,GOLD,smooth(t,53.65,.68),'math')
        text(1080,578,'eᵏ',71,ORANGE,smooth(t,54.22,.76))
        text(1180,578,'×',64,GRAY,smooth(t,54.92,.65),'math')
        text(1281,578,'2',76,CYAN,smooth(t,55.24,.71),'math')
        text(1333,537,'Ck',44,CYAN,smooth(t,55.37,.57),'math')
        text(1450,578,'=',76,GOLD,smooth(t,56.12,.75),'math')
        text(1590,578,'Bᵏ',77,GOLD,smooth(t,56.67,.78))
        text(960,767,'OpenAI, 2026',54,MINT,smooth(t,57.25,.8))


scripts[113]=('The sunflower conjecture',[
    (0,'For triples, give every number a random colour.\nUse that colour wherever the number appears.'),
    (6.5,'Keep sets with every colour. For sets of size k,\nsome colouring keeps at least a fraction e⁻ᵏ.'),
    (13,'Read each surviving set in colour order.\nEach becomes a word, one letter per colour.'),
    (19.5,'Equal entries give the core. Columns with all\ndifferent entries give the separate petals.'),
    (26,'A repeat in just two rows spoils this sunflower.\nTest each column for these partial repeats.'),
    (32.5,'Now take three words with no sunflower.\nChoose three rows, allowing repeated choices.'),
    (39,'The tests leave only triples in which all\nthree rows are copies of the same word.'),
    (45.5,'The hard step uses tensors to bound the number\nof words, even with unlimited letter choices.'),
    (52,'Undoing the colouring still gives a constant\nraised to k. The conjecture is true.'),
],draw113)


def member(x,y,key,a=1,d=111,sz=75,select=None):
    # Leave the braces in place when copying an element to another set.
    if not key:
        text(x,y,'∅',sz,GRAY,a,'math')
        return
    width=(len(key)+1)*d
    for sign,ch in ((-1,'{'),(1,'}')):
        text(x+sign*width*.5,y,ch,sz,GRAY,a,'math')
    for i,j in enumerate(key):
        xx=x+(i-(len(key)-1)/2)*d
        col=tints['abc'.index(j)]
        text(xx,y,j,sz,col,a,'math')
        if i:
            text(xx-.5*d,y+.17*sz,',',sz*.8,GRAY,a,'math')
        if select and j==select[0]:
            circle(xx,y,sz*.55,col,3,a*select[1])


def draw14(t):
    if t<26:
        if not scene(t,3.2,26):return
        # Two copies of b in the inputs merge into one in their union.
        diamond=smooth(t,12.98,1.82)
        x1=lerp(490,436,diamond)
        x2=1920-x1
        ymid=lerp(240,455,diamond)
        yu=lerp(649,130,diamond)
        yd=762
        names=('ab','bc','abc','')
        coords=((x1,ymid),(x2,ymid),(960,yu),(960,yd))
        fades=(smooth(t,3.25,.72),smooth(t,4.05,.72),smooth(t,7.56,.5),smooth(t,14.2,1.05))
        text(960,92,'Take their union',54,WHITE,smooth(t,3.48,.72)*(1-diamond))
        text(960,240,'∪',98,GOLD,smooth(t,5.06,.86)*(1-diamond),'math')
        for j in range(2):
            x=(x1,x2)[j]
            arrow(x,315,830+260*j,556,GRAY,4,(1-diamond),smooth(t,5.9+j*.3,.8))
            # Inclusion links in the diamond.
            line(lerp(x,960,.18),407,lerp(x,960,.83),191,DIM,3,p=smooth(t,14.8,.89))
            line(lerp(x,960,.10),514,lerp(x,960,.85),710,DIM,3,p=smooth(t,15.1,.98))
        if t<10:
            for j,letter in enumerate('abbc'):
                x=[414,566,1354,1506][j]
                xout=[808,960,960,1112][j]
                a=smooth(t,6.56+j*.18,1.24)
                text(lerp(x,xout,a),lerp(ymid,yu,a),letter,87,tints['abc'.index(letter)],min(1,5*a)*(1-smooth(t,8.22,.39)),'math')
        for i,(x,y) in enumerate(coords):
            a=fades[i] if i!=2 else smooth(t,8.21,.38)
            member(x,y,names[i],a,152,87,('b',smooth(t,8.56,.6)*(1-smooth(t,12,.8))))
        text(960,800,'one copy of b',49,ORANGE,smooth(t,9.78,.7)*(1-diamond))
        for i,(v,w,out) in enumerate(((3,0,0),(1,0,2),(1,2,2))):
            start=16.55+2.89*i
            a=smooth(t,start,.38)*(1-smooth(t,start+2.44,.45))
            for direction,idx in enumerate((v,w)):
                x,y=coords[idx]
                line(x-135,y+65,x+135,y+65,GOLD,4,a,smooth(t,start+direction*.35,.45))
            x,y=coords[out]
            ellipse=[(x+(365 if out==2 else 294)*cos(j*tau/96),y+83*sin(j*tau/96)) for j in range(96)]
            path(ellipse,MINT,4,a,smooth(t,start+.95,.86),closed=True)
            text(960,451,'∪',73,GOLD,a,'math')
        return
    if t<33:
        if not scene(t,26,33):return
        text(433,104,'4 sets',54,WHITE)
        text(1307,104,'How often?',54,WHITE)
        line(788,75,788,814,DIM,3,p=smooth(t,26.2,.66))
        sets=('','ab','bc','abc')
        for row,key in enumerate(sets):
            y=255+row*164
            member(433,y,key,smooth(t,26.24+.25*row,.5),139,80)
        for i,col in enumerate(tints):
            ch='abc'[i]
            rows=[r for r,s in enumerate(sets) if ch in s]
            start=27.14+i*1.34
            y=281+i*195
            text(958,y,ch,81,col,smooth(t,start,.35),'math')
            for n in range(4):
                x=1100+n*148
                line(x-65,y,x+65,y,DIM,3,smooth(t,start+.12,.4))
                if n>=len(rows):continue
                j=rows[n]
                sx=433+139*(sets[j].index(ch)-(len(sets[j])-1)/2)
                sy=255+j*164
                p=smooth(t,start+n*.31,.67)
                circle(sx,sy,43,col,3,p=p)
                dot(lerp(sx,x,p),lerp(sy,y,p)-87*sin(pi*p),20,col,min(1,p*4))
            text(1725,y,str(len(rows))+' / 4',59,col,smooth(t,start+.98,.45),'math')
        text(1305,791,'b occurs in three sets',48,ORANGE,smooth(t,30.93,.91))
        return
    if t<52:
        if not scene(t,33,52):return
        # Every one of the eight sets remains visible as we change pairings.
        sets=('','b','c','bc','a','ab','ac','abc')
        def position(key,j):
            pivot='abc'[j]
            rest='abc'.replace(pivot,'')
            order=(0 if rest[0] not in key else 1)+(0 if rest[1] not in key else 2)
            return (1450 if pivot in key else 470,261+157*order)
        stages=[(0,33,45.5),(1,45.5,48.6),(2,48.6,52)]
        for j,lo,hi in stages:
            a=smooth(t,lo+(0 if j==0 else .62),.45)*(1-smooth(t,hi-.42,.42))
            col=tints[j]
            ch='abc'[j]
            text(470,108,'without  '+ch,55,GRAY,a)
            text(1450,108,'with  '+ch,55,col,a)
            for r in range(4):
                y=261+r*157
                p=smooth(t,(39.15+.9*r if j==0 else lo+.75+r*.28),.67)
                arrow(799,y,1121,y,col,4,a,p)
                if p>0:
                    text(960,y-44,'+ '+ch,45,col,a*p)
        q1=smooth(t,45.5,.84)
        q2=smooth(t,48.6,.84)
        for i,key in enumerate(sets):
            p,q,r=[position(key,j) for j in range(3)]
            x,y=[lerp(lerp(u,v,q1),w,q2) for u,v,w in zip(p,q,r)]
            # Curve the exchange paths so sets moving in opposite directions separate.
            y+=67*(sin(pi*q1)*(p[0]-q[0])/980+sin(pi*q2)*(q[0]-r[0])/980)
            a=smooth(t,33.27+i*.51,.6)
            # Clear the middle of each exchange while the two columns trade places.
            for phase,start_pt,end_pt in ((q1,p,q),(q2,q,r)):
                if start_pt!=end_pt:
                    a*=1-smooth(phase,.05,.21)+smooth(phase,.74,.21)
            j=2 if t>=48.6 else 1 if t>=45.5 else 0
            start=(39.15,46.25,49.35)[j]
            fr=(position(key,j)[1]-261)/157
            s=smooth(t,start+.54+fr*(.9 if j==0 else .28),.42)
            if j<2:s*=1-smooth(t,stages[j][2]-.42,.42)
            member(x,y,key,a,124,71,('abc'[j],s))
        return
    if scene(t,52,60):
        end(14,'Must some element reach half?')
        # Show the four pairs from the power set, with one element selected.
        for row in range(4):
            y=408+119*row
            a=smooth(t,52.46+.68*row,.59)
            left=('','b','c','bc')[row]
            member(445,y,left,a,99,61)
            arrow(702,y,871,y,CYAN,4,a,p=smooth(t,52.83+.68*row,.56))
            member(1160,y,'a'+left,a,99,61,('a',smooth(t,53.51+.68*row,.51)))
        line(1451,350,1451,828,DIM,3,p=smooth(t,55.27,1))
        text(1641,499,'4 of 8',66,CYAN,smooth(t,55.85,.73))
        text(1641,665,'50%',86,GOLD,smooth(t,56.87,.86))


scripts[14]=('Frankl’s union-closed sets conjecture',[
    (0,'Take two sets of letters. Their union contains\nevery letter that appears in either set.'),
    (6.5,'The letter b appears on both sides.\nIn the union we write it only once.'),
    (13,'Keep these three sets and add the empty set.\nWe now have a family of four sets.'),
    (19.5,'Take the union of any two. The result is\nalready here. Our family is union-closed.'),
    (26,'How often does each letter appear?\nThe letter b turns up in three of the four sets.'),
    (33,'Now take all eight subsets of three letters.\nThis family is union-closed too.'),
    (39,'Pair each set missing a with the same set\nplus a. Exactly half contain a.'),
    (45.5,'The same pairing works for b and c.\nSo half is the most we could guarantee.'),
    (52,'In every finite union-closed family containing a\nnonempty set, must some element reach half?')
],draw14)


# Edges of the Fano plane in triangle order, then medians and the incircle.
triples=((0,3,1),(1,4,2),(2,5,0),(0,6,4),(1,6,5),(2,6,3),(3,4,5))
colourings=tuple(itertools.product((0,1),repeat=7))


def single_colour(bits):
    return [i for i,edge in enumerate(triples) if len({bits[j] for j in edge})==1]


# Sort examples by how many triples fail. Each of the 128 cases is counted.
cases=sorted((len(single_colour(bits)),bits) for bits in colourings)
assert len(cases)==128 and cases[0][0]==1
assert [sum(num==x for num,b in cases) for x in [1,2,4,7]]==[70,42,14,2]


def triangle(x,y,r):
    return [(x+r*cos(tau*i/3-pi/2),y+r*sin(tau*i/3-pi/2)) for i in range(3)]


def fano(t,x,y,r,bits,show=True):
    corners=triangle(x,y,r)
    pts=corners+[((u[0]+v[0])/2,(u[1]+v[1])/2) for u,v in zip(corners,corners[1:]+corners[:1])]+[(x,y)]
    shaded=smooth(t,25.93,1.73)
    failures=single_colour(bits)
    q=smooth(t,27.82,.88)
    for j,(u,v,w) in enumerate(triples):
        p=smooth(t,19.97+j*.61,.94)
        if j<6: line(*pts[u],*pts[w],GRAY,4,p=p)
        else: circle(x,y,r/2,GRAY,4,p=p)
    for j in failures:
        u,v,w=triples[j]
        if j<6: line(*pts[u],*pts[w],GOLD,8,q)
        else:circle(x,y,r/2,GOLD,8,q)
    for j,(u,v,w) in enumerate(triples):
        if show:
            yy=215+j*94
            a=smooth(t,20.29+j*.61,.71)*(1-smooth(t,38.44,.53))
            text(1178,yy,'side' if j<3 else 'median' if j<6 else 'circle',44,GRAY,a,align='right')
            for z,node in enumerate((u,v,w)):
                col=(BLUE,RED)[bits[node]]
                cx=1317+137*z
                dot(cx,yy,34,GRAY,a*(1-shaded))
                dot(cx,yy,34,col,a*shaded)
                text(cx,yy,'ABCDEFG'[node],37,BG,a,'bold')
            if j in failures:
                rect(1454,yy,405,84,GOLD,4,q*a,r=42)
    for k,(u,v) in enumerate(pts):
        appear=smooth(t,19.55+k*.12,.56)
        dot(u,v,38,GRAY,appear*(1-shaded),BG,4)
        dot(u,v,38,(BLUE,RED)[bits[k]],appear*shaded,BG,4)
        text(u,v,'ABCDEFG'[k],42,BG,appear,'bold')


def draw15(t):
    if t<13:
        if not scene(t,3.2,13):return
        pts=triangle(960,528,358)
        for order,i in enumerate((1,2)):
            line(*pts[0],*pts[i],GRAY,6,p=smooth(t,4.15+order*.79,1.3))
        for j,(u,v) in enumerate(pts):
            a=smooth(t,3.28+j*.28,.7)
            b=smooth(t,6.75+1.3*j,.59)
            dot(u,v,53,WHITE,a)
            dot(u,v,53,(RED,BLUE,BLUE)[j],b)
            if j==0:continue
            circle(u,v,71,MINT,4,p=smooth(t,8.35+(j-1)*1.38,.85))
        text(960,578,'both colours',50,MINT,smooth(t,10.18,.83))
        p=smooth(t,11.15,1.38)
        line(pts[2][0]+72,pts[2][1],pts[1][0]-72,pts[1][1],GOLD,5,p=p,dash=True)
        return
    if t<19.5:
        if not scene(t,13,19.5):return
        text(960,100,'Which pair has just one colour?',54,WHITE)
        for i,cols in enumerate(((RED,BLUE,BLUE),(RED,RED,BLUE),(RED,BLUE,RED),(RED,RED,RED))):
            a=smooth(t,13.33+.81*i,.68)
            pts=triangle(315+430*i,472,179)
            for j in range(3):
                k=(j+1)%3
                line(*pts[j],*pts[k],GRAY,4,a)
                if cols[j]==cols[k]:
                    line(*pts[j],*pts[k],GOLD,8,a,smooth(t,13.98+i*.81,.66))
            for j,(x,y) in enumerate(pts):
                dot(x,y,29,cols[j],a)
        text(960,743,'m(2) = 3',85,GOLD,smooth(t,17.17,.85),'math')
        return
    if t<45.5:
        if not scene(t,19.5,45.5):return
        text(487,801,'The Fano plane',54,WHITE,smooth(t,20,.68))
        text(1392,95,'7 triples',54,WHITE,smooth(t,20,.68)*(1-smooth(t,38.45,.51)))
        if t<39:
            masks=((0,0,0,1,1,1,1),(0,0,0,0,1,1,1),(1,0,0,0,1,1,1),(1,0,0,0,1,1,0),(1,0,1,0,1,1,0))
            flips=(29.61,32.88,34.98,37.29)
            idx=sum(t>=v for v in flips)
            fano(t,487,484,366,masks[idx])
            pts=triangle(487,484,366)
            for ts,xy in zip(flips,[(pts[0][0]/2+pts[1][0]/2,pts[0][1]/2+pts[1][1]/2),pts[0],(487,484),pts[2]]):
                a=smooth(t,ts-.54,.4)*(1-smooth(t,ts+.17,.48))
                circle(*xy,54,GOLD,5,a)
        else:
            # Hold a representative picture beside the exhaustive count.
            count=int(128*linear(t,39.43,4.31))
            n=cases[min(127,count)][0]
            bits=next(b for k,b in cases if k==n)
            fano(t,487,484,366,bits,False)
            a=smooth(t,39,.45)
            text(1365,111,'2⁷ = 128 colourings',56,WHITE,a)
            text(1288,243,'bad triples',46,GRAY,a,align='right')
            text(1654,243,'cases',46,GRAY,a)
            line(1000,299,1763,299,DIM,3,p=a)
            for j,value in enumerate((1,2,4,7)):
                y=372+j*97
                total=sum(k==value for k,b in cases[:count])
                text(1191,y,value,64,GOLD if value==n else WHITE,a,'math')
                text(1650,y,total,64,GOLD if value==n else WHITE,a,'math')
            text(1366,803,'0 successful colourings',51,ORANGE,smooth(t,43.84,.56))
        return
    if t<52:
        if not scene(t,45.5,52):return
        text(960,101,'How many sets are needed?',53,WHITE)
        text(487,324,'set size  n',50,GRAY,align='right')
        text(487,584,'minimum  m(n)',50,GRAY,align='right')
        line(174,457,1746,457,DIM,3,p=smooth(t,45.73,1.04))
        for i,v in enumerate(('3','7','23','?')):
            x=720+318*i
            a=smooth(t,46+.97*i,.58)
            for j in range(i+2):
                dot(x+48*(j-(i+1)/2),233,15,CYAN,a)
            text(x,348,i+2,68,WHITE,a,'math')
            text(x,592,v,78,GOLD if i==3 else MINT,smooth(t,46.56+i*.97,.65),'math')
        return
    if scene(t,52,60):
        end(15,'How few sets can force one colour?')
        # Tally the number of five-element edges in the upper-bound construction.
        for i in range(51):
            x=226+202*(i%6)
            y=389+50*(i//6)
            p=smooth(t,52.25+i*.072,.56)
            for u in range(5):
                dot(x+(u-2)*28,y,10,CYAN,p)
        text(1602,461,'5 per set',49,GRAY,smooth(t,53.71,.62))
        text(1602,597,'m(5) ≤ 51',74,GOLD,smooth(t,56.54,.74),'math')
        text(1602,730,'m(5) = ?',69,WHITE,smooth(t,57.52,.79),'math')


scripts[15]=('How few sets can defeat two colours?',[
    (0,'Colour the dots red or blue. Can every marked\npair contain both colours?'),
    (6.5,'Two pairs are easy. If they share a red dot,\nthe other two dots must both be blue.'),
    (13,'Join those two dots. Three pairs force a\nsame-colour pair. We write m(2) = 3.'),
    (19.5,'For triples, try seven dots. Take the three\nsides, the three medians and the circle.'),
    (26,'Each marked line or circle holds three dots.\nCan we put both colours in every triple?'),
    (32.5,'Fix one triple and another goes wrong.\nCould a different colouring work?'),
    (39,'All 128 colourings fail. Seven triples suffice,\nand six can never force a failure.'),
    (45.5,'Call this minimum m(n) for sets of size n.\nFor sets of four, the answer jumps to 23.'),
    (52,'For sets of five, 51 can force a failure.\nHow few are needed for five and larger sizes?'),
],draw15)
