"""Partly solved films: OPAC-017, OPAC-020, OPAC-031, OPAC-033 and Stanley-04."""
from film import *
from partial import board, shape, pill, para, pulse
scripts = {}


# OPAC-017 -------------------------------------------------------------------------------
def spot(cx, cy, R, i, n): return cx+R*sin((i-1)*tau/n), cy-R*cos((i-1)*tau/n)
def wheel(cx, cy, R, n, pairs, marks, a=1, turn=0, size=40, label=True, m=1):
    """Swapped spots are joined. Gold rings are the marks. turn is measured in steps."""
    circle(cx, cy, R, DIM, 3, a)
    for x,y in pairs: line(*spot(cx,cy,R,x+turn,n), *spot(cx,cy,R,y+turn,n), CYAN, 6, a)
    for i in range(1,n+1):
        x,y = spot(cx,cy,R,i+turn,n)
        if i in marks: circle(x, y, size*.52, GOLD, 5, a*m)
        dot(x, y, size*.28, CYAN if any(i in p for p in pairs) else WHITE, a)
        if label: text(*spot(cx,cy,R+size*1.25,i,n), i, size, GRAY, a, 'math')
TYPES = [('one loop of 4',(4,),True),('a loop of 3, one stays',(3,1),True),('a swap, two stay',(2,1,1),True),('two swaps',(2,2),False),('all four stay',(1,1,1,1),False)]
PICS = [((1,2),[1,4]),((2,3),[1,2]),((3,4),[2,3]),((1,4),[3,4]),((1,3),[2,4]),((2,4),[1,3])]
def draw017(t):
    if scene(t,3.2,15.5):
        text(960, 80, 'Shuffles of 4 cards, sorted by their loops', 58, WHITE)
        for i,(s,ls,ok) in enumerate(TYPES):
            y = 200+132*i; a = smooth(t,4+.55*i,.5); x = 250
            for k in ls:
                R = 40 if k > 1 else 0
                for j in range(k):
                    u,v = x+R*cos(j*tau/k), y+R*sin(j*tau/k)
                    if k > 1: line(u, v, x+R*cos((j+1)*tau/k), y+R*sin((j+1)*tau/k), CYAN, 4, a)
                for j in range(k): dot(x+R*cos(j*tau/k), y+R*sin(j*tau/k), 11, CYAN, a)
                x += 115 if k > 1 else 62
            text(700, y, s, 52, WHITE, a, align='left')
            b = smooth(t,8.3+.5*i,.5)
            text(1390, y, '✓' if ok else '✗', 60, GREEN if ok else RED, b, 'fallback')
            text(1440, y, 'can turn' if ok else 'cannot', 52, GREEN if ok else RED, b, align='left')
    if scene(t,15.5,30.5):
        k = max(0,min(6.999,(t-22.5)/1.05)) if t > 22.5 else 0
        step = int(k)+smooth(k-int(k),0,.75)
        wheel(560, 455, 290, 7, [(1,4),(2,6)], {1,3,5,7}, smooth(t,15.7), step if t < 29.85 else 7, 54, m=smooth(t,18.9))
        x = 1080
        text(x, 130, 'Put a mark where', 56, GOLD, smooth(t,18.4), 'bold', align='left')
        for i,s in enumerate(('a spot is joined to the next one','their two lines cross','a free spot has a joined one next')):
            a = smooth(t,19+.8*i); text(x+18, 235+92*i, '•', 56, GOLD, a); text(x+55, 235+92*i, s, 46, WHITE, a, align='left')
        a = smooth(t,22.6)
        text(x, 590, 'Turn the picture', 56, CYAN, a, 'bold', align='left'); text(x, 670, 'and the marks turn with it.', 52, WHITE, a, align='left')
    if scene(t,30.5,42):
        text(960, 75, 'One swap, two cards stay', 56, WHITE)
        for i,(p,m) in enumerate(PICS):
            x = 330+(i%3)*630; y = 265+(i//3)*340; a = smooth(t,30.8+.35*i)
            wheel(x-105, y, 88, 4, [p], m, a, size=34)
            w = [1,2,3,4]; w[p[0]-1],w[p[1]-1] = w[p[1]-1],w[p[0]-1]
            text(x+145, y-32, 'marks before 4:', 34, GRAY, a)
            text(x+145, y+28, ', '.join(str(j) for j in m if j < 4), 58, GOLD, smooth(t,34+.3*i), 'math')
        text(960, 822, 'Tally: 1  ·  2  ·  3  ·  1, 2  ·  2, 3  ·  1, 3   the same as the real drops', 48, GREEN, smooth(t,37))
    board(t, [('We know exactly which families can turn.','Adin, Hegedüs and Roichman, 2023'),
              ('A clear recipe for the swap families: some cards swap in pairs, and at least one stays put.','Adin and Roichman, 2023')],
             [('A clear recipe for every other family that can turn, such as those with a loop of three or more.',''),
              ('For those families we only have a proof that marks exist. It does not say where to put them.','')])
scripts['opac-017'] = ('Making cyclic descents explicit',[
    (0,'OPAC-017 asks where to put marks on a family of shuffles,\nso that the whole family can turn like a wheel.'),
    (8,'Step one is done. We know exactly which families can turn.\nWith four cards, three of the five families work.'),
    (15.5,'Step two: say where the marks go. Take shuffles made of swaps.\nJoin the spots that swap and leave the others free.'),
    (22.5,'Adin and Roichman’s three rules place the marks.\nTurn the picture one step and every mark moves one step too.'),
    (30.5,'These are the six ways to swap two of four cards.\nTheir marks match the real drops, if you count each pattern.'),
    (37,'The paper gives a matching between pictures and shuffles,\nso the recipe works for the shuffles themselves.'),
    (42,'Solved: which families can turn, and a clear recipe\nfor swaps when at least one card stays put.'),
    (51,'Still open: a clear recipe for all the other families that can turn.\nLoops of three or more are where it gets hard.'),
], draw017)


# OPAC-020 -------------------------------------------------------------------------------
FILL = [([(0,0,1)],{(0,2)}),([(0,0,1)],{(0,1)}),([(0,0),(1,)],{(1,0)}),([(0,1),(0,)],{(1,0)})]
def draw020(t):
    if scene(t,3.2,20):
        text(960, 80, 'Shuffle the letters x, y and z', 58, WHITE)
        for g,(cx,names) in enumerate(((500,('x²','y²','z²')),(1420,('yz','xz','xy')))):
            a = smooth(t,3.9+g*.8)
            r = smooth(t,7.6,1.4)+smooth(t,10,1.4)
            for i,s in enumerate(names):
                th = (i+r)*tau/3
                x,y = cx+190*sin(th), 375-190*cos(th)
                circle(x, y, 66, (CYAN,PURPLE)[g], 4, a, fill=fade((CYAN,PURPLE)[g],.14)); text(x, y, s, 62, WHITE, a, 'math')
            for i in range(3):
                arc(cx, 375, 190, -pi/2+i*tau/3+.42, -pi/2+(i+1)*tau/3-.42, DIM, 4, a)
            b = smooth(t,13+.5*g)
            text(cx, 680, 'the sum never changes', 46, GREEN, b); text(cx, 750, 'the differences mix', 46, ORANGE, smooth(t,14.4+.5*g))
        text(960, 838, '6  =  2 × 1  +  2 × 2', 64, GOLD, smooth(t,16.6), 'math')
    if scene(t,20,33):
        text(960, 80, 'Count them by filling boxes', 58, WHITE)
        for i,(rows,bar) in enumerate(FILL):
            x = 250+(i%2)*330+(i//2)*860; a = smooth(t,21+1.1*i); s = 92
            for r,row in enumerate(rows):
                for c,v in enumerate(row):
                    gold = (r,c) in bar
                    rect(x+(c+.5)*s-60, 300+(r+.5)*s, s, s, GOLD if gold else CYAN, 4, a, fade(GOLD if gold else CYAN,.15))
                    text(x+(c+.5)*s-60, 303+(r+.5)*s, v, 58, GOLD if gold else WHITE, a, 'math')
        text(490, 210, 'never changes', 50, GREEN, smooth(t,20.6)); text(1350, 210, 'differences', 50, ORANGE, smooth(t,22.8))
        text(490, 600, '2', 100, GREEN, smooth(t,26.2), 'math'); text(1350, 600, '2', 100, ORANGE, smooth(t,26.6), 'math')
        text(960, 745, 'One number is gold and the numbers add up to 1.', 48, WHITE, smooth(t,24.6))
        text(960, 820, 'Nothing is subtracted. You just count pictures.', 48, GOLD, smooth(t,27.6))
    if scene(t,33,42):
        for x,rows,s1,s2,z,c in ((330,(5,1,1),'Hooks','one row and one column',33.3,GREEN),(960,(3,3,2,1,1),'Up to 3 columns','any height',35.4,GREEN),(1590,(5,4,2),'Everything else','no rule yet',38,ORANGE)):
            a = smooth(t,z); s = 62
            shape(x-rows[0]*s/2, 175, rows, s, c, a)
            text(x, 590, s1, 58, WHITE, a, 'bold'); text(x, 665, s2, 46, GRAY, a)
            text(x, 775, '✓' if c == GREEN else '?', 90, c, smooth(t,z+.7), 'fallback' if c == GREEN else 'bold')
    board(t, [('A rule for every hook shape: one row and one column that share a corner.','Narayanan, 2024'),
              ('A rule for every shape with at most three columns.','Lee, 2025')],
             [('Shapes with four or more columns that are not hooks, such as two rows of four.',''),
              ('One counting rule that covers every shape at once.','')])
scripts['opac-020'] = ('The restriction problem',[
    (0,'Shuffle x, y and z. The six products of two letters\nshuffle too, in two separate rings of three.'),
    (12.5,'Each ring splits again: its sum never changes,\nand its two differences mix. Two kinds of piece, twice each.'),
    (20,'OPAC-020 asks for things to list, so that the length\nof the list is the number of pieces of each kind.'),
    (27,'For this family a list is known: fill boxes with numbers by\nset rules. Two pictures for one kind, two for the other.'),
    (33,'Big families are labelled by shapes made of boxes.\nThe rules we have cover two sorts of shape.'),
    (42,'Solved: hook shapes, and every shape with at most three columns.\nIn both, the answer is a count with nothing to subtract.'),
    (51,'Still open: the wider shapes that are not hooks,\nand one rule that works for all of them.'),
], draw020)


# OPAC-031 -------------------------------------------------------------------------------
RACES = ['A|B|C','A|C|B','B|A|C','B|C|A','C|A|B','C|B|A','A|BC','B|AC','C|AB','AB|C','AC|B','BC|A','ABC']
DIMS = {(0,0):1,(1,0):2,(2,0):2,(3,0):1,(0,1):2,(1,1):3,(2,1):1,(0,2):1}
def race(x, y, s, a, k=30):
    g = s.split('|')
    for i,h in enumerate(g):
        X = x+(i-(len(g)-1)/2)*k*2.6
        rect(X, y+k*.95+(len(g)-i)*k*.28, k*2.3, k*.4+(len(g)-i)*k*.56, None, 0, a, fade(GRAY,.28))
        for j,ch in enumerate(h):
            col = {'A':CYAN,'B':ORANGE,'C':PURPLE}[ch]
            dot(X+(j-(len(h)-1)/2)*k*.74, y, k*.34, col, a)
def draw031(t):
    if scene(t,3.2,14):
        for i,(s,q,c) in enumerate((('x₁ x₂  =  x₂ x₁','ordinary letters',CYAN),('θ₁ θ₂  =  − θ₂ θ₁','sign-changing letters',ORANGE))):
            a = smooth(t,3.7+2*i); text(960, 170+230*i, s, 92, c, a, 'math'); text(960, 260+230*i, q, 46, GRAY, a)
        a = smooth(t,8.2)
        text(960, 620, 'Count as zero: every expression that shuffling leaves alone', 50, WHITE, a)
        text(960, 700, 'x₁ + x₂ = 0        x₁ x₂ = 0        θ₁ + θ₂ = 0', 58, RED, smooth(t,9), 'math')
        text(960, 810, 'What is left with two letters:  1,  x₁,  θ₁', 56, GREEN, smooth(t,11), 'math')
    if scene(t,14,28):
        text(960, 75, 'Races with ties', 60, WHITE)
        for i,s in enumerate(('A|B','B|A','AB')): race(560+400*i, 200, s, smooth(t,14.6+.5*i), 44)
        text(960, 340, 'two runners: 3 results', 48, GRAY, smooth(t,16))
        for i,s in enumerate(RACES):
            r = 0 if i < 7 else 1
            x = 960+(i-3)*250 if not r else 960+(i-7-2.5)*250
            race(x, 455+180*r, s, smooth(t,18+.33*i,.4), 31)
        text(960, 822, 'three runners: 13 results', 56, GOLD, smooth(t,22.6))
    if scene(t,28,42):
        text(960, 70, 'Three letters of each kind: what is left', 56, WHITE)
        for (d,k),v in DIMS.items():
            x,y = 590+250*d, 640-190*k; a = smooth(t,28.8+.5*(d+k*1.6),.5)
            rect(x, y, 226, 166, CYAN if not k else ORANGE, 3, a, fade(CYAN if not k else ORANGE,.1), r=14)
            for j in range(v): dot(x+(j-(v-1)/2)*56, y-20, 19, CYAN if not k else ORANGE, a)
            text(x, y+44, v, 44, WHITE, a, 'math')
        for d in range(4): text(590+250*d, 765, d, 46, GRAY, 1, 'math')
        for k in range(3): text(420, 640-190*k, k, 46, GRAY, 1, 'math')
        text(965, 835, 'how many x’s', 44, CYAN); text(210, 450, 'how many θ’s', 44, ORANGE)
        text(1560, 330, '1+2+2+1', 56, CYAN, smooth(t,33.6), 'math'); text(1560, 400, '+ 2+3+1 + 1', 56, ORANGE, smooth(t,34.2), 'math')
        text(1560, 500, '= 13', 92, GOLD, smooth(t,35.2), 'math')
    board(t, [('One set of x’s with one set of θ’s: the number of pieces for any number of letters, sorted by degree.','Rhoades and Wilson, 2024'),
              ('In that case we also know how shuffles move the pieces around.','Murai, Rhoades and Wilson, 2025')],
             [('Two sets of x’s with one set of θ’s. Zabrocki made a precise guess in 2019, still unproved.',''),
              ('The full picture for more sets, and for symmetry groups in general.','')])
scripts['opac-031'] = ('Coinvariants in commuting and anticommuting variables',[
    (0,'Two kinds of letters. Ordinary ones swap freely.\nThe others change sign whenever they swap.'),
    (8,'Call an expression zero if shuffling the labels never changes it.\nWith two of each letter, three pieces are left.'),
    (14,'Three is also the number of ways two runners can finish,\nif ties are allowed. Is that luck?'),
    (21,'No. Three runners can finish in 13 ways,\nand 13 pieces are left when there are three of each letter.'),
    (28,'Rhoades and Wilson proved this for any number of letters.\nThey even count the pieces of each degree.'),
    (35,'Here is the count for three: pieces sorted by\nhow many x’s and how many θ’s they use.'),
    (42,'Solved: one set of ordinary letters with one that changes sign.\nWe know the pieces, and how shuffles move them.'),
    (51,'Still open: what happens with more sets of letters,\nand with other kinds of symmetry in general.'),
], draw031)


# OPAC-033 -------------------------------------------------------------------------------
Q = {'A':(0,-150),'B':(150,90),'C':(-150,90),'D':(-390,90)}
E33 = [('A','B'),('B','C'),('C','A'),('C','D')]
def net(cx, cy, gone='', hot=(), a=1, s=1, live=True):
    for p,q in E33:
        (x,y),(u,v) = Q[p],Q[q]; d = hypot(u-x,v-y); f = 54/d/1
        off = p in gone or q in gone
        c = GOLD if (p,q) in hot else GRAY
        arrow(cx+s*(x+(u-x)*f), cy+s*(y+(v-y)*f), cx+s*(u-(u-x)*f), cy+s*(v-(v-y)*f), c, 5, a*(.1 if off else 1), head=22)
    for p,(x,y) in Q.items():
        off = p in gone
        circle(cx+s*x, cy+s*y, 42*s+4, DIM if off else CYAN, 4, a*(.35 if off else 1), fill=BG)
        text(cx+s*x, cy+s*y, p, 48*s+4, WHITE, a*(.2 if off else 1), 'bold')
def draw033(t):
    if scene(t,3.2,13):
        net(1010, 330, hot=[('C','D')] if t > 7 else (), a=smooth(t,3.5), s=1.25)
        a = smooth(t,7.2)
        text(960, 640, 'Nothing leaves D, so C → D is on no endless trip', 52, GOLD, a)
        text(960, 735, 'It is an arrow we may test.', 50, WHITE, smooth(t,8.6))
    if scene(t,13,28):
        for i,(g,s,z) in enumerate((('C','delete C',13.6),('D','delete D',15.4),('CD','delete both',19.6))):
            x = 400+580*i; a = smooth(t,z); net(x, 290, g, a=a, s=.78)
            text(x-60, 520, s, 50, WHITE, a); text(x-60, 610, '✓', 74, GREEN, smooth(t,z+1.1), 'fallback')
        a = smooth(t,17.2); line(170, 690, 1080, 690, CYAN, 5, p=a); text(625, 745, 'the Banff test', 52, CYAN, a)
        a = smooth(t,21); line(170, 800, 1660, 800, ORANGE, 5, p=a); text(915, 852, 'the Louise test asks for all three', 48, ORANGE, a)
    if scene(t,28,42):
        text(960, 75, 'Which arrows do we have to try?', 58, WHITE)
        for i in range(48):
            r,c = divmod(i,12); x,y = 480+c*88, 205+r*88; k = i in (0,7,14,22,29,35,40,46)
            b = smooth(t,33+.02*i,.6)
            arrow(x-30, y+12, x+30, y-12, GOLD if k and b > .3 else GRAY, 5, 1 if k else 1-.82*b, head=18)
        text(960, 600, 'Before: any arrow on no endless trip', 50, GRAY, smooth(t,28.8))
        text(960, 685, 'Now: only arrows that start at a source or end at a sink', 50, GOLD, smooth(t,33.4))
        for x,s,out in ((640,'source: arrows only go out',1),(1280,'sink: arrows only come in',0)):
            a = smooth(t,36+(1-out)*.6)
            circle(x, 785, 24, CYAN, 4, a)
            for d in (-1,1):
                if out: arrow(x+d*32, 785, x+d*100, 785, GOLD, 5, a, head=18)
                else: arrow(x+d*100, 785, x+d*32, 785, GOLD, 5, a, head=18)
            text(x, 855, s, 40, GRAY, a)
    board(t, [('Both tests can skip most arrows. Trying the ones at a source or a sink is enough.','Ervin and Jackson, 2024'),
              ('Two sister questions, OPAC-034 and OPAC-035, are fully answered.','Ervin and Jackson, 2024')],
             [('Is there a network that passes the Banff test and fails the Louise test?',''),
              ('Nobody has found one, and nobody has proved that none exists.','')])
scripts['opac-033'] = ('Banff quivers that are not Louise?',[
    (0,'A network of one-way arrows. We may test an arrow\nif no endless trip runs through it, like C to D here.'),
    (13,'Banff test: delete each end of the arrow in turn.\nBoth smaller networks have to pass as well.'),
    (19.5,'Louise test: the network without both ends must pass too.\nSo everything that passes Louise passes Banff.'),
    (28,'Networks can also be rewired by set rules, so there may be\nendlessly many arrows to try. That makes the tests hard to use.'),
    (33,'Ervin and Jackson cut the list down.\nOnly arrows at a source or a sink matter, in both tests.'),
    (42,'Solved: a much simpler version of both tests.\nIt also settled two neighbouring problems.'),
    (51,'Still open: the main question. Can a network\npass Banff and fail Louise?'),
], draw033)


# Stanley-04 -----------------------------------------------------------------------------
def loop(cx, cy, R, n, color=CYAN, a=1, p=1, turn=0, r=11):
    pts = [(cx+R*sin(i*tau/n+turn), cy-R*cos(i*tau/n+turn)) for i in range(n)]
    path(pts, color, 5, a, p, closed=True)
    for x,y in pts: dot(x, y, r, WHITE, a*(p > .9))
    return pts
def draws04(t):
    if scene(t,3.2,15):
        text(960, 80, 'Score of a loop  =  corners − 4', 62, WHITE, smooth(t,6))
        for i,n in enumerate((4,5,6,7)):
            x = 290+447*i; loop(x, 350, 140, n, a=1, p=smooth(t,3.5+.5*i,1), turn=pi/4 if n == 4 else 0)
            text(x, 580, f'{n} − 4  =  {n-4}', 66, GREEN, smooth(t,7+.6*i), 'math')
        text(960, 740, 'Never below zero', 60, GOLD, smooth(t,10.4), 'bold')
        text(960, 815, 'A triangle would give −1, but it is not allowed: its middle is missing.', 44, GRAY, smooth(t,11.6))
    if scene(t,15,27):
        text(960, 75, 'Join two loops: every corner to every corner', 56, WHITE)
        A = loop(560, 330, 165, 5, CYAN, p=smooth(t,15.3)); B = loop(1360, 330, 165, 6, ORANGE, p=smooth(t,15.7))
        for i,(p,q) in enumerate((p,q) for p in A for q in B): line(*p, *q, GRAY, 1.6, .45, p=smooth(t,17+.06*i,.7))
        text(560, 590, '5 − 4 = 1', 56, CYAN, smooth(t,19.6), 'math'); text(1360, 590, '6 − 4 = 2', 56, ORANGE, smooth(t,20), 'math')
        text(960, 700, 'score  =  1 × 2  =  2', 78, GREEN, smooth(t,21.2), 'math')
        text(960, 805, 'A mesh of dimension 3. The scores multiply.', 48, WHITE, smooth(t,22.4))
    if scene(t,27,42):
        for R,c,z in ((385,ORANGE,33.6),(268,GREEN,30.2),(150,CYAN,27.4)):
            a = smooth(t,z); circle(520, 455, R, c, 5, 1, p=a, fill=fade(c,.09*a))
        text(520, 435, 'real', 46, CYAN, smooth(t,27.8)); text(520, 487, 'spheres', 46, CYAN, smooth(t,27.8))
        text(520, 247, 'mod 2 spheres', 44, GREEN, smooth(t,30.6)); text(520, 130, 'rational spheres', 44, ORANGE, smooth(t,34))
        y = para(1000, 175, 'Choi’s preprint: the score is never negative inside the green ring.', 50, GREEN, smooth(t,30.6), 830)
        y = para(1000, y+30, 'Green means: when we count holes with 0 and 1, the mesh looks like a sphere.', 44, WHITE, smooth(t,31.8), 830)
        y = para(1000, y+30, 'The orange ring counts holes with fractions, which miss some twists.', 44, ORANGE, smooth(t,34.6), 830)
        para(1000, y+30, 'Projective 3-space lives there: a sphere to fractions, but not to 0 and 1.', 44, GRAY, smooth(t,37), 830)
    board(t, [('The score is never negative for flag meshes of real spheres, in every odd dimension.','Choi, December 2026 preprint'),
              ('The same for every flag mesh that looks like a sphere when holes are counted with 0 and 1.','Not yet peer reviewed')],
             [('Stanley’s full question: flag meshes that look like spheres only when holes are counted with fractions.',''),
              ('Other mathematicians still have to check the preprint.','')])
scripts['stanley-04'] = ('The Charney–Davis conjecture',[
    (0,'Give a mesh a score from its corners, edges and faces.\nFor a loop, the score is the number of corners minus 4.'),
    (9.5,'In an allowed mesh, nothing that looks filled in is missing.\nSo the shortest loop has 4 corners, and no score is negative.'),
    (15,'Higher meshes are harder. Join every corner of one loop\nto every corner of another, and fill in.'),
    (21,'This mesh has dimension 3. Its score is 1 times 2.\nBut most meshes do not come from loops like this.'),
    (27,'A December 2026 preprint by Choi covers all real spheres,\nand more: everything inside the green ring.'),
    (34,'Stanley asked about the bigger orange ring.\nThe new method does not reach all of it.'),
    (42,'Solved, if the preprint holds up: every flag mesh of a sphere,\nin every odd dimension, has a score of zero or more.'),
    (51,'Still open: shapes that only look like spheres\nwhen their holes are counted with fractions.'),
], draws04)
