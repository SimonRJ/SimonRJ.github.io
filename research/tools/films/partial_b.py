"""Partly solved films: Stanley-18, Stanley-19, Other-03, Other-04 and Other-07."""
from film import *
from partial import board, shape, pill, para, pulse
from partial_check import share4, best, hooks, parts, character
scripts = {}


# Stanley-18 -----------------------------------------------------------------------------
TERMS = [((6,),1),((5,1),3),((4,2),4),((4,1,1),2),((3,3),2)]
def brackets(x0, x1, y0, y1, a):
    for x,d in ((x0,1),(x1,-1)): path([(x+18*d,y0),(x,y0),(x,y1),(x+18*d,y1)], GRAY, 4, a)
def draws18(t):
    if scene(t,3.2,14.5):
        shape(200, 235, (3,2,1), 88, CYAN, smooth(t,3.5))
        arrow(530, 365, 650, 365, GRAY, 5, smooth(t,4.6))
        G = [['h₃','h₄','h₅'],['h₁','h₂','h₃'],['0','1','h₁']]
        a = smooth(t,5); brackets(710, 1130, 205, 530, a)
        for i,row in enumerate(G):
            for j,s in enumerate(row): text(800+120*j, 260+105*i, s, 64, WHITE, smooth(t,5.1+.13*(3*i+j)), 'math')
        text(1510, 210, 'weights', 50, GOLD, smooth(t,7.4), 'bold')
        for i,(s,w) in enumerate((('straight down','0'),('one swap','+2'),('all three move','−3'))):
            a = smooth(t,7.9+.6*i); text(1300, 300+85*i, s, 46, WHITE, a, align='left'); text(1760, 300+85*i, w, 58, (GRAY,GREEN,RED)[i], a, 'math')
        text(960, 690, 'Multiply along every shuffle, weigh, and add', 54, WHITE, smooth(t,10.4))
        text(960, 780, 'The minus signs could leave something negative.', 48, ORANGE, smooth(t,12))
    if scene(t,14.5,42):
        text(960, 75, 'The answer is a mix of shapes with 6 boxes', 56, WHITE)
        for i,(rows,k) in enumerate(TERMS):
            x = 215+372*i; a = smooth(t,15.3+.7*i)
            hook = len(rows) < 2 or rows[1] == 1
            two = len(rows) < 2 or rows[1] <= 2
            c = CYAN
            if t > 21.5 and hook: c = GREEN
            if t > 28 and two: c = GREEN
            if t > 35 and not two: c = ORANGE
            s = 50
            shape(x-rows[0]*s/2, 330, rows, s, c, a)
            text(x, 220, k, 96, c if c != CYAN else WHITE, a, 'math')
            if i < 4: text(x+186, 220, '+', 64, GRAY, a, 'math')
            q = smooth(t, 21.9 if hook else 28.3 if two else 35.3)
            text(x, 560, '✓' if two else '?', 74, GREEN if two else ORANGE, q, 'fallback' if two else 'bold')
        text(960, 670, 'Hooks: never negative, for every grid', 52, GREEN, smooth(t,22.8))
        text(960, 745, 'Second row of at most 2: never negative either', 52, GREEN, smooth(t,29))
        text(960, 820, 'Second row of 3 or more: no proof in general', 52, ORANGE, smooth(t,36))
    board(t, [('Hook shapes: their weights are never negative, in every grid.','Lesnevich, with Hikita’s theorem'),
              ('Every shape whose second row has at most two boxes.','arXiv 2611.33966, a November 2026 preprint')],
             [('The weights of all other shapes. The smallest is two rows of three.',''),
              ('Stembridge’s full question: is every weight zero or more, for every grid and every immanant?','')])
scripts['stanley-18'] = ('Immanants of Jacobi–Trudi matrices',[
    (0,'A shape gives a grid of sums. Mix the grid with weights,\nsome of them negative, and you get an immanant.'),
    (14.5,'Yet the result here has no minus sign.\nIt uses 1, 3, 4, 2 and 2 copies of five shapes.'),
    (21.5,'For hooks we know why. Lesnevich turned each of these\nweights into sums that Hikita proved are never negative.'),
    (28,'A November 2026 preprint takes the same idea further:\nany shape with at most two boxes in its second row.'),
    (35,'Two rows of three is the first shape left out.\nIn this example its weight is 2, but no proof covers every grid.'),
    (42,'Solved: every hook, and with a new preprint\nevery shape whose second row is short.'),
    (51,'Still open: all the other shapes,\nand so the question as Stembridge asked it.'),
], draws18)


# Stanley-19 -----------------------------------------------------------------------------
def hill(x, y, vals, w=70, unit=62, color=ORANGE, a=1, grow=1, start=0, labels=True):
    for i,v in enumerate(vals):
        X = x+(i-(len(vals)-1)/2)*(w+14); H = v*unit*grow
        rect(X, y-H/2, w, H, color, 3, a, fade(color,.35))
        if labels: text(X, y-H-32, v, 44, WHITE, a*smooth(grow,.6,.4), 'math'); text(X, y+34, ('1','q','q²','q³','q⁴')[i+start], 40, GRAY, a, 'math')
def draws19(t):
    if scene(t,3.2,16):
        text(960, 75, 'Each shape and each shuffle give a row of bars', 56, WHITE)
        for i,(rows,w,v,st) in enumerate((((3,),'321',(1,2,2,1),0),((2,1),'132',(1,1),0),((3,1),'3412',(1,2,1),1))):
            x = 330+630*i; a = smooth(t,3.7+1.3*i); s = 48
            shape(x-150-rows[0]*s/2, 190, rows, s, CYAN, a)
            for j,ch in enumerate(w): rect(x+80+j*62, 214, 54, 70, PURPLE, 3, a, fade(PURPLE,.15), r=8); text(x+80+j*62, 214, ch, 44, WHITE, a, 'math')
            hill(x, 640, v, 84, 110, ORANGE, a, smooth(t,4.6+1.3*i,1), st)
        for i,(s,x) in enumerate((('no negatives',400),('same backwards',960),('one peak',1500))): text(x, 800, s, 54, GREEN, smooth(t,9.6+1*i))
    if scene(t,16,30):
        text(960, 75, 'Shapes × shuffles to check', 58, WHITE)
        P = (1,2,3,5,7,11,15,22,30,42); tot = [P[i]*factorial(i+1) for i in range(10)]
        for i,v in enumerate(tot):
            y = 160+61*i; a = smooth(t,16.5+.42*i,.4)
            text(300, y, f'n = {i+1}', 46, GRAY, a, 'math'); text(1200, y, f'{v:,}', 48, WHITE, a, 'math', align='right')
            text(700, y, f'{P[i]} × {factorial(i+1):,}', 42, GRAY, a, 'math')
            text(1300, y, '✓', 46, GREEN, smooth(t,21.5+.25*i,.3), 'fallback')
        text(960, 825, 'More than 164 million cases, all as Haiman predicted', 54, GOLD, smooth(t,24.6))
    if scene(t,30,42):
        text(960, 75, 'Hooks work at every size', 58, WHITE)
        for i in range(5):
            n = 3+2*i; s = 50; r = 2+i; x = 200+i*(i+5)*36
            shape(x, 190, (r,)+(1,)*(n-r), s, GREEN, smooth(t,30.6+.45*i))
        text(1850, 212, '…', 90, GREEN, smooth(t,33.4), 'math')
        text(960, 625, 'With 11 cards there are 56 shapes', 54, WHITE, smooth(t,34.8))
        for i in range(56):
            x = 285+(i%28)*50; y = 715+(i//28)*56; c = GREEN if i < 11 else ORANGE
            rect(x, y, 38, 38, c, 3, smooth(t,35.4+.02*i,.3), fade(c,.3))
        text(960, 842, '11 are hooks  ·  45 are not', 48, GOLD, smooth(t,37.6))
    board(t, [('Every shape and every shuffle of up to 10 cards.','McNulty, 2026 preprint, by computer'),
              ('Every hook shape, for any number of cards.','McNulty, December 2026 preprint')],
             [('Shapes that are not hooks, from 11 cards on. That is 45 of the 56 shapes for 11 cards.',''),
              ('One proof that covers every shape at every size.','')])
scripts['stanley-19'] = ('Hecke monomial characters on the Kazhdan–Lusztig basis',[
    (0,'Pick a shape and a shuffle. A long calculation\ngives a row of whole numbers, drawn here as bars.'),
    (9,'Haiman predicted three things about the bars.\nHere are three examples where they hold.'),
    (16,'How far can a computer check? The list explodes:\nwith 10 cards there are over 152 million cases.'),
    (24,'Keith McNulty found shortcuts that made it possible.\nEvery case up to 10 cards agrees with the prediction.'),
    (30,'A computer cannot check every size. For hooks,\nMcNulty’s second preprint gives a proof for all of them.'),
    (42,'Solved, in two preprints that are not yet refereed:\neverything up to 10 cards, and hooks of every size.'),
    (51,'Still open: shapes that are not hooks,\nas soon as there are 11 cards or more.'),
], draws19)


# Other-03 -------------------------------------------------------------------------------
CORE = (5,2,1,1,1)
S4 = share4(400)
def graph(x0, y0, w, h, f, n, color, p, a=1, W=5):
    path([(x0+w*i/n, y0-h*f(i)) for i in range(1,n+1)], color, W, a, p)
def draw_o03(t):
    if scene(t,3.2,20):
        s = 96; H = hooks(CORE)
        shape(180, 190, CORE, s, CYAN, smooth(t,3.5))
        for r,row in enumerate(H):
            for c,v in enumerate(row): text(180+(c+.5)*s, 193+(r+.5)*s, v, 54, WHITE, smooth(t,5+.12*(r*2+c)), 'math')
        text(420, 760, 'No number here is a multiple of 4', 48, GREEN, smooth(t,7.4))
        y = para(850, 170, 'Each box counts itself, the boxes to its right and the boxes below it.', 46, GRAY, smooth(t,5.4), 960)
        a = smooth(t,10); text(850, 370, 'Columns with a loop of 4 or 8', 54, GOLD, a, 'bold', align='left')
        for i,mu in enumerate(((4,3,2,1),(8,2),(4,4,1,1),(6,4))):
            b = smooth(t,11+.8*i); text(850, 465+78*i, ' + '.join(map(str,mu)), 54, WHITE, b, 'math', align='left')
            assert character(CORE, mu) == 0
            text(1420, 465+78*i, 'entry = 0', 54, GREEN, smooth(t,11.5+.8*i), 'math')
        text(1180, 805, '30 of its 42 entries are zero', 52, GOLD, smooth(t,16))
    if scene(t,20,31):
        text(960, 75, 'Share of columns with a loop that is a multiple of 4', 54, WHITE)
        x0,y0,w,h = 330,740,1330,540
        line(x0,y0,x0+w,y0,GRAY,4); line(x0,y0,x0,y0-h-20,GRAY,4); line(x0,y0-h,x0+w,y0-h,DIM,3,dash=True)
        text(x0-80,y0-h,'100%',44,GRAY); text(x0-60,y0,'0',44,GRAY)
        graph(x0,y0,w,h,lambda n:S4[n],400,GREEN,smooth(t,21,4),W=6)
        for n in (100,200,400):
            text(x0+w*n/400, y0+48, n, 44, GRAY, 1, 'math'); a = smooth(t,22+n/130)
            dot(x0+w*n/400, y0-h*S4[n], 11, GOLD, a); text(x0+w*n/400-20, y0-h*S4[n]+58, f'{100*S4[n]:.1f}%', 46, GOLD, a, 'math')
        text(995, 850, 'number of cards', 44, GRAY)
    if scene(t,31,42):
        text(960, 80, 'Now the negative entries', 58, WHITE)
        x0,w,y = 260,1400,470
        line(x0,y,x0+w,y,GRAY,5)
        rect(x0+w*.28, y, w*.56, 90, GREEN, 3, smooth(t,32), fade(GREEN,.3)); rect(x0+w*.78, y, w*.44, 90, GOLD, 3, smooth(t,34.6), fade(GOLD,.22))
        for v,s in ((0,'0'),(.5,'50%'),(.56,'56%'),(1,'100%')):
            line(x0+w*v,y-62,x0+w*v,y+62,WHITE,3); text(x0+w*v+(26 if v == .56 else -18 if v == .5 else 0), y+(100 if v != .56 else -100), s, 46, WHITE, 1, 'math')
        text(x0+w*.25, 640, 'always reached for big n', 48, GREEN, smooth(t,32.6)); text(x0+w*.80, 640, 'the best is in here', 48, GOLD, smooth(t,35.2))
        text(960, 775, 'No proof rules out rows that are nearly 100% negative', 50, WHITE, smooth(t,37))
    board(t, [('Zeros: some row is almost all zeros. Its share goes to 100% as the tables grow.','From known results on cores'),
              ('Negatives: some row is about 56% negative in every large table.','Watts, 2026 preprint, checked in Lean')],
             [('The true limit for negatives. It is at least 56% and nobody has a cap below 100%.',''),
              ('Can block rows reach 63.2%? That is Other-04.','')])
scripts['other-03'] = ('How negative, or how zero, can a row be?',[
    (0,'Every shape gives a row in a table of whole numbers.\nPut a number in each box and look for multiples of 4.'),
    (9.5,'If there are none, a known rule gives zero in every column\nwhose loops include a multiple of 4.'),
    (20,'In big tables, almost every column has such a loop,\nand every size has such a shape. So a row can be nearly all zeros.'),
    (31,'Negatives are harder. Simon Watts found rows that are\nabout 56% negative, however large the table gets.'),
    (36.5,'Could a row be 70% negative, or 99%?\nNobody knows.'),
    (42,'Solved: the zeros. The best share goes to 100%.\nFor negatives, 56% is certain in large tables.'),
    (51,'Still open: how far above 56% the negatives can go.'),
], draw_o03)


# Other-04 -------------------------------------------------------------------------------
def draw_o04(t):
    x0,y0,w,h = 250,745,1000,560
    X = lambda v: x0+w*v/2.6
    Y = lambda v: y0-h*v
    if scene(t,3.2,24):
        line(x0,y0,x0+w+30,y0,GRAY,4); line(x0,y0,x0,y0-h-25,GRAY,4)
        G = 16*pi/(25*sqrt(6))
        g = G*smooth(t,6.5,2.4) if t < 14 else G+(1-G)*smooth(t,15,3.5)
        def area(lo,hi,c,a):
            if hi > lo: path([(X(lo),Y(0))]+[(X(lo+(hi-lo)*i/50),Y(exp(-lo-(hi-lo)*i/50))) for i in range(51)]+[(X(hi),Y(0))], None, 0, a, closed=True, fill=fade(c,.35))
        area(0,min(g,G),GREEN,1); area(G,g,GOLD,1)
        path([(X(v/40),Y(exp(-v/40))) for v in range(105)], CYAN, 6, p=smooth(t,3.5,2.2))
        line(X(G),y0+14,X(G),Y(exp(-G)),GREEN,4,smooth(t,8.6)); text(X(G)-20,y0+52,'0.82',46,GREEN,smooth(t,8.6),'math')
        line(X(1),y0+14,X(1),Y(exp(-1)),GOLD,4,smooth(t,18.4),dash=True); text(X(1)+30,y0+52,'1',46,GOLD,smooth(t,18.4),'math')
        text(X(2.1),y0+52,'dial γ',46,GRAY); text(X(1.75),Y(.36),'chance of many ones',42,CYAN,smooth(t,5))
        a = smooth(t,9.4); text(1560, 210, '56.0%', 116, GREEN, a, 'math'); text(1560, 310, 'negative', 48, WHITE, a); text(1560, 370, 'proved, for cousin rows', 44, GREEN, smooth(t,10.4))
        a = smooth(t,19); text(1560, 540, '63.2%', 116, GOLD, a, 'math'); text(1560, 640, 'negative', 48, WHITE, a); text(1560, 700, 'if the dial can reach 1', 44, GOLD, smooth(t,20))
    if scene(t,24,42):
        text(960, 75, 'What the 63.2% needs', 58, WHITE)
        L = [('The rows exist','for every dial setting',GREEN,24.8),('Typical columns','behave as expected',GREEN,26.6),('A compared with B','B  ≈  r² A,  A > 0',ORANGE,29.6),('63.2% follows','if the rest holds',GREEN,27.8)]
        for i,(s,q,c,z) in enumerate(L):
            x = 260+467*i; a = smooth(t,z)
            rect(x, 330, 400, 250, c, 5, a, fade(c,.13), r=22)
            text(x, 262, '✓' if c == GREEN else '?', 80, c, a, 'fallback' if c == GREEN else 'bold')
            text(x, 355, s, 46, WHITE, a, 'bold', maxw=370); text(x, 412, q, 38, GRAY, a, maxw=370)
            if i: line(x-257, 330, x-210, 330, GRAY, 8, a)
        text(960, 560, 'Three links are checked by the Lean proof checker', 50, GREEN, smooth(t,32))
        text(960, 640, 'The third link is the conjecture', 54, ORANGE, smooth(t,33.6), 'bold')
        y = para(210, 740, 'A related link is proved: the cousin rows at 0.82. The paper has a written argument for the rest, but treats it as not established.', 46, WHITE, smooth(t,36), 1500)
    board(t, [('Rows that are about 56.0% negative, from a closely related family at one dial setting.','Watts, 2026 preprint, checked in Lean'),
              ('If the comparison holds as the dial nears 1, then 63.2% follows.','Also checked in Lean')],
             [('The comparison itself, for these block rows, at every dial setting between 0 and 1.',''),
              ('So nobody yet knows whether 63.2% is reached.','')])
scripts['other-04'] = ('Do Watts’ block rows reach 1 − 1/e negative?',[
    (0,'Simon Watts builds rows with a dial, γ. Turn it up\nand more of the row should become negative.'),
    (8.5,'For a closely related family, the dial setting 0.82 is proved.\nThose rows are about 56% negative.'),
    (15,'Turn the dial towards 1, and the share should climb to\n1 − 1/e, which is about 63.2%.'),
    (24,'The argument is a chain. Lean has checked that the rows exist,\nthat typical columns behave, and what follows at the end.'),
    (29.5,'One link is missing. It compares two large numbers,\nA and B, that together decide the sign of each entry.'),
    (42,'Solved: 56% with related rows, and a checked proof\nthat the missing link would give 63.2%.'),
    (51,'Still open: the missing link itself.\nWithout it, 63.2% is only a prediction.'),
], draw_o04)


# Other-07 -------------------------------------------------------------------------------
PICK = {6:best(6),7:best(7)}
def clock(cx, cy, n, s, a=1, chosen=(), show=99, small=False):
    for r in range(n):
        for c in range(n):
            x,y = cx+(c-(n-1)/2)*s, cy+(r-(n-1)/2)*s
            on = (r,c) in chosen[:show]
            rect(x, y, s, s, DIM, 2, a, fade(GOLD,.3) if on else None)
            if on: rect(x, y, s-8, s-8, GOLD, 4, a, r=8)
            text(x, y+2, (r+c)%n+1, s*.52, WHITE if on else GRAY, a, 'math')
def draw_o07(t):
    if scene(t,3.2,17):
        for n,x,z in ((7,500,3.5),(6,1420,9)):
            k = int(max(0,(t-z-1.1)/.5)); s = 82 if n == 7 else 92
            clock(x, 400, n, s, smooth(t,z), PICK[n], k)
            text(x, 75, f'{n} by {n}', 54, CYAN, smooth(t,z))
            a = smooth(t,z+1.4+.5*len(PICK[n]))
            text(x, 770, f'{len(PICK[n])} cells of {n}', 60, GREEN if n == 7 else GOLD, a, 'bold')
        text(1420, 845, '6 is impossible here', 44, GRAY, smooth(t,14))
    if scene(t,17,30):
        text(960, 75, 'How many cells might be missing, in a big square?', 54, WHITE)
        R = [('1978','at most √n',620,'Brouwer and others, Woolbright'),('1982','about (log n)²',380,'Shor, later Hatami and Shor'),('2020','about log n / log log n',210,'Keevash and others'),('2023','one',44,'Montgomery')]
        for i,(yr,s,wd,who) in enumerate(R):
            y = 205+155*i; a = smooth(t,18+1.9*i); c = GREEN if i == 3 else CYAN
            text(170, y, yr, 58, GRAY, a, 'math'); rect(290+wd*.5*a, y, wd*a, 64, c, 3, a, fade(c,.35))
            text(1000, y-24, s, 54, WHITE, a, align='left'); text(1000, y+34, who, 38, GRAY, a, align='left')
        text(960, 840, 'bars not to scale', 38, DIM, smooth(t,19))
    if scene(t,30,42):
        for x,h,c,z,l in ((500,'Even size',GREEN,30.5,('All but one: yes, when n is large.','All of them: not always.','This part is settled for large n.')),(1420,'Odd size',ORANGE,34,('All but one: yes, when n is large.','All of them: Ryser said yes.','One last cell is missing.'))):
            a = smooth(t,z); rect(x, 440, 830, 690, c, 4, a, fade(c,.07), r=26); text(x, 170, h, 72, c, a, 'bold')
            y = 300
            for i,s in enumerate(l): y = para(x-360, y, s, 50, WHITE if i < 2 else c, smooth(t,z+.8+1*i), 720)+48
    board(t, [('Every large enough Latin square lets you choose all but one row, with no repeats.','Montgomery, 2023 preprint'),
              ('For even sizes, one missing cell cannot always be avoided.','Known since Euler')],
             [('Ryser, 1967: in every square of odd size, can you choose a cell in every row?',''),
              ('The sizes that are not “large enough”. The proof does not name a starting size.','')])
scripts['other-07'] = ('Problems in Latin squares',[
    (0,'Choose cells with no row, column or number repeated.\nIn this 7 by 7 square you can use all seven rows.'),
    (9,'In this 6 by 6 square, five is the best possible.\nEven sizes can always have this trouble.'),
    (17,'So can we always choose all but one? For decades,\nproofs left more and more cells out as squares grew.'),
    (24,'In 2023 Richard Montgomery got it down to one missing cell,\nfor every square above some size.'),
    (30,'For large even squares that is the best possible.\nFor odd squares, people expect a perfect choice.'),
    (42,'Solved: all but one cell, in every large square,\nwhether its size is odd or even.'),
    (51,'Still open: the last cell for odd sizes,\nand squares below the unnamed size.'),
], draw_o07)
