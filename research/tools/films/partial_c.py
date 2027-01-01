"""Partly solved films: Other-08, Other-09, Other-10, Other-11 and Other-14."""
from film import *
from partial import board, shape, pill, para, pulse
from partial_check import STRIPS, two_per_row
scripts = {}


# Other-08 -------------------------------------------------------------------------------
SPEED = [(0,WHITE),(1,CYAN),(2,ORANGE),(3,MINT),(4,PURPLE)]
def draw_o08(t):
    if scene(t,3.2,14):
        cx,cy,R = 560,450,320
        u = .2*smooth(t,4.2,6)          # one fifth of a lap for the slowest, so all five are evenly spread
        circle(cx,cy,R,DIM,5)
        for d in (-1,1):
            z = d*tau/5; line(cx+(R-30)*sin(z),cy-(R-30)*cos(z),cx+(R+30)*sin(z),cy-(R+30)*cos(z),GOLD,5,smooth(t,3.7))
        arc(cx,cy,R,-pi/2-tau/5,-pi/2+tau/5,GOLD,9,smooth(t,3.7))
        for v,c in SPEED: z = u*v*tau; dot(cx+R*sin(z),cy-R*cos(z),25,c,1,BG,4)
        text(1420, 180, 'Five runners', 64, WHITE, 1, 'bold')
        para(1090, 290, 'Stand on the white runner and watch the others leave.', 48, GRAY, smooth(t,4), 700)
        para(1090, 470, 'Lonely: nobody within a fifth of a lap.', 48, GOLD, smooth(t,6), 700)
        text(1420, 680, 'gap  =  1/5', 80, GREEN, smooth(t,10.4), 'math')
    if scene(t,14,28):
        text(960, 80, 'The trap for a counterexample', 58, WHITE)
        a = smooth(t,14.6); text(480, 190, 'Multiply all the speeds', 50, CYAN, a, 'bold')
        rect(480, 420, 640, 300, CYAN, 4, a, fade(CYAN,.08), r=22); para(200, 345, 'If any speeds break the rule, then some speeds with a limited product break it too.', 46, WHITE, smooth(t,15.4), 580)
        a = smooth(t,18.4); text(1440, 190, 'Test primes by computer', 50, ORANGE, a, 'bold')
        rect(1440, 420, 640, 300, ORANGE, 4, a, fade(ORANGE,.08), r=22); para(1160, 345, 'Each prime that passes a check has to divide that same product.', 46, WHITE, smooth(t,19.2), 580)
        PR = (101,103,107,109,113,127,131,137)
        for i,p in enumerate(PR): pill(330+i*180, 660, '×'+str(p) if i else str(p), 46, ORANGE, smooth(t,21+.3*i))
        text(960, 780, 'Enough primes, and the product must be too big. Contradiction!', 52, GREEN, smooth(t,24.4))
        text(960, 850, 'example primes', 36, DIM, smooth(t,21.4))
    if scene(t,28,42):
        text(960, 80, 'Which numbers of runners are done?', 58, WHITE)
        for i in range(24):
            n = i+2; x = 235+(i%8)*207; y = 230+(i//8)*165
            c = GREEN if n <= 15 else GOLD if n <= 17 else DIM
            a = smooth(t,28.5+.16*i if n <= 15 else 33+.3*(n-16),.4)
            rect(x, y, 170, 125, c, 4, a, fade(c,.2 if n <= 17 else .05), r=16); text(x, y, n if i < 23 else '…', 66, WHITE if n <= 17 else GRAY, a, 'math')
        text(960, 700, '2 to 15: proved, the larger ones with a computer', 50, GREEN, smooth(t,31.6))
        text(960, 775, '16 and 17: reported in 2026, not yet refereed', 50, GOLD, smooth(t,34.4))
        text(960, 850, '18 and up: open', 50, GRAY, smooth(t,37))
    board(t, [('Up to 15 runners. The last two cases are in a 2026 preprint.','Many authors, latest Allikvere'),
              ('Any large number of runners, if the speeds are whole numbers up to a little over twice that number.','December 2026 preprints')],
             [('Any number of runners at any speeds.',''),
              ('The new reports for 16 and 17 runners need checking. 18 is open.','')])
scripts['other-08'] = ('The lonely runner conjecture',[
    (0,'Five runners start together at different steady speeds.\nWill each one get a fifth of a lap to herself at some time?'),
    (8.5,'Here the white runner does. But we need this\nfor every choice of speeds.'),
    (14,'Proofs for small groups set a trap. A counterexample would\nneed speeds whose product is not too big.'),
    (20.5,'A computer then shows that many primes divide that product.\nWith enough primes, it becomes too big after all.'),
    (28,'Case by case, this now reaches 15 runners.\nEach extra runner makes the computer search much longer.'),
    (42,'Solved: small groups, and very large groups\nwhen the speeds stay in a narrow range.'),
    (51,'Still open: the conjecture for every group,\nwhatever their speeds.'),
], draw_o08)


# Other-09 -------------------------------------------------------------------------------
C9 = {'1':CYAN,'2':GOLD,'3':PURPLE}
def draw_o09(t):
    if scene(t,3.2,20):
        text(960, 80, 'Build the word for three from the word for two', 56, WHITE)
        for i,ch in enumerate('121'): text(860+100*i, 200, ch, 96, C9[ch], smooth(t,3.7+.2*i), 'math')
        for g,(w,x) in enumerate((('12',560),('21',1360))):
            a = smooth(t,5.6+.7*g); arrow(910+100*g, 260, x, 330, DIM, 4, a)
            for i,ch in enumerate(w+'3'+w):
                b = smooth(t,6+.7*g if ch != '3' else 7.6+.5*g); text(x+(i-2)*90, 400, ch, 88, C9[ch], b, 'math')
        p = smooth(t,10,1.6)
        for g,w in enumerate(('12312','21321')):
            for i,ch in enumerate(w):
                x = 960+(i-4)*110 if not g else 960+i*110
                x += (-260 if not g else 260)*(1-p)
                if g and i == 0 and p >= 1: continue
                text(x, 580, ch, 104, C9[ch], smooth(t,9.4), 'math')
        a = smooth(t,12); text(960, 700, '9 symbols, all six orders', 54, GREEN, a)
        text(960, 800, 'Lengths:  1,  3,  9,  33,  153,  873,  5913', 58, WHITE, smooth(t,14.6), 'math')
    if scene(t,20,32):
        text(960, 80, 'Six symbols', 60, WHITE)
        for x,v,s,c,z in ((420,'873','the recipe',GRAY,20.6),(960,'872','Houston, 2014',GOLD,22.4),(1500,'872','no shorter word',GREEN,26)):
            a = smooth(t,z); rect(x, 350, 430, 330, c, 5, a, fade(c,.1), r=26); text(x, 320, v, 150, WHITE, a, 'math'); text(x, 455, s, 46, c, a)
        line(300, 330, 540, 330, RED, 8, p=smooth(t,23.4))
        text(960, 640, 'One symbol saved', 58, GOLD, smooth(t,23.8), 'bold')
        text(960, 740, 'Halfar’s proof that 871 is too short was checked in Lean', 50, GREEN, smooth(t,27.4))
    if scene(t,32,42):
        text(960, 80, 'Seven symbols', 60, WHITE)
        for i in range(6):
            x = 335+250*i; a = smooth(t,33+.35*i)
            rect(x, 390, 215, 170, GOLD, 4, a, fade(GOLD,.12), r=18); text(x, 390, f'{5900+i:,}', 66, WHITE, a, 'math')
        arrow(200, 590, 320, 500, RED, 5, smooth(t,35.4)); text(400, 640, 'shorter than this is impossible', 44, RED, smooth(t,35.4))
        arrow(1700, 590, 1600, 500, GREEN, 5, smooth(t,36.4)); text(1560, 640, 'a word this long exists', 44, GREEN, smooth(t,36.4))
        text(960, 780, 'One of these six numbers is the answer', 56, GOLD, smooth(t,38))
    board(t, [('The shortest lengths for one to six symbols: 1, 3, 9, 33, 153 and 872.','872: Houston and Halfar'),
              ('For seven symbols, the answer lies between 5,900 and 5,905.','Superpermutation Almanac, December 2026')],
             [('The exact length for seven symbols.',''),
              ('The shortest length for eight or more, and a rule that gives it for any number.','')])
scripts['other-09'] = ('Shortest superpermutations',[
    (0,'A superpermutation contains every order of its symbols.\nThis recipe turns the word for two into a word for three.'),
    (9.5,'Slide the two parts together until they overlap.\nThe result is as short as possible, with nine symbols.'),
    (14.5,'The recipe is perfect up to five symbols.\nPeople guessed that it always would be.'),
    (20,'Then in 2014 Robin Houston found a word for six symbols\nthat is one shorter: 872 instead of 873.'),
    (26,'Now we also know that 872 cannot be beaten.\nSix symbols are finished.'),
    (32,'For seven symbols, only six lengths are left.\nThe best word so far has 5,905 symbols.'),
    (42,'Solved: every size up to six symbols,\nand seven is down to six possible lengths.'),
    (51,'Still open: seven symbols exactly,\nand any general rule for larger sizes.'),
], draw_o09)


# Other-10 -------------------------------------------------------------------------------
def draw_o10(t):
    if scene(t,3.2,15):
        text(960, 80, 'Ways to fold a strip into one stack', 58, WHITE)
        for i in range(12):
            r,c = i%6,i//6; x = 200+c*880; y = 190+100*r; a = smooth(t,3.7+.42*i)
            for k in range(i+1): rect(x+k*32, y, 28, 46, CYAN, 2, a, fade((CYAN,GOLD,PURPLE,MINT)[k%4],.3))
            text(x+790 if c else x+500, y, f'{STRIPS[i]:,}', 58, WHITE, a, 'math', align='right')
        text(960, 830, 'A computer can go on listing. There is no known formula.', 50, GOLD, smooth(t,10))
    if scene(t,15,31):
        text(960, 70, 'Each count divided by the one before', 56, WHITE)
        x0,y0 = 250,740; Y = lambda v: y0-(v-2)*330
        line(x0,y0,1720,y0,GRAY,4); line(x0,y0,x0,150,GRAY,4)
        for v in (2,2.5,3,3.5): text(x0-60,Y(v),v,42,GRAY,1,'math'); line(x0,Y(v),1720,Y(v),DIM,1.5,.6)
        pts = [(x0+90+i*130, Y(b/a)) for i,(a,b) in enumerate(zip(STRIPS,STRIPS[1:]))]
        path(pts, CYAN, 5, p=smooth(t,16,6))
        for i,(x,y) in enumerate(pts):
            a = smooth(t,16+i*.58,.3); dot(x,y,12,GOLD,a); text(x, y+(-44 if i%2 or not i else 46), f'{STRIPS[i+1]/STRIPS[i]:.2f}', 42, WHITE, a, 'math'); text(x, y0+45, i+2, 42, GRAY, 1, 'math')
        text(985, 848, 'number of stamps', 42, GRAY)
    if scene(t,31,42):
        text(960, 80, 'Square maps', 58, WHITE)
        for i,(n,v) in enumerate(((1,'1'),(2,'8'),(3,'1,368'),(4,'300,608'))):
            x = 290+447*i; a = smooth(t,31.5+.7*i); s = 230/n
            for r in range(n):
                for c in range(n): rect(x+(c-(n-1)/2)*s, 330+(r-(n-1)/2)*s, s, s, CYAN, 3, a, fade((CYAN,GOLD,PURPLE,MINT)[(r+c)%4],.22))
            text(x, 540, v, 80, WHITE, a, 'math')
        text(960, 690, 'Many small maps are counted, one by one', 52, GREEN, smooth(t,35.4))
        text(960, 780, 'No formula predicts the next one', 52, ORANGE, smooth(t,37.4))
    board(t, [('Exact counts for many strips and small maps, by clever search.','Lunnon 1971, and later tables'),
              ('Strip counts have one steady long-term growth rate, somewhere between 2.9 and 4 per stamp.','Explained by Legendre, 2013')],
             [('The exact value of that growth rate, and whether the step-by-step ratios settle down to it.',''),
              ('A formula for strips or for maps of any size.','')])
scripts['other-10'] = ('Map and stamp folding',[
    (0,'Fold a strip of numbered stamps into one stack.\nFor 12 stamps there are 146,376 different stacks.'),
    (9.5,'These counts come from careful searching.\nEach new stamp takes far more work.'),
    (15,'Divide each count by the one before it.\nThe answers wobble up and down, near 3.'),
    (23,'In the long run there is a steady growth rate per stamp.\nThat is proved. Its exact value is not known.'),
    (31,'Maps fold in two directions, which is harder still.\nThe 4 by 4 map already has 300,608 stacks.'),
    (42,'Solved: many exact counts,\nand the fact that strips have a growth rate.'),
    (51,'Still open: the exact rate, whether the wobble dies out,\nand any formula for the counts.'),
], draw_o10)


# Other-11 -------------------------------------------------------------------------------
TEN = two_per_row(10)
def draw_o11(t):
    if scene(t,3.2,16):
        s = 78; x0,y0 = 200,100
        for r in range(10):
            for c in range(10): dot(x0+c*s, y0+r*s, 5, DIM)
        for i,(r,c) in enumerate(TEN): dot(x0+c*s, y0+r*s, 23*smooth(t,3.8+.2*i,.35), CYAN)
        n = len(TEN)*(len(TEN)-1)//2; k = int(n*linear(t,8.6,5)); q = 0
        for i in range(len(TEN)):
            for j in range(i):
                if q < k: (r,c),(u,v) = TEN[i],TEN[j]; line(x0+c*s,y0+r*s,x0+v*s,y0+u*s,GOLD,1.6,.4)
                q += 1
        text(1440, 190, '10 by 10 grid', 60, WHITE, 1, 'bold'); text(1440, 300, '2 in every row', 52, CYAN, smooth(t,7.6)); text(1440, 400, '20 points', 84, GREEN, smooth(t,8), 'bold')
        text(1440, 560, f'{k} of {n} pairs checked', 50, GOLD, smooth(t,8.6)); text(1440, 660, 'no third point on any line', 50, GREEN, smooth(t,13.6))
    if scene(t,16,28):
        text(960, 75, 'Grid sizes where 2 per row is known to work', 56, WHITE)
        for n in range(2,101):
            i = n-2; x = 170+(i%17)*99; y = 180+(i//17)*92; ok = n <= 90 or n in (92,94,96,98,100)
            c = GREEN if ok else ORANGE
            a = smooth(t,16.6+.05*i,.3); rect(x, y, 84, 74, c, 3, a, fade(c,.25 if ok else .05), r=10); text(x, y, n, 40, WHITE if ok else GRAY, a, 'math')
        text(960, 790, 'Every size to 90, then 92, 94, 96, 98 and 100', 54, GREEN, smooth(t,21.6))
        text(960, 860, 'found by computer, one grid at a time', 42, GRAY, smooth(t,22.6))
    if scene(t,28,42):
        text(960, 80, 'Very large grids: points for each row', 58, WHITE)
        x0,w,y = 260,1400,420; X = lambda v: x0+w*v/2
        line(x0,y,x0+w,y,GRAY,5)
        a = smooth(t,29); rect((x0+X(1.505))/2, y, X(1.505)-x0, 100, GREEN, 3, a, fade(GREEN,.3)); a = smooth(t,33); rect((X(1.505)+X(2))/2, y, X(2)-X(1.505), 100, GOLD, 3, a, fade(GOLD,.22))
        for v,s in ((0,'0'),(1,'1'),(1.505,'1.505'),(2,'2')): line(X(v),y-70,X(v),y+70,WHITE,3); text(X(v),y+115,s,50,WHITE,1,'math')
        text(X(.75), 250, 'always possible', 50, GREEN, smooth(t,29.6)); text(X(1.75), 250, 'nobody knows', 50, GOLD, smooth(t,33.6))
        text(X(2)+20, 640, 'impossible to pass', 44, RED, smooth(t,31.4), maxw=420)
        text(960, 780, 'Do large grids really allow 2 per row? Some doubt it.', 52, WHITE, smooth(t,36))
    board(t, [('Twice the side length works for every grid from 2 to 90, and for 92, 94, 96, 98 and 100.','Flammenkamp’s database, December 2026'),
              ('In very large grids you can place about 1.505 points for each row.','Prellberg, December 2026 preprint')],
             [('Does every grid allow two points in each row? 91, 93 and 95 are the first gaps.',''),
              ('If it fails at some size, how many points fit in large grids?','')])
scripts['other-11'] = ('The no-three-in-line problem',[
    (0,'Place points on a grid with no three in a straight line.\nTwo per row is the limit. Here a 10 by 10 grid reaches it.'),
    (8.5,'There are 190 pairs of points.\nNo line through a pair hits a third point.'),
    (16,'Computers have found such patterns for many sizes.\nEach green number is a solved grid.'),
    (28,'What about huge grids? A computer-assisted preprint shows\nthat about one and a half points per row always fit.'),
    (33.5,'Two per row is the ceiling.\nThe truth for large grids lies somewhere in the gold part.'),
    (42,'Solved: every grid up to 90, a few beyond that,\nand a guaranteed amount for very large grids.'),
    (51,'Still open: whether two per row works for every size.\nThe first size without a known answer is 91.'),
], draw_o11)


# Other-14 -------------------------------------------------------------------------------
FAM = ['','c','ab','bc','abc']
def sets(x, y, s, a, hot=None, size=58):
    t = '∅' if not s else '{ '+', '.join(s)+' }'
    text(x, y, t, size, WHITE if hot is None else GREEN if hot in s else DIM, a, 'math')
def draw_o14(t):
    if scene(t,3.2,16):
        text(960, 80, 'Join any two sets and you stay in the family', 56, WHITE)
        for i,s in enumerate(FAM): sets(300+330*i, 230, s, smooth(t,3.7+.4*i), 'b' if t > 10.6 else None, 66)
        for i,(p,q,r) in enumerate((('c','ab','abc'),('ab','bc','abc'))):
            text(960, 390+95*i, '  '.join(('{ '+', '.join(p)+' }','∪','{ '+', '.join(q)+' }','=','{ '+', '.join(r)+' }')), 60, CYAN, smooth(t,6.4+1.2*i), 'math')
        for i,(ch,k) in enumerate((('a',2),('b',3),('c',3))):
            x = 420+540*i; a = smooth(t,10+.6*i); text(x, 660, f'{ch} is in {k} of 5', 60, GREEN if k > 2 else GRAY, a)
        text(960, 800, 'b and c are each in more than half', 54, GOLD, smooth(t,12.6))
    if scene(t,16,42):
        text(960, 75, 'Some element is always in at least this share', 56, WHITE)
        x0,w = 560,1160
        for v,s in ((0,'0'),(.25,'25%'),(.5,'50%')): text(x0+w*v*2, 800, s, 46, GRAY, 1, 'math')
        line(x0+w, 150, x0+w, 750, GOLD, 5, dash=True); text(x0+w, 850, 'the goal', 44, GOLD)
        for i,(yr,who,v,s,z) in enumerate((('2022','Gilmer',.01,'1%',17),('2022','Alweiss, Huang, Sellke',.381966,'38.2%',22.5),('2026','Lean proof',.4002,'40.02%',28.5),('2026','Shao and Zhou',.4042,'40.42%',31))):
            y = 205+148*i; a = smooth(t,z); g = smooth(t,z+.3,1.3); L = w*2*v*g
            text(500, y-22, who, 44, WHITE, a, align='right', maxw=460); text(500, y+30, yr, 38, GRAY, a, align='right')
            c = GREEN if i < 2 else CYAN
            rect(x0+L/2, y, max(L,3), 84, c, 3, a, fade(c,.35)); text(x0+max(L,3)+(26 if v < .1 else -190), y, s, 54, WHITE, smooth(t,z+1.3), 'math', align='left')
        a = smooth(t,35.5); rect(x0+w*(.8084+1)/2, 445, w*(1-.8084), 590, None, 0, a, fade(RED,.13)); text(x0+w*.904, 120, 'gap', 46, RED, a, 'bold')
    board(t, [('Some element is always in at least 38.2% of the sets. Newer preprints reach just over 40.4%.','Alweiss, Huang and Sellke 2024; Shao and Zhou'),
              ('The full 50% for families with at most 78 sets.','December 2026 preprint, checked in Lean')],
             [('The full half for every family. About ten points of percentage are missing.',''),
              ('The first method cannot pass 38.2% alone, so new ideas are needed.','')])
scripts['other-14'] = ('Frankl’s union-closed sets conjecture',[
    (0,'In this family, joining two sets always gives\na set that is already there.'),
    (9.5,'Count how often each letter appears. Frankl’s conjecture:\nsome letter is always in at least half the sets.'),
    (16,'For over forty years nobody could prove even 1% for all families.\nThen in 2022 Justin Gilmer did, by counting information.'),
    (22.5,'Within weeks his idea was pushed to 38.2%.\nThat proof is published and refereed.'),
    (28.5,'In 2026, newer preprints passed 40%\nwith the help of computers.'),
    (35.5,'The last stretch to 50% is still missing.'),
    (42,'Solved: a fixed share for every family,\nand the full half for small families.'),
    (51,'Still open: the full half for every family,\nwhich is what Frankl asked for.'),
], draw_o14)
