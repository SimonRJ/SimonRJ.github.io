"""A second perspective on Stanley-10, via the one-box branching rule."""
from film import *

def _shape(lam,x,y,s,color,p=1,skip=(),marks=()):
    left=x-max(lam)*s/2
    top=y-len(lam)*s/2
    k=0
    for i,row in enumerate(lam):
        for j in range(row):
            a=max(0,min(1,p*(sum(lam)+1)-k))
            k+=1
            if (i,j) in skip:continue
            X,Y=left+(j+.5)*s,top+(i+.5)*s
            rect(X,Y,s,s,WHITE,3,a,fade(color,.43))
            if (i,j) in marks:
                rect(X,Y,s-6,s-6,GOLD,5,a,fade(GOLD,.45))
                dot(X,Y,s*.1,GOLD,a)
def _caption_shape(lam,x,y,s,color,t,t0):
    p=smooth(t,t0,1.5)
    _shape(lam,x,y,s,color,p)
    text(x,624,'('+', '.join(map(str,lam))+')',64,color,smooth(t,t0+.8,.65),'math')
def _corner(x,y,s,p,a=1):
    rect(x,y,s-6,s-6,GOLD,5,p*a,fade(GOLD,.45))
    dot(x,y,s*.11,GOLD,p*a)
def draw20(t):
    stair=(3,2,1)
    if t<17:
        if not scene(t,3.2,17):return
        _caption_shape(stair,351,351,126,CYAN,t,3.3)
        _caption_shape((5,1),962,351,90,PURPLE,t,6.65)
        _caption_shape(stair,1570,351,126,CYAN,t,9.25)
        text(960,90,'Six squares in each shape',59,WHITE,smooth(t,4.4,.8))
        text(637,355,'×',93,WHITE,smooth(t,6.2,.6),'math')
        arrow(1240,349,1340,349,GRAY,5,p=smooth(t,8.6,.6))
        text(1570,760,'How many copies?',56,GOLD,smooth(t,10.8,.7))
        x=1570
        rect(x,356,428,428,GOLD,4,smooth(t,11.1,1)*(.73+.22*cos((t-12.1)*pi)),r=16)
        text(642,760,'Kronecker coefficient',60,GOLD,smooth(t,13.2,.6))
        arrow(1000,755,1260,755,GOLD,4,p=smooth(t,13.6,1.2))
    elif t<35:
        if not scene(t,17,35):return
        text(960,85,'Which squares can we remove?',62)
        _shape(stair,480,467,172,CYAN)
        for i in range(3):
            st=17.6+3.05*i
            a=smooth(t,st,.65)
            X,Y=652-i*172,295+i*172
            _corner(X,Y,172,a)
            u=251+i*243
            skip=[(i,2-i)]
            _shape(stair,1310,u,66,CYAN,smooth(t,st+.36,1.22),skip)
            if a:
                j=smooth(t,st+.33,1.18)
                rect(lerp(X,1660,j),lerp(Y,u,j)-85*sin(pi*j),lerp(151,66,j),lerp(151,66,j),GOLD,4,
                     j*(1-smooth(t,27,.6)),fade(GOLD,.25))
            text(1610,u,str(i+1),66,GOLD,smooth(t,27+.54*i,.55),'math')
            arrow(914,u,1076,u,GRAY,3,p=smooth(t,st+.45,.64))
        a=smooth(t,30,1)
        line(569,212,736,377,RED,10,p=a)
        line(569,377,736,212,RED,10,p=smooth(t,30.5,.7))
        line(1514,250,1709,250,RED,7,p=a)
        text(480,804,'3 corners, 2 count',60,GOLD,smooth(t,31.55,.62))
    elif t<51.6:
        if not scene(t,35,51.6):return
        text(960,86,'Keep the middle shape fixed',60)
        _shape((5,1),960,244,70,PURPLE)
        line(180,378,1740,378,DIM,3,p=smooth(t,35.3,.94))
        for i,(sh,col,st) in enumerate([((3,2,1),CYAN,35.5),((4,2),MINT,39.7),((3,3),ORANGE,44)]):
            x=400+560*i
            _shape(sh,x,566,90,col,smooth(t,st,1.12))
            corners=[(j,a-1) for j,a in enumerate(sh) if j==len(sh)-1 or a>sh[j+1]]
            for k,(j,l) in enumerate(corners):
                X=x+(l+.5-sh[0]/2)*90
                Y=566+(j+.5-len(sh)/2)*90
                _corner(X,Y,90,smooth(t,st+1+.38*k,.45))
                if k==0:
                    for sign in [-1,1]:
                        line(X-40,Y+sign*40,X+40,Y-sign*40,RED,7,p=smooth(t,st+2.3,.55))
            text(x,791,f'{len(corners)} − 1 = {len(corners)-1}',64,col,smooth(t,st+2.75,.68),'math')
    else:
        if not scene(t,51.6,60):return
        end(20,'What do Kronecker coefficients count?')
        for i,(sh,c) in enumerate([((3,2,1),CYAN),((4,2),PURPLE),((3,3),MINT)]):
            _shape(sh,494+460*i,495,79,c,smooth(t,52.3+i*.8,1.18))
        text(960,770,'A counting rule for every triple?',64,GOLD,smooth(t,55.2,.85))
        line(602,840,1318,840,GOLD,3,p=smooth(t,56.4,1.55))

scripts={20:('What do Kronecker coefficients count?',[
    (0,'Build a staircase with six squares.\nThe rows have lengths 3, 2 and 1.'),
    (6.25,'Each shape stands for a symmetry pattern.\nCombine the staircase with the purple shape.'),
    (11.2,'How many copies of the staircase occur in\nthe product? That number is a Kronecker coefficient.'),
    (17,'Here we can count corners. Remove a square\nand keep the rows left aligned, longest first.'),
    (23.5,'The shapes on the right show every way to do it.\nThere are three choices.'),
    (29.5,'For this product the rule skips the highest\nremovable corner. Two choices remain.'),
    (35,'Put (5, 1) between copies of any six-box shape.\nCount its removable corners and take away one.'),
    (41,'The shape (4, 2) gives one copy.\nThe rectangle has just one corner, so it gives zero.'),
    (48,'This trick works because the middle shape\nhas only one square below the first row.'),
    (53.6,'Can we find objects to count directly,\nwhatever three shapes of equal size we choose?')
],draw20)}

