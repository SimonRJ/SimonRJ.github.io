import matplotlib as mpl
mpl.use('Agg')
import matplotlib.pyplot as plt
from matplotlib.patches import Rectangle,Circle
mpl.rcParams.update({'pdf.fonttype':42,'mathtext.fontset':'cm','font.size':9})
K,T,O,G,F='#253746','#126963','#ad4d22','#d9ece8','#f8e4d5'
def start(h):
 global a
 fig=plt.figure(figsize=(6.1,h/100*6.1))
 a=fig.add_axes([0,0,1,1],xlim=(0,100),ylim=(0,h));a.axis('off')
def end(name):
 plt.savefig(name+'.pdf',metadata={'CreationDate':None});plt.close()
def text(x,y,s,c=K,z=9): a.text(x,y,s,color=c,fontsize=z,ha='center',va='center')
def arrow(x,y,u,v,c=K,curve=0,style='-|>'):
 a.annotate('',(u,v),(x,y),arrowprops=dict(arrowstyle=style,color=c,lw=.95,shrinkA=0,shrinkB=0,connectionstyle=f'arc3,rad={curve}'))
def box(x,y,w,h,s='',c=K,f='white',z=9):
 a.add_patch(Rectangle((x-w/2,y-h/2),w,h,fc=f,ec=c,lw=.65))
 if s!='':text(x,y,s,c,z)
def diagram(x,y,d,u,moves=()):
 for i,r in enumerate(d):
  for j in range(r):
   b=(i,j) in moves
   box(x+(j-(d[0]-1)/2)*u,y+((len(d)-1)/2-i)*u,u,u,'',K,O if b else T if not i else G)
def row(d,y,u,rev=False):
 p=len(d); w=100/p
 for i,l in enumerate(d):
  x=w*(i+.5);r=l[0]-len(l)
  assert sum(l)==sum(d[0]) and (r-d[0][0]+len(d[0]))%p==(-i if rev else i)%p
  diagram(x,y,l,u)
  text(x,y-7.8,rf'${r}\equiv {r%p}$',T,9)
  if i<p-1:
   v=(i+1)*w
   s=2 if rev else -2
   arrow(v+s,y,v-s,y)
start(33)
diagram(16,18,[5,1,1,1,1],3.6,[(0,3),(0,4)])
diagram(84,17,[3]+[1]*6,3.6,[(5,0),(6,0)])
arrow(31,21,69,21,O);arrow(69,13,31,13,T)
text(50,25,r'$a: 4\mapsto 2\quad(+3\ {\rm mod}\ 5)$',O,11)
text(50,9,r'$a: 2\mapsto 4\quad(-3\ {\rm mod}\ 5)$',T,11)
text(50,17,'2 cells  ·  area 9')
text(16,2,r'$(a,b)=(4,4),\ R=0$',K,10);text(84,2,r'$(a,b)=(2,6),\ R=-4$',K,10)
end('strip')
start(20)
for x,s in zip([10,37,63,90],[r'$(x,i)$',r'$(v,j)$',r'$(u,j)$',r'$(y,k)$']):
 box(x,10,15,6,s,T if x in (10,90) else O,G if x in (10,90) else F,11)
for x,v,s in [(18,29,'F'),(45,55,'j'),(71,82,'F')]:
 arrow(x,10,v,10);text((x+v)/2,14,'$'+s+'$',K,11)
text(50,17.5,'accepted pair');text(50,3,r'residual map   $(x,i)\mapsto(y,k)$',T)
end('ports')
f=[[7,2],[8,1],[6,1,1,1],[3,2,2,1,1],[4,2,1,1,1]]
start(39);row(f,34,1.33);row([[sum(i>=j for i in l) for j in range(1,l[0]+1)] for l in f],10,1.33,True)
for i in range(5): arrow(10+20*i,23,10+20*i,17,O,0,'<->');text(13+20*i,20,'$J$',O,10)
end('mirror')
import ast
with open('anc/grid/examples.txt') as file:
 for p,name in [(5,'five'),(7,'seven')]:
  d=ast.literal_eval(''.join(next(file) for _ in range(p+2)).replace('true','True'))[0]
  start(18);row([l for l,r,i in d],10.8,1.4 if p==5 else 1.18);end(name)
start(27)
for i in range(2):
 for j in range(2):
  box(44+j*9,16-i*8,9,8,str([[4,1],[1,0]][i][j]),K,F if (i,j)==(1,0) else 'white',11)
 text(44+i*9,23, ['00','01'][i],O if i==0 else K)
 text(35,16-i*8,['000','001'][i],O if i else K)
text(15,23,'Source prefix');text(15,12,'00',T,10)
arrow(19,12,30,16);arrow(19,12,30,8,O)
arrow(58,8,68,8,O);text(79,8,r'$0^7\,111\,0\,111\,0^5$',T,11)
text(79,16,r'$00\ \to\ 000\ \to\ \cdots\ \to\ 0^7$',O,11);text(79,23,'Target prefix')
end('fork')
start(18);row([[2,2],[3,1],[1]*4,[4],[2,1,1]],11,2.3);end('fallback')
