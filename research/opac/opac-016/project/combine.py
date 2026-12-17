"""Join Part XVI and companions. Run with PyMuPDF and DejaVu fonts."""
from pathlib import Path
import os
import fitz
os.chdir(Path(__file__).resolve().parent)
fontroot=Path(os.environ.get("OPAC_FONTS", "/usr/share/fonts/truetype/dejavu"))
note=[
    ("Overview", "The claim, coefficient model and earlier results", "A"),
    ("Core", "From central comparisons to every cycle type", "B"),
    ("Central", "Closing the three central estimates", "C"),
    ("dense/Dense", "Normal approximation for large multiplicities", "D"),
    ("sparse/Sparse", "Fourier estimates for sparse blocks", "E"),
    ("joint/Far", "Frequency bounds away from the origin", "F"),
    ("joint/Moments", "Eight moments of products of raw rows", "G"),
    ("mid/Midpoint", "A midpoint inequality for raw products", "H"),
    ("mid/Quantile", "A finite proof for integer weights", "I"),
    ("mult/Several", "Products of odd blocks and the five-cycle factor", "J"),
    ("Formal", "The Lean proof and its remaining hypotheses", "K"),
]
out=fitz.open()
out.new_page(width=595.276, height=841.89)
places=[]
toc=[[1,"Guide to Part XVI",1]]
labels=[dict(startpage=0,prefix='Guide',style='',firstpagenum=1)]
for name,h,prefix in note:
    with fitz.open(name+".pdf") as doc:
        start=len(out)
        out.insert_pdf(doc)
        places.append((start,len(out)))
        labels.append(dict(startpage=start,prefix=prefix+'-',style='D',firstpagenum=1))
        toc.append([1,h,start+1])
        if name=="Core":
            for local,desc in [(2,"Splitting the first difference"),(4,"A slow decrease in the tail"),
                (5,"A one-variable moment test"),(6,"The rational certificate"),(7,"Reattaching the other lengths")]:
                toc.append([2,desc,start+local])
        if name=="Formal":
            for local,desc in [(2,"Binary necklaces"),(3,"Multiplication rule"),(4,"Certificates in Lean"),(5,"What remains")]:
                toc.append([2,desc,start+local])
out.set_toc(toc)
out.set_page_labels(labels)
out.set_metadata(dict(title="OPAC-016 | A candidate proof for every partition",subject="Private research notes for Simon Watts, Part XVI. Candidate argument, partial formalisation."))
def rgb(s):return tuple(int(s[i:i+2],16)/255 for i in [0,2,4])
ink=rgb("152F39"); dark=rgb("164753"); accent=rgb("086B5F"); gray=rgb("46606A")
line=rgb("CDDCDA");light=rgb("EDF5F1")
p=out[0]
fonts={}
for font,filename in [('DS','DejaVuSans'),('DB','DejaVuSans-Bold'),('SB','DejaVuSerif-Bold')]:
    path=str(fontroot/(filename+'.ttf'))
    p.insert_font(fontname=font,fontfile=path)
    fonts[font]=fitz.Font(fontfile=path)
def put(x,y,t,size=10,font='DS',color=ink,right=False,mx=547):
    length=fonts[font].text_length(t,fontsize=size)
    if right:x-=length
    assert x+length<=mx+0.2,(t,length)
    p.insert_text((x,y),t,fontsize=size,fontname=font,color=color)
def rule(y):p.draw_line((48,y),(547,y),color=line,width=.65)
def link(y,h,ndx,x1=48,x2=547):
    p.insert_link(dict(kind=fitz.LINK_GOTO,from_=fitz.Rect(x1,y,x2,y+h),page=ndx,to=fitz.Point(0,0)) | {'from':fitz.Rect(x1,y,x2,y+h)})
put(48,46,'OPAC-016     /     PART XVI',10,'DB',accent)
put(547,46,'17 December 2026',9.5,'DS',gray,True)
rule(58)
put(48,103,'Unimodality of hook multiplicities',23.8,'SB',dark)
put(48,134,'Fix a cycle type. Count permutations with descent set exactly {1, …, k}.',11.2)
put(48,152,'Must the counts rise and then fall as k increases, allowing ties?',11.2)
p.draw_rect(fitz.Rect(48,175,547,261),color=None,fill=light)
put(62,197,'Proposed answer for every partition',11,'DB',accent)
put(62,218,'The argument gives an affirmative answer, subject to review of the written',10.45)
put(62,234,'proofs and computer calculations. Lean checks the final implication with',10.45)
put(62,250,'explicit hypotheses. The unconditional theorem is still outstanding in Lean.',10.45)
put(48,296,'The main step',14,'SB',dark)
put(48,320,'A normal approximation controls the middle of a product of rows. In each tail,',10.6)
put(48,337,'a second rise would force a pattern of probabilities incompatible with a midpoint',10.6)
put(48,354,'inequality and eight moment bounds. This avoids the search bound in Part XV.',10.6)
put(48,395,'Guide to the notes',14,'SB',dark)
put(547,394,'PDF PAGES',8.5,'DB',gray,True)
rule(407)
for i,((name,title,pre),(a,b)) in enumerate(zip(note,places)):
    y=427+26*i
    put(49,y,pre,10,'DB',accent)
    put(81,y,title,10.4,'DS',ink)
    put(547,y,f'{a+1}–{b}',10,'DB',accent,True)
    rule(y+8)
    link(y-17,24,a)
put(48,727,'Select a row to open the note. Each note has its own printed page numbers.',9.45,'DS',gray)
put(48,744,'Parts I–XV and the reproducible calculations are in the companion archive.',9.45,'DS',gray)
rule(777)
put(48,798,'Private research for Simon Watts',9.3,'DB',dark)
put(547,798,'AI-assisted working notes',9.3,'DS',gray,True)
out.subset_fonts()
target='OPAC016-Candidate-v16.pdf'
out.save(target,garbage=4,deflate=True)
out.close()
with fitz.open(target) as d:
    assert [v["page"] for v in d[0].get_links()]==[a for a,b in places]
    print(target,len(d),len(d.get_toc()),"bookmarks")
    for i in [0,1,4,11,len(d)-1]:
        print(i+1,d[i].get_label(),len(d[i].get_text()))
