"""Deterministic social preview artwork for each catalogue entry."""
from PIL import Image,ImageDraw,ImageFont
from pathlib import Path
import hashlib
LOGO=Path(__file__).with_name('logo.png')  # assets/logo.svg drawn 1056 pixels wide
def cards(root,problems):
    folder=root/'assets/share'
    folder.mkdir(exist_ok=True)
    for p in problems+[dict(id='Library',title='Combinatorics Library',topic='Problems, papers and formal proofs')]:
        file=folder/(p['id'].lower()+'.png')
        seed=hashlib.sha256(p['id'].encode()).digest()
        im=Image.new('RGB',(1200,630),'#f8f8ef')
        d=ImageDraw.Draw(im)
        ink='#162d3c'
        teal='#09695b'
        def font(n,serif=False):
            return ImageFont.truetype('DejaVuSerif.ttf' if serif else 'DejaVuSans-Bold.ttf',n)
        d.rectangle((0,0,19,630),fill=teal)
        logo=Image.open(LOGO)
        if p['id']=='Library':  # the site's own card: the logo and nothing else above the line
            im.paste(logo,(72,175),logo)
            d.line((72,521,1128,521),fill='#a5bcb5',width=2)
            d.text((72,550),p['topic'],font=font(24),fill=teal)
            im.quantize(48).save(file,optimize=True)
            continue
        logo=logo.resize((326,60),Image.LANCZOS)
        im.paste(logo,(72,44),logo)
        d.text((72,140),p['id'],font=font(36),fill=ink)
        for size in range(60,21,-2):
            f=font(size,True)
            lines=['']
            for word in p['title'].split():
                line=(lines[-1]+' '+word).strip()
                if d.textlength(line,font=f)>766:lines.append(word)
                else:lines[-1]=line
            if len(lines)*(size+13)<294 and all(d.textlength(l,font=f)<780 for l in lines):break
        for i,line in enumerate(lines):d.text((70,211+i*(size+13)),line,font=f,fill=ink)
        d.line((72,521,1128,521),fill='#a5bcb5',width=2)
        d.text((72,550),p['topic'],font=font(24),fill=teal)
        for i in range(7):
            for j in range(7):
                x,y=875+j*37,151+i*37
                d.rounded_rectangle((x,y,x+30,y+30),5,fill=[teal,ink,'#acd7c5','#ddae60'][(seed[i]>>j&1)+2*(i+j>=7)])
        im.quantize(48).save(file,optimize=True)
