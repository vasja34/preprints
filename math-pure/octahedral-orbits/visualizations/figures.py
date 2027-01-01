"""Generate the three vector illustrations. Uses only the Python standard library."""
from html import escape
from pathlib import Path
from itertools import product
import sys

OUT = Path(__file__).resolve().parent
INK,BLUE,PLUM,GREY,MIST,SAND = '#202737','#55369E','#8A365C','#605678','#EAE5FA','#F7E8F2'
def panel(title,desc,w,h):
    return [f'<svg xmlns="http://www.w3.org/2000/svg" width="{w}" height="{h}" viewBox="0 0 {w} {h}" role="img" aria-labelledby="title desc">',
            f'<title id="title">{escape(title)}</title><desc id="desc">{escape(desc)}</desc>',
            '<rect width="100%" height="100%" fill="white"/>']
def label(x,y,t,size=18,c=INK,bold=False,align='middle'):
    return f'<text x="{x}" y="{y}" text-anchor="{align}" fill="{c}" font-family="DejaVu Sans, sans-serif" font-size="{size}" font-weight="{700 if bold else 400}">{escape(str(t))}</text>'
def line(x,y,u,v,color=GREY,width=1,dash='none'):
    return f'<path d="M{x} {y} L{u} {v}" stroke="{color}" stroke-width="{width}" stroke-dasharray="{dash}" fill="none"/>'
def rect(x,y,w,h,c,r=6):
    return f'<rect x="{x}" y="{y}" width="{w}" height="{h}" rx="{r}" fill="{c}"/>'
def circle(x,y,r,col):
    return f'<circle cx="{x}" cy="{y}" r="{r}" fill="{col}"/>'
def witnesses():
    out=panel('Local matches and the global search at 13','Each row misses a different position. The pool of all candidates shrinks from 24 to 4 to 1 to 0.',850,262)
    out+=[label(16,27,'A   Four deletion witnesses',21,BLUE,True,'start'),label(427,27,'B   All possible matches',21,BLUE,True,'start'),line(394,10,394,249,'#C6BCDC',1.6)]
    for i,x in enumerate((114,181,248,315)):
        out.append(label(x,63,'1234'[i],18,GREY,True))
        y=91+43*i
        out.append(label(45,y+7,'1abc'[i],20,INK,True))
        for j,x in enumerate((114,181,248,315)):
            out.append(rect(x-27,y-18,54,36,MIST if i!=j else SAND))
            if i==j:out += [line(x-7,y-7,x+7,y+7,PLUM,3),line(x-7,y+7,x+7,y-7,PLUM,3)]
            else:out.append(circle(x,y,7,BLUE))
    for j,(n,txt) in enumerate(((24,'Fix H'),(4,'Also fix tH'),(1,'Also fix uH'),(0,'Send vH to avH'))):
        y=73+j*49
        out.append(label(427,y+6,txt,18,PLUM if not n else INK,False,'start'))
        if n==0:out.append(line(598,y,759,y,PLUM,2,'6 5'))
        for i in range(n):
            out.append(circle(602+14*(i%12),y-7+14*(i//12) if n>12 else y,5,BLUE))
        out.append(label(811,y+7,n,22,PLUM if n==0 else INK,True))
    return out
def squares():
    out=panel('Squaring modulo 13','Input 4 squares to remainder 3. The targets 5 and 6 are absent. The second half of the inputs repeats these squares.',850,208)
    out += [label(18,26,'Square the inputs',20,BLUE,True,'start'),label(828,26,'13 − x gives the same remainder',17,GREY,False,'end')]
    for row,txt in enumerate(('Input x','Square','Remainder')):
        out.append(label(18,72+49*row,txt,18,INK,False,'start'))
    for j in range(7):
        x=195+j*96
        if j==4:out.append(rect(x-41,44,82,144,MIST))
        for r,v in enumerate((j,j*j,j*j%13)):
            out.append(label(x,72+r*49,v,23,BLUE if j==4 else INK,j==4 or r==2))
    out+=[line(16,134,833,134,'#C6BCDC',1.4),line(548,187,611,187,BLUE,4)]
    return out
def geometry():
    out=panel('What two dot products leave open','Schematic Euclidean section. The in-plane part is fixed. Opposite choices of the last coordinate have equal squares.',850,253)
    out += ['<path d="M20 167 L259 167 L370 85 L131 85 Z" fill="#EAE5FA" stroke="#605678" stroke-width="1.4"/>',
            line(71,151,222,125,BLUE,3),line(222,34,222,216,PLUM,2.8,'7 4'),
            line(71,151,222,34,BLUE,2.3),line(71,151,222,216,BLUE,2.3),
            circle(71,151,4,INK),circle(222,125,5,BLUE),circle(222,34,6,PLUM),circle(222,216,6,PLUM),
            label(246,40,'+s',20,PLUM,True,'start'),label(246,224,'−s',20,PLUM,True,'start'),
            label(234,121,'fixed part',16,INK,False,'start'),label(82,189,'origin',16,GREY),
            label(414,36,'Which signs survive?',21,INK,True,'start'),line(414,50,832,50,'#C6BCDC'),
            label(414,84,'D = 64',20,BLUE,True,'start'),label(523,84,'s = 8 or −8',19,INK,False,'start'),
            label(414,114,'Both choices return to the 24 lines.',18,INK,False,'start'),
            label(414,160,'D = 80',20,PLUM,True,'start'),label(523,160,'(s / 4)² = 5',19,INK,False,'start'),
            label(414,190,'A square root of 5 is required.',18,INK,False,'start'),
            label(414,221,'It exists at 19 and is absent at 173.',18,INK,False,'start')]
    return out
def generate():
    for name,fn in [('witnesses',witnesses),('squares',squares),('geometry',geometry)]:
        yield name,'\n'.join(fn()+['</svg>',''])
if __name__=='__main__':
    for name,svg in generate():
        file=OUT/(name+'.svg')
        if '--write' in sys.argv: file.write_text(svg)
        if file.read_text()!=svg: raise SystemExit('Figure differs: '+name)
        print(name,'checked')
