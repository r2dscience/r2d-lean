"""Optional figures. Run after addendum212.py. Requires numpy, scipy and reportlab.
The PDFs can be placed at full text width. The font is DejaVu Sans.
"""
from pathlib import Path
import csv
import numpy as np
from scipy.integrate import cumulative_simpson
from reportlab.pdfgen.canvas import Canvas
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
from reportlab.lib.colors import HexColor
import addendum212 as a
here=Path(__file__).resolve().parent
base=Path('/usr/share/fonts/truetype/dejavu')
for name,font in [('R','DejaVuSans.ttf'),('B','DejaVuSans-Bold.ttf')]:
    pdfmetrics.registerFont(TTFont(name,str(base/font)))
def start(name,h):
    global c,H
    H=h
    c=Canvas(str(here/name),pagesize=(480,h),invariant=1)
    c.setTitle('Mercury Between Perihelia')
    c.setAuthor('Josh E. Baker')
def label(x,y,s,color='#142F3A',fs=8.2,font='R',align='l'):
    c.setFillColor(HexColor(color));c.setFont(font,fs)
    {'l':c.drawString,'c':c.drawCentredString,'r':c.drawRightString}[align](x,H-y,s)
def line(x,y,X,Y,clr,wd=.6):
    c.setStrokeColor(HexColor(clr));c.setLineWidth(wd);c.line(x,H-y,X,H-Y)
def pt(x,y,color,r=2):
    c.setFillColor(HexColor(color));c.circle(x,H-y,r,fill=1,stroke=0)
ink='#152F39';teal='#00685F';rust='#AC4828';grey='#45606D';light='#C7D9DA'
start('angles212.pdf',142)
label(0,10,'Angular change per unit λ',ink,9.3,'B')
label(145,10,'milliarcseconds',grey,8.6)
for i,(name,clr) in enumerate([('Same radial mark',teal),('Same time',rust)]):
    x0=276+i*120
    line(x0,7,x0+16,7,clr,1.9)
    label(x0+20,10,name,clr,8.1,'B')
t=np.linspace(0,np.pi,901)
e,x,L,d=map(float,(a.e,a.x,a.L,a.d))
q=e*np.cos(t)
w=L*d/((1+q)**2*(1-2*x*(1+q)))
U=cumulative_simpson(x*w*(q-q**3),x=t,initial=0)
f=x*(e*(1-e**2)*np.sin(t)+e**3*np.sin(t)**3/3)
g=f-U/w
mas=648e6/np.pi
assert abs(g[450]*float(a.p)-75.02508168338)<1e-6 and abs(mas*g[-1]-.47549582296)<1e-8
xx=lambda i:29+411*i/900
yy=lambda v:115-77*v
for v in [0,.5,1]:
    label(23,yy(v)+2.5,f'{v:.1f}',grey,7.7,'R','r')
    line(29,yy(v),440,yy(v),light)
line(xx(450),21,xx(450),115,grey,.45)
for text,i in [('Perihelion',0),('Outward crossing',450),('Aphelion',900)]:
    label(xx(i),129,text,grey,8.4,'B','c')
for vec,clr in [(f*mas,teal),(g*mas,rust)]:
    p=c.beginPath()
    p.moveTo(xx(0),H-yy(vec[0]))
    for idx,val in enumerate(vec[1:],1):
        p.lineTo(xx(idx),H-yy(val))
    c.setStrokeColor(HexColor(clr));c.setLineWidth(1.7);c.drawPath(p)
    for idx in [450,900]:
        val=vec[idx]
        pt(xx(idx),yy(val),clr,2.35)
        label(xx(idx)+6,yy(val)+(-4 if idx==450 else 2.8),f'{val:.3f}',clr,8.1,'B')
c.save()
start('intervals212.pdf',165)
label(0,10,'Profiles that match or improve on λ = 0',ink,9.3,'B')
label(478,10,'Mercury motion  /  DE421',grey,8.1,'B','r')
with (here/'results/passages212.csv').open() as file:
    rows=[r for r in csv.DictReader(file) if r['ephemeris']=='DE421' and r['model']=='mer']
xx=lambda val:98+365*(val+.16)/.65
for v in [-.1,0,.1,.2,.3,.4]:
    line(xx(v),18,xx(v),141,grey if v==0 else light,.85 if v==0 else .45)
    label(xx(v),152,'0' if not v else ('%.1f'%v).replace('-','−'),grey,7.8,'R','c')
label(477,152,'λ',ink,9,'B','r')
for i,row in enumerate(rows):
    name=row['passage']
    if i==7:
        line(0,122,476,122,light,.6)
    y=26+14.4*i+7*(i==7)
    color=ink if i==7 else (teal if float(row['b'])>0 else rust)
    label(0,y+2.6,'All 28 pooled' if i==7 else name[5:].title()+' '+name[:4],color,8.3,'B' if i==7 else 'R')
    x0,x1=xx(float(row['lo'])),xx(float(row['hi']))
    line(x0,y,x1,y,color,2)
    pt(x0,y,color,2.2)
    pt(x1,y,color,2.2)
c.save()
