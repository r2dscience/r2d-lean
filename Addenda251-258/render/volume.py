"""Build the collected volume from the eight standalone PDFs.
Python with PyMuPDF and ReportLab. Fonts can be overridden with PLEX_REGULAR and PLEX_BOLD.
"""
from pathlib import Path
import fitz, os, re, io
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont
os.chdir(Path(__file__).resolve().parent.parent)
fonts=Path('/usr/share/fonts/truetype/artifacts/ibm-plex-sans')
for name,wt in [('R','400Regular'),('B','700Bold')]:
 f=os.environ.get('PLEX_'+('BOLD' if name=='B' else 'REGULAR'), str(fonts/f'IBMPlexSans_{wt}.ttf'))
 if not Path(f).exists(): f='/usr/share/fonts/truetype/dejavu/DejaVuSans'+('-Bold' if name=='B' else '')+'.ttf'
 pdfmetrics.registerFont(TTFont(name,f))
navy,teal,rust,field,gray,white,hair = map(HexColor,['#122F44','#066962','#A4461B','#EDF5F5','#475F71','#FFFFFF','#B8CECE'])
doc=io.BytesIO()
c=Canvas(doc,pagesize=(612,792),invariant=1)
def label(x,y,s,pt,color=navy,font='R',align='L',maxw=508):
 w=pdfmetrics.stringWidth(s,font,pt)
 if w>maxw:pt=pt*maxw/w
 c.setFont(font,pt);c.setFillColor(color)
 {'L':c.drawString,'R':c.drawRightString,'C':c.drawCentredString}[align](x,y,s)
def line(y,x0=51,x1=561,col=hair,w=.6):
 c.setStrokeColor(col);c.setLineWidth(w);c.line(x0,y,x1,y)
def box(x,y,w,h,col,r=0):
 c.setFillColor(col)
 c.roundRect(x,y,w,h,r,fill=1,stroke=0)
def head(txt):
 label(51,752,'R²D',13,teal,'B')
 label(96,753,'MATHEMATICAL RESEARCH',9,gray,'B')
 label(561,753,txt,9,gray,'B','R')
 line(741)
def foot(s):
 line(52)
 label(51,34,'R²D canon publication     /     30 December 2026',9.4,gray)
 label(561,34,s,10,teal,'B','R')

head('ADDENDA   251 – 258')
label(51,683,'JOSH E. BAKER',12,rust,'B')
label(49,625,'Enclosing multiplicity',40,navy,'B')
label(49,577,'and the absolute shtuka',40,navy,'B')
label(51,536,'What arithmetic preserves when replacements count together',16,gray)
box(51,226,510,262,field,9)
label(72,457,'DEPTH',9.5,gray,'B')
label(303,457,'EIGHT COMPATIBLE POSITIONS',9.5,gray,'B','C')
label(530,457,'PER CLASS',9.5,gray,'B','R')
for dep in range(4):
 y=395-dep*48
 n=2**dep
 label(86,y+12,str(dep),13,navy,'B','C')
 label(506,y+12,str(n),13,navy,'B','C')
 for x in range(0,8,n):
  z=136+42*x
  box(z,y,42*n-4,36,[white,teal,rust,navy][dep],5)
  for j in range(n):label(z+19+42*j,y+12,str(x+j),13,white if dep else navy,'B','C')
label(51,185,'Which realizations count together as One?',18.5,teal,'B')
for i,s in enumerate(['The number of positions in a class determines the width of its reference reading.',
                       'Which positions belong together determines the flag. A single exchange can',
                       'distinguish two classifications with exactly the same counts.']):
 label(51,157-19*i,s,12.3)
foot('251 – 258')
c.showPage()
pages=[fitz.open(f'pdf/R2D-Addendum-{i}.pdf') for i in range(251,259)]
names=[re.search(r'title: "R²D Addendum \d+ — (.+)"',next(Path('addenda').glob(f'addendum-{i}*.md')).read_text())[1] for i in range(251,259)]
counts=list(map(int,re.findall(r'Addendum \d+ +(\d+)',Path('verification/verification.txt').read_text())))
assert len(counts)==8
details=['Recover return counts from a local factor and test one common classification.',
'Construct integer operators from paired counts and compare two arithmetic actions.',
'Build three compatible charts and locate the obstruction to positive height.',
'Hold geometric distance fixed while the arithmetic cost per coordinate falls.',
'Recover height from the gain in joining records under specified boundary conditions.',
'Distinguish survival of earlier records from recovery of all joint outcomes.',
'Recover a ratio from reciprocal tests and identify what selects a common unit.',
'Construct a reference flag from a partition and recover the partition by exchanges.']
head('CONTENTS    /    VERIFICATION')
label(51,699,'Eight questions about replacement',23.8,navy,'B')
label(51,672,'Select a title to open the paper. Each paper ends with its proof scope and sources.',11,gray)
line(653)
label(51,634,'NO.',9,gray,'B')
label(93,634,'ADDENDUM',9,gray,'B')
label(493,634,'LEAN',9,gray,'B','R')
label(559,634,'PAGE',9,gray,'B','R')
start=3
jumps=[]
toc=[[1,'Contents and verification',2]]
for idx,(d,name,detail,n) in enumerate(zip(pages,names,details,counts)):
 a=251+idx
 y=607-54*idx
 label(51,y,str(a),12.1,rust,'B')
 label(93,y,name,12.65,teal,'B',maxw=359)
 label(493,y,str(n),11.5,navy,'R','R')
 label(559,y,str(start),12.1,navy,'B','R')
 label(93,y-17,detail,10.0,gray,maxw=456)
 line(y-30)
 jumps.append((fitz.Rect(48,792-y-16,564,792-y+27),start-1))
 toc.append([1,str(a)+'   '+name,start])
 for level,heading,p in d.get_toc():
  toc.append([level+1,heading,p+start-1])
 start+=len(d)
box(51,75,510,102,field,6)
label(66,153,f'{sum(counts)} named theorems and supporting lemmas checked in Lean 4.19.0',12.3,teal,'B',maxw=476)
for i,s in enumerate(['Counts include intermediate results. The formal statements specify their hypotheses.',
'The papers give additional proofs and identify the analytic and arithmetic inputs.',
'The accompanying Lean project includes the theorem index and audit results.']):
 label(66,131-16*i,s,10.4,navy,maxw=476)
foot('CONTENTS')
c.showPage();c.save()
b=fitz.open(stream=doc.getvalue(),filetype='pdf')
for d in pages:b.insert_pdf(d)
b.set_toc(toc,collapse=1)
b.set_metadata(dict(title='R²D Addenda 251–258 | Enclosing multiplicity and the absolute shtuka',author='Josh E. Baker',subject='R²D canon publication · 30 December 2026'))
for rect,idx in jumps:b[1].insert_link({'kind':fitz.LINK_GOTO,'from':rect,'page':idx,'to':fitz.Point(0,0)})
for idx,d in enumerate(pages):
 page=jumps[idx][1]
 for p in range(page,page+len(d)):
  b[p].insert_link({'kind':fitz.LINK_GOTO,'from':fitz.Rect(45,18,253,49),'page':1,'to':fitz.Point(0,0)})
target='R2D-Addenda-251-258.pdf'
b.save(target,garbage=4,deflate=True)
b=fitz.open(target)
assert len(b)==start-1 and [l['page'] for l in b[1].get_links()]==[p for r,p in jumps]
print(len(b),'pages,',len(b.get_toc()),'bookmarks,',sum(len(p.get_links()) for p in b),'links')

