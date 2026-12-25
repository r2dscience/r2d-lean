"""Add the running heads, section bookmarks and page numbers to the typeset proof."""
from pathlib import Path
import fitz,io,re
from reportlab.pdfgen.canvas import Canvas
from reportlab.lib.colors import HexColor
from reportlab.pdfbase import pdfmetrics
from reportlab.pdfbase.ttfonts import TTFont

src=Path('text/addendum-206-pi-before-geometry.md')
pdf=fitz.open('proof.pdf')
heads=re.findall(r'^## (206\..*)$',src.read_text(),re.M)
assert len(heads)==len(pdf)==11
fonts=Path('/usr/share/fonts/truetype/dejavu')
pdfmetrics.registerFont(TTFont('DV',str(fonts/'DejaVuSans.ttf')))
pdfmetrics.registerFont(TTFont('DV-Bold',str(fonts/'DejaVuSans-Bold.ttf')))
b=io.BytesIO()
c=Canvas(b,pagesize=(612,792))
teal=HexColor('#00675E')
gray=HexColor('#45606A')
line=HexColor('#A6C4C3')
for no,head in enumerate(heads,1):
 if no>1:
  c.setFont('DV-Bold',8.1)
  c.setFillColor(teal)
  c.drawString(73.4,751,'R²D     /     ADDENDUM 206')
  c.setFillColor(gray)
  c.drawRightString(538.6,751,'π  BEFORE GEOMETRY')
  c.setStrokeColor(line)
  c.setLineWidth(.6)
  c.line(73.4,742,538.6,742)
 c.setStrokeColor(line)
 c.setLineWidth(.55)
 c.line(73.4,50,538.6,50)
 c.setFont('DV',7.9)
 c.setFillColor(gray)
 c.drawString(73.4,33,'Josh E. Baker     /     R²D Canon     /     25 December 2026')
 c.setFillColor(teal)
 c.setFont('DV-Bold',8.3)
 c.drawRightString(538.6,33,f'{no:02}   /   {len(heads):02}')
 c.showPage()
c.save()
o=fitz.open(stream=b.getvalue(),filetype='pdf')
for i,p in enumerate(pdf):
 assert f'206.{i+1}.' in p.get_text()
 p.show_pdf_page(p.rect,o,i)
pdf.set_toc([[1,s.replace('$',''),i+1] for i,s in enumerate(heads)])
pdf.set_metadata(dict(title='R²D Addendum 206 — π Before Geometry',subject='Which reciprocal exchange selects the circle?', author='Josh E. Baker', keywords='R²D, recursive replacement, multiplicity, reference exchange, π, Kepler'))
pdf.save('text/R2D-Addendum-206-Pi-Before-Geometry.pdf',garbage=4,deflate=True)
