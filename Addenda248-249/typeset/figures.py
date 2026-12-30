"""Rebuild the two exact diagrams. Run from project root with Inkscape."""
from pathlib import Path
import subprocess,math,html
out=Path("addenda/figures/Addenda248-249")
out.mkdir(parents=True,exist_ok=True)
ink='#152E43'; teal='#006D69'; rust='#A44125'; muted='#435E6C'; pale='#F0F5F5'; gold='#FDF2EB'; rule='#C3D2D5'
def begin(height):
 global a
 a=[f'<svg xmlns="http://www.w3.org/2000/svg" width="760" height="{height}" viewBox="0 0 760 {height}">']
def t(x,y,v,s=17,c=ink,b=True,anchor="middle"):
 a.append(f'<text x="{x}" y="{y}" style="font-family:DejaVu Sans;font-size:{s}px;font-weight:{700 if b else 400};text-anchor:{anchor};fill:{c}">{html.escape(v)}</text>')
def rect(x,y,w,h,fill):
 a.append(f'<rect x="{x}" y="{y}" width="{w}" height="{h}" fill="{fill}"/>')
def node(x,y,v,col=teal,r=17,sz=16):
 a.append(f'<circle cx="{x}" cy="{y}" r="{r}" fill="{col}"/>')
 t(x,y+sz*.36,v,sz,'white')
def arrow(p,q,c=muted,ra=20,rb=20):
 x,y=p; X,Y=q;d=math.hypot(X-x,Y-y);u=(X-x)/d;v=(Y-y)/d
 x+=ra*u;y+=ra*v;X-=rb*u;Y-=rb*v
 a.append(f'<path d="M{x} {y} L{X-6*u} {Y-6*v}" fill="none" stroke="{c}" stroke-width="2.3"/><path d="M{X} {Y} l{-10*u-4*v} {-10*v+4*u} l{8*v} {-8*u} Z" fill="{c}"/>')
def finish(name):
 a.append('</svg>')
 fp=out/(name+'.svg');fp.write_text('\n'.join(a))
 for ext in ('png','pdf'):
  subprocess.run(['inkscape',str(fp),'-o',str(out/(name+'.'+ext)),'--export-width=2280','--export-text-to-path'],check=True)
begin(190)
for k,(l,r,c,caption) in enumerate([('E','E',muted,'0   Merge'),('R','L',teal,'+1   Preserve'),('H','H',muted,'0   Merge'),('L','R',rust,'−1   Exchange')]):
 x=k*192+92
 rect(x-92,0,184,190,gold if k==3 else pale)
 t(x,23,f'a ≡ {k}  (mod 4)',16,ink,False)
 for dx in [-43,43]:
  target=0 if l==r else dx if l=='R' else -dx
  arrow((x+dx,56),(x+target,131),teal if dx<0 else rust)
 node(x-43,56,'R',teal);node(x+43,56,'L',rust)
 if l==r:node(x,131,l,c)
 else:node(x-43,131,'R',teal);node(x+43,131,'L',rust)
 t(x,177,caption,16,c)
finish("substitution")
begin(271)
rect(0,0,353,271,pale);rect(363,0,397,271,'#F5F4F2')
t(176,30,'Paired returns',20,ink);t(176,54,'Background remains constant',15,muted,False)
p=[(104,101),(249,101),(249,186),(104,186)]
for i in range(4):
 arrow(p[i],p[(i+1)%4],teal,25,25)
 node(*p[i],['00','01','10','11'][i],teal,22,17)
t(176,246,'Four distinct phases',16,teal)
t(562,30,'Restricted renewal',20,ink);t(562,54,'Background doubles at each step',15,muted,False)
x=(416,144);z=[(553,100),(553,188)];e=[(699,j) for j in [78,122,166,210]]
for i in range(2):
 arrow(x,z[i],muted,22,22)
 for k in range(2):arrow(z[i],e[i*2+k],muted,21,21)
 node(*z[i],['00','01'][i],muted,18,14)
node(*x,'00',ink,18,14)
for i,pt in enumerate(e):node(*pt,['00','01','10','11'][i],rust,18,14)
t(562,250,'All pairs (s, i) at fixed j',16,rust)
finish("renewals")

