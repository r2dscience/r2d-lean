"""Rebuild the two exact diagrams. Run from project root with Inkscape."""
from pathlib import Path
import subprocess,math,html
out=Path("addenda/figures/Addendum250")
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

def pair(x,y,label,style=''):
 fill,col=(pale,teal) if label=='A' else ('#FDF0E6',rust)
 a.append(f'<rect x="{x-75}" y="{y-21}" width="150" height="42" rx="21" fill="{fill}" stroke="{col}" stroke-width="1"/>')
 t(x,y+5.8,label,15,col)
 for dx,val in zip((-53,53),['0','2'] if label=='A' else ['1','3']):
  node(x+dx,y,val,col,15,16)

def panel(dx,p,caption,b,s):
 x=dx+187
 rect(dx,0,374,205,'#F4F7F8')
 t(x,25,'Prime '+str(p)+'   ·   '+caption,16,ink)
 slots=[x-138,x-32,x+32,x+138]
 labels=[0,2,1,3]
 out=[labels.index((b+s*k)%4) for k in labels]
 trace=sum(j==v for j,v in enumerate(out))-2*int(b%2==0)
 for j,(k,u) in enumerate(zip(labels,out)):
  px,py=slots[j],58
  gx,gy=slots[u],143
  col=teal if k%2==0 else rust
  if b%2:
   # Carry each pair together across the other, using a single arrow for each pair.
   if j%2==0:
    arrow((px+53,py+23),(gx+53,gy-23),col,0,0)
  else:
   start=px+(gx-px)*0.275
   end=gx+(px-gx)*0.275
   arrow((start,py+23),(end,gy-23),col,0,0)
 for yy in [58,143]:
  pair(x-85,yy,'A')
  pair(x+85,yy,'B')
 tr={-2:'−2',2:'+2',0:'0'}[trace];det='−1' if s==-1 else '+1'
 t(x,190,'Trace  '+tr+'      ·      Determinant  '+det,16,ink)
begin(205)
panel(0,17,'Both pairs reverse',2,1)
panel(386,73,'All four positions fixed',0,1)
finish("twoprimes")
begin(205)
panel(0,3,'The pairs exchange',1,-1)
panel(386,7,'One pair reverses',0,-1)
finish('reflections')
