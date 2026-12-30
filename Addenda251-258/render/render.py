#!/usr/bin/env python3
import os,re,sys,subprocess,concurrent.futures as fut
from pathlib import Path
os.chdir(Path(__file__).resolve().parent.parent)
out=Path('pdf')
out.mkdir(exist_ok=True)
runs=['LANGLANDS','ARITHMETIC ACTION','CHART GEOMETRY','ARITHMETIC COST','HEIGHT AND SECTIONS','EQUAL INTERVALS','RECIPROCAL REFERENCE','ABSOLUTE SHTUKA']
def build(n):
 f=next(Path('addenda').glob(f'addendum-{n}-*.md'))
 name=f'R2D-Addendum-{n}'
 md=f.read_text()
 title=re.search(r'title: "R²D Addendum \d+ — (.+)"',md).group(1)
 sub=re.search(r'subtitle: "(.+)"',md).group(1)
 ph=md.split('## Abstract\n\n',1)[1].split('\n\n[Lean source for Addendum ',1)[0]
 figs=[]
 def savefig(m):
  figs.append(m)
  return 'ILLUSTRATION'+str(len(figs))
 ph=re.sub(r'!\[([^\]]+)\]\((figures/Addenda251-258/[^)]+)\)',savefig,ph)
 assert figs
 tex=subprocess.check_output(['pandoc','-f','markdown+tex_math_dollars','-t','latex','--wrap=none'],input=ph,text=True)
 for i,fig in enumerate(figs,1):
  tex=tex.replace('ILLUSTRATION'+str(i),r'\introimage{addenda/'+fig[2].replace('.png','.pdf')+'}{'+fig[1]+'}')
 tex=tex.replace('\n\n\\[\n','\n\\[\n').replace('\n\\]\n\n','\n\\]\n')
 tex=tex.replace(r'\subsection{',r'\needspace{72bp}\subsection{')
 tex=tex.replace(r'\begin{longtable}',r'\begingroup\fontsize{9.6bp}{12.2bp}\selectfont\sffamily\begin{longtable}').replace(r'\end{longtable}',r'\end{longtable}\endgroup')
 tex=tex.replace(r'\texttt{Spaces.β}',r'\texttt{Spaces.}\(\beta\)').replace('β',r'\ensuremath{\beta}')
 tex=tex.replace(r'\begin{itemize}',r'\begingroup\fontsize{9.35bp}{12bp}\selectfont\begin{itemize}').replace(r'\end{itemize}',r'\end{itemize}\endgroup')
 header=Path('render/header.tex').read_text()
 big={252:r'How Much Arithmetic\\Does Enclosure Determine?',254:r'The Arithmetic Cost of\\a Geometric Distinction',256:r'What Forces Equal\\Replacement Intervals?',257:r'The Enclosing Origin of\\the Arithmetic Reference',258:r'Enclosing Multiplicity\\and the Absolute Shtuka'}.get(n,title)
 fs,bl={251:(10.7,14.9),252:(10.65,14.85),253:(10.6,14.85),254:(10.55,14.85),255:(10.45,14.45),256:(10.75,15.25),257:(10.4,14.05),258:(10.75,15.15)}[n]
 for token,value in dict(TITLE=title,ID=n,BIGTITLE=big,SUB=sub,RUN=runs[n-251],FS=fs,BL=bl).items():
  header=header.replace('@'+token+'@',str(value))
 tf=out/(name+'.tex')
 tf.write_text(header+tex+'\n\\end{document}\n')
 for _ in range(int(os.environ.get('PASSES','2'))):
  p=subprocess.run(['xelatex','-halt-on-error','-interaction=nonstopmode','-output-directory=pdf',str(tf)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,errors='replace')
  if p.returncode:
   print(n,p.stdout[-650:],flush=True)
   return False
 print(n,*re.findall(r'(?:Missing character.*|Overfull.*|Output written.*|LaTeX Warning.*)',p.stdout)[:12],flush=True)
 return True
with fut.ThreadPoolExecutor(max_workers=6) as t:
 good=list(t.map(build,map(int,sys.argv[1:]) if len(sys.argv)>1 else range(251,259)))
 if not all(good):sys.exit(1)

