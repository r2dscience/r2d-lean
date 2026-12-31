#!/usr/bin/env python3
"""Typeset the addendum with Pandoc and XeLaTeX and restore plate hyperlinks."""
from pathlib import Path
import re
import subprocess
import os
import fitz

os.chdir(Path(__file__).resolve().parents[1])
root=Path("build")
root.mkdir(exist_ok=True)
name="R2D-Addendum-259"
md=next(Path("addenda").glob("addendum-259*.md")).read_text()
title=re.search(r'title: "R²D Addendum 259 — (.+)"',md)[1]
sub=re.search(r'subtitle: "(.+)"',md)[1]
body=md.split("## Abstract\n\n",1)[1].split("\n\n[Lean source for Addendum ",1)[0]
fig=re.search(r'!\[([^\]]+)\]\((figures/[^)]+)\)',body)
plate=Path("addenda",fig[2]).with_suffix('.pdf')
body=body.replace(fig[0],"PLATEHERE").replace("<!-- page -->","PAGEHERE")
tex=subprocess.check_output(["pandoc","-f","markdown+tex_math_dollars","-t","latex","--wrap=none"],input=body,text=True)
tex=tex.replace("PLATEHERE",r'\introimage{'+str(plate)+'}{'+fig[1]+'}').replace("PAGEHERE",r'\clearpage')
tex=tex.replace('\n\n\\[\n','\n\\[\n').replace('\n\\]\n\n','\n\\]\n')
tex=tex.replace(r'\begin{longtable}',r'\begingroup\fontsize{10.55bp}{13.6bp}\selectfont\sffamily\begin{longtable}').replace(r'\end{longtable}',r'\end{longtable}\endgroup')
tex=tex.replace(r'\begin{itemize}',r'\begingroup\fontsize{10.25bp}{14bp}\selectfont\begin{itemize}').replace(r'\end{itemize}',r'\end{itemize}\endgroup')
tex=tex.replace("The accompanying Lean", r"\raggedright The accompanying Lean")
tex=re.sub(r'\\texttt\{([^{}]*)\}',lambda m:r'\mbox{'+m.group(0)+'}',tex)
header=Path("render/header.tex").read_text()
for key,val in dict(ID=259,TITLE=title,BIGTITLE=title,SUB=sub,RUN="PHYSICS AND ARITHMETIC",FS=11.25,BL=16.25).items():
    header=header.replace('@'+key+'@',str(val))
src=root/(name+".tex")
src.write_text(header+tex+'\n\\end{document}\n')
for _ in range(int(os.environ.get("PASSES","2"))):
    p=subprocess.run(["xelatex","-halt-on-error","-interaction=nonstopmode","-output-directory=build",str(src)],stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True,errors="replace")
    if p.returncode:
        raise RuntimeError(p.stdout[-1400:])
for line in re.findall(r'(?:Missing character.*|Overfull.*|Output written.*|LaTeX Warning.*)',p.stdout)[:15]:
    print(line)
doc=fitz.open(root/(name+".pdf"))
ref=fitz.open(plate)
# The large filled background rectangle gives the placed plate bounds.
page=doc[1]
box=max((d["rect"] for d in page.get_drawings() if d["fill"] is not None),key=lambda r:r.get_area())
assert abs(box.width/box.height-0.8)<0.005 and box.width>500
mat=ref[0].rect.torect(box)
for link in ref[0].get_links():
    page.insert_link(dict(kind=fitz.LINK_URI,uri=link["uri"],**{"from":link["from"]*mat}))
doc.save(name+".pdf",garbage=4,deflate=True)
doc.close()
