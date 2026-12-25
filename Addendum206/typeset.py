import re,subprocess
from pathlib import Path
txt=Path('text/addendum-206-pi-before-geometry.md').read_text().split('---\n',2)[2]
txt=txt.replace('**Status:** Author-approved for canon publication','**Author-approved for canon publication**')
txt=txt.replace('π',r'$\pi$').replace('R²D',r'R$^2$D')
txt=txt.replace(r'\mathbf1',r'\mathbf{1}')
txt=re.sub(r'\n\\qquad \(206\.(\d+)\)\n\$\$',r'\n\\tag{206.\1}\n$$',txt)
def conv(s):
 out=subprocess.check_output(['pandoc','-f','markdown+tex_math_dollars-raw_tex','-t','latex','--wrap=none','--columns=320'],input=s,text=True)
 out=re.sub(r'\\(?:sub)*section\*?\{([^{}]+)\}\\label\{[^{}]*\}',r'\\subHead{\1}',out)
 out=re.sub(r'\\hypertarget\{[^{}]+\}\{%\n(.*?)\}',r'\1}',out)
 out=re.sub(r'\\begin\{figure\}.*?\\end\{figure\}',r'\\par\\begin{center}\\includegraphics[width=\\linewidth]{text/R2D-Reference-Exchange.png}\\end{center}',out,flags=re.S)
 out=out.replace(r'\includegraphics{R2D-Reference-Exchange.png}',r'\includegraphics[width=\linewidth]{text/R2D-Reference-Exchange.png}')
 return out
pages=re.split(r'\n(?=## 206\.)',txt)
out=conv(pages[0])
for i,page in enumerate(pages[1:],1):
 lines=page.splitlines()
 head=lines[0].replace('## ','')
 if i==7:
  headstyle=r'\fontsize{11.05pt}{13.25pt}\selectfont\setlength{\parskip}{4.6pt}\setlength{\abovedisplayskip}{5pt}\setlength{\belowdisplayskip}{4pt}'
 elif i in [5,6,8,9]:
  headstyle=r'\fontsize{11.7pt}{14.85pt}\selectfont'
 else:
  headstyle=''
 out+=('\n\\clearpage\n' if i!=1 else '\n\\vspace{4pt}\n')+r'\secHead{'+head+'}\n{'+headstyle+'\n'+conv('\n'.join(lines[1:]))+'\n'+r'\par}'+'\n'
Path('proof.tex').write_text(Path('template.tex').read_text().replace('%CONTENTS%',out))
