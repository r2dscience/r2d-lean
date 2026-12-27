"""Optional edition of the article. Needs Pandoc 3, XeLaTeX, Liberation Serif
and Noto Sans. No typesetting tools are needed for the verification."""
from pathlib import Path
import subprocess, re
root=Path(__file__).resolve().parents[1]
out=root/'print'
out.mkdir(exist_ok=True)
source=next((root/'text').glob('*.md')).read_text().split('---\n',2)[2]
tags=['The observation','Two classifications','The counting theorem','The joint gain',
      'The dial experiment','The attention comparison','Experimental intelligence',
      'Physical theories','The evaluation project']
stem='R2D-Addendum-217-What-Must-Different-Intelligences-Agree-Upon'
doc=r"""\documentclass[11pt,letterpaper]{article}
\usepackage[left=54pt,right=54pt,top=73pt,bottom=63pt,headheight=29pt,headsep=22pt,footskip=33pt]{geometry}
\usepackage{fontspec,amsmath,amssymb,array,fancyhdr}
\usepackage[table]{xcolor}
\usepackage{hyperref}
\setmainfont{Liberation Serif}
\setsansfont{Noto Sans}
\definecolor{ink}{HTML}{162E3D}
\definecolor{pine}{HTML}{075E55}
\definecolor{grey}{HTML}{495F69}
\definecolor{gold}{HTML}{904C1D}
\definecolor{rulegreen}{HTML}{A8C6C0}
\definecolor{pale}{HTML}{E8F3EF}
\definecolor{tint}{HTML}{F4F8F7}
\hypersetup{pdftitle={R²D Addendum 217 — What Must Different Intelligences Agree Upon?},
pdfauthor={Josh E. Baker},colorlinks=true,urlcolor=pine,linkcolor=pine,bookmarksopen=true}
\pagestyle{fancy}
\fancyhf{}
\fancyhead[L]{\sffamily\bfseries\color{pine}\fontsize{13}{15}\selectfont R²D\hspace{10pt}\color{grey}\fontsize{8.4}{9}\selectfont ADDENDUM 217}
\fancyfoot[L]{\fontsize{8}{10}\selectfont\sffamily\color{grey}What Must Different Intelligences Agree Upon?}
\fancyfoot[R]{\fontsize{8}{10}\selectfont\sffamily\bfseries\color{pine}CANON\quad/\quad\thepage\ OF\ 9}
\renewcommand{\headrule}{\vskip 3pt\hbox{\color{rulegreen}\rule{\textwidth}{0.55pt}}}
\renewcommand{\footrule}{\vskip -5pt\hbox{\color{rulegreen}\rule{\textwidth}{0.55pt}}\vskip 4pt}
\setlength\parindent{0pt}
\setlength\emergencystretch{1.8em}
\hyphenpenalty=2500
\newcommand{\minihead}[2]{\par\addvspace{10pt}{\color{gold}\sffamily\bfseries\fontsize{10.3}{14}\selectfont #1}\hspace{8pt}{\bfseries\color{pine}\fontsize{15.2}{17}\selectfont #2\par}\vskip 0pt}
\newcommand{\remark}[1]{\par\begingroup\setlength{\fboxsep}{8pt}\colorbox{pale}{\parbox{\dimexpr\linewidth-16pt}{\color{pine}\bfseries #1}}\par\endgroup}
\newcommand{\tightlist}{\setlength{\itemsep}{3pt}\setlength{\parskip}{0pt}}
\newbox\pagebox
\color{ink}
\begin{document}
"""
def pandoc(s):
    d=subprocess.run(['pandoc','--from=markdown+tex_math_dollars','-t','latex','--wrap=none'],input=s,text=True,capture_output=True,check=True)
    if d.stderr: raise RuntimeError(d.stderr)
    return d.stdout.strip()
def table(m):
    rows=[[pandoc(k.strip()) for k in line.strip('|').split('|')] for i,line in enumerate(m[0].strip().splitlines()) if i!=1]
    sizes={'My sheet':[.23,.23,.54], 'Common classes':[.32,.33,.35], 'Experiment with 100 positions':[.357,.075,.075,.075,.075,.343], 'What I compare':[.49,.255,.255]}[rows[0][0]]
    fmt=''.join(('>{'+(r'\raggedright' if i==0 and rows[0][0] in ('What I compare','Experiment with 100 positions') else r'\centering')+r'\arraybackslash}m{\dimexpr '+str(w)+r'\linewidth-2\tabcolsep\relax}') for i,w in enumerate(sizes))
    h=r'\par{\sffamily\fontsize{9.6}{11.9}\selectfont\renewcommand{\arraystretch}{1.46}\setlength{\tabcolsep}{5pt}\begin{tabular}{'+fmt+'}\n'
    for i,line in enumerate(rows):
        if i==0:
            line=[r'\color{pine}\bfseries '+k for k in line]
            h+=r'\rowcolor{pale}'
        elif i%2:h+=r'\rowcolor{tint}'
        h+=' & '.join(line)+r'\\'+'\n'
    return h+r'\arrayrulecolor{rulegreen}\hline\end{tabular}}\par'
sizes=[12.25,12.55,12.75,12.55,12.45,12.5,12.45,12.2,12.05]
for i,page in enumerate(source.split('<!-- page -->')):
    if i==0:page=page.split('**Status:** Author-approved for canon publication')[1].strip()
    tables=[]
    def repl(m):
        tables.append(table(m))
        return 'TABLEHERE\n'
    page=re.sub(r'(?m)(?:^\|.*\|\n)+',repl,page+'\n')
    s=pandoc(page)
    for t in tables:s=s.replace('TABLEHERE',t,1)
    s=re.sub(r'\\subsection\{(217\.\d+)\. (.*?)\}\\label\{.*?\}',r'\\minihead{\1}{\2}',s)
    s=re.sub(r'(?m)^\\textbf\{([^{}]+)\}$',r'\\remark{\1}',s)
    s=re.sub(r'\\qquad \((217\.\d+)\)',r'\\tag{\1}',s)
    s=re.sub(r'\\subsubsection\{(.*?)\}\\label\{.*?\}',r'\\par\\medskip{\\sffamily\\bfseries\\color{pine}\\fontsize{10}{12}\\selectfont \1}\\par\\fontsize{9.7}{12}\\selectfont\\color{grey}',s)
    if i==0:
        s=r"""{\fontsize{28}{30}\selectfont What Must Different Intelligences\\Agree Upon?\par}
{\sffamily\color{grey}\fontsize{9.7}{12}\selectfont \textbf{Josh E. Baker} \quad · \quad December 27, 2026}\par\vspace{3pt}
"""+s.replace(r'\remark{',r'{\color{pine}\fontsize{13.3}{16.3}\selectfont\itshape ',1)
    size=sizes[i]
    doc+=r'\fancyhead[R]{\color{pine}\fontsize{8.1}{10}\selectfont\sffamily\bfseries '+tags[i].upper()+'}\n'
    doc+=r'\pdfbookmark[1]{'+tags[i]+'}{sec'+str(i+1)+'}\n'
    doc+=r'\setbox\pagebox=\vbox{\hsize=\textwidth'+'\n'
    doc+=r'\fontsize{'+str(size)+'}{'+str(round(size*1.265,2))+r'}\selectfont\setlength{\parskip}{6pt}\setlength{\abovedisplayskip}{5pt}\setlength{\belowdisplayskip}{5pt}'+'\n'
    doc+=s+r'\par}'+'\n'+r'\typeout{CONTENT'+str(i+1)+r' = \the\ht\pagebox, MAX = \the\textheight}\box\pagebox\newpage'+'\n'
doc+=r'\end{document}'
(out/(stem+'.tex')).write_text(doc)
for _ in range(2):
    p=subprocess.run(['xelatex','-halt-on-error','-interaction=nonstopmode',stem+'.tex'],cwd=out,capture_output=True,text=True)
    if p.returncode:
        print(p.stdout[-1350:]);raise SystemExit(p.returncode)
for l in p.stdout.splitlines():
    if l.startswith(('CONTENT','Overfull','Missing character','Output written','Package ')):print(l)

