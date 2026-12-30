"""Typeset from the addendum sources. Run from the project root with Python 3."""
from pathlib import Path
import re, subprocess, concurrent.futures
root=Path(__file__).resolve().parents[1]
build=root/'build'
build.mkdir(exist_ok=True)
header=r'''\documentclass[11pt]{article}
\usepackage[letterpaper,left=.92in,right=.92in,top=.95in,bottom=.93in,headheight=23pt,headsep=19pt,footskip=30pt]{geometry}
\PassOptionsToPackage{bookmarks=false}{hyperref}
\usepackage{fontspec,amsmath,amssymb,unicode-math,fancyhdr,booktabs,titlesec,graphicx,xcolor,hyperref}
\setmainfont{Liberation Serif}
\setsansfont{Lato}
\setmathfont{Latin Modern Math}
\definecolor{ink}{HTML}{152E43}
\definecolor{teal}{HTML}{006D69}
\definecolor{rust}{HTML}{A44125}
\definecolor{muted}{HTML}{456070}
\definecolor{rulegray}{HTML}{A9C1C2}
\hypersetup{pdfauthor={Josh E. Baker},pdftitle={R²D Addendum NUMBER — LONGTITLE},colorlinks=true,urlcolor=teal,linkcolor=teal}
\pagestyle{fancy}
\fancyhf{}
\fancyhead[L]{\sffamily\bfseries\color{teal}\fontsize{10}{12}\selectfont R²D\hspace{8pt}\textcolor{rulegray}{/}\hspace{8pt}ADDENDUM NUMBER}
\fancyhead[R]{\sffamily\color{muted}\fontsize{9.3}{11}\selectfont DECEMBER 30, 2026}
\fancyfoot[L]{\sffamily\color{muted}\fontsize{9}{11}\selectfont JOSH E. BAKER\hspace{9pt}\textcolor{rulegray}{/}\hspace{9pt}CANON PUBLICATION\hspace{9pt}\textcolor{rulegray}{/}\hspace{9pt}\href{https://github.com/r2dscience/r2d-lean/blob/main/Addenda248-249/PROOFS.md}{LEAN PROOFS}}
\fancyfoot[R]{\sffamily\color{teal}\bfseries\fontsize{10}{11}\selectfont\thepage\hspace{4pt}\textcolor{rulegray}{/}\hspace{4pt}TOTAL}
\renewcommand{\headrule}{\hbox to\headwidth{\color{teal}\leaders\hrule height 0.75pt\hfill}}
\renewcommand{\footrulewidth}{0.3pt}
\renewcommand{\footrule}{\hbox to\headwidth{\color{rulegray}\leaders\hrule height 0.3pt\hfill}\vskip 6pt}
\setlength{\parindent}{0pt}
\setlength{\parskip}{6pt}
\setlength{\emergencystretch}{1.1em}
\providecommand{\tightlist}{\setlength{\itemsep}{1pt}\setlength{\parskip}{0pt}}
\titleformat{\subsection}{\sffamily\bfseries\color{teal}\fontsize{15.3}{18}\selectfont}{}{0pt}{}
\titleformat{\subsubsection}{\sffamily\bfseries\color{rust}\fontsize{12.5}{14.5}\selectfont}{}{0pt}{}
\titlespacing*{\subsection}{0pt}{9pt}{3pt}
\titlespacing*{\subsubsection}{0pt}{7pt}{2pt}
\setcounter{secnumdepth}{0}
\raggedbottom
\begin{document}
\color{ink}
'''
first=r'''{\sffamily\bfseries\color{ink}\fontsize{26}{28.8}\selectfont SHORTTITLE\par}
\vspace{2pt}
{\sffamily\bfseries\color{teal}\fontsize{12}{14}\selectfont Josh E. Baker\par}
\vspace{9pt}
{\color{rust}\rule{34pt}{2pt}}\par
'''
table=r'''\par\medskip
{\centering
\renewcommand{\arraystretch}{1.13}
\begin{tabular*}{0.93\linewidth}{@{\extracolsep{\fill}}ccccc@{}}
\toprule
\textcolor{teal}{\sffamily\bfseries First effect} & \textcolor{teal}{\sffamily Join \(E\)} & \textcolor{teal}{\sffamily Join \(R\)} & \textcolor{teal}{\sffamily Join \(H\)} & \textcolor{teal}{\sffamily Join \(L\)} \\
\midrule
\(E\) & \(E\) & \(R\) & \(H\) & \(L\) \\
\(R\) & \(R\) & \(H\) & \(L\) & \(E\) \\
\(H\) & \(H\) & \(L\) & \(E\) & \(R\) \\
\(L\) & \(L\) & \(E\) & \(R\) & \(H\) \\
\bottomrule
\end{tabular*}\par}
\medskip
'''
titles={248:r'Arithmetic Reciprocity Before\\Numerical Multiplicity',249:r'Irreversible Enclosure and\\Reversible Arithmetic'}
def content(part):
    part=re.sub(r'(?m)(^\|[^\n]*\|\n)+','EFFECTTABLE\n',part)
    part=re.sub(r'!\[.*?\]\(figures/Addenda248-249/(\w+).png\)',r'DIAGRAM\1',part)
    part=re.sub(r'\[(Addendum 24[89])\]\(addendum-24[89]-[^\)]+\)',r'**\1**',part)
    s=subprocess.run(['pandoc','-f','markdown','-t','latex','--wrap=none'],input=part,text=True,capture_output=True,check=True).stdout
    s=re.sub(r'DIAGRAM(\w+)',lambda m:r'\par\medskip\noindent\includegraphics[width=\linewidth]{addenda/figures/Addenda248-249/'+m[1]+r'.pdf}\par\medskip',s)
    s=re.sub(r'\\label\{[^}]*\}', '', s)
    s=s.replace('EFFECTTABLE',table)
    s=re.sub(r'\\textbf\{((?:Proposition|Theorem|Corollary) [\d.]+)\}',r'\\textcolor{teal}{\\textbf{\1}}',s)
    return s
def typeset(n):
    md=next((root/'addenda').glob('addendum-'+str(n)+'-*.md')).read_text()
    parts=md.split('## Abstract\n',1)[1].split('\n\n[Proof guide](',1)[0].split('<!-- page -->')
    title=titles[n]
    tex=header.replace('NUMBER',str(n)).replace('LONGTITLE',title.replace(r'\\',' ')).replace('TOTAL',str(len(parts)))
    for i,p in enumerate(parts,1):
        size,lead,skip=(12.5,16.25,6.5)
        if (n,i) in [(248,2),(248,8),(249,4),(249,6)]: size,lead,skip=(12.0,15.4,5.6)
        tex+=r'\begingroup\fontsize{%.2f}{%.2f}\selectfont\setlength{\parskip}{%.2fpt}'%(size,lead,skip)+'\n'
        tex+=r'\setbox0=\vbox{\hsize=\linewidth'+'\n'
        if i==1: tex+=first.replace('SHORTTITLE',title)
        tex+=content(p)
        tex+=r'''\par}
\typeout{FITSHEET IDX / \the\ht0\space of \the\textheight}
\noindent\ifdim\ht0>\textheight\resizebox{!}{0.985\textheight}{\box0}\else\box0\fi\par
\endgroup
\clearpage
'''.replace('IDX',str(i))
    tex+='\\end{document}\n'
    path=build/f'R2D-Addendum-{n}.tex'
    path.write_text(tex)
    p=subprocess.run(['xelatex','-interaction=nonstopmode','-halt-on-error','-output-directory=build',str(path.relative_to(root))],cwd=root,stdout=subprocess.PIPE,stderr=subprocess.STDOUT,text=True)
    if p.returncode:
        print(p.stdout[-3000:])
        p.check_returncode()
    print(n, '\n'.join(l for l in p.stdout.splitlines() if any(x in l for x in ('FITSHEET', 'Overfull','Missing character','Output written','Warning:'))))
with concurrent.futures.ThreadPoolExecutor(max_workers=1) as ex:
    list(ex.map(typeset,titles))

