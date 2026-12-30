# R²D Addenda 251–258

**Enclosing multiplicity and the absolute shtuka**  
Josh E. Baker · 30 December 2026 · Author-approved canon publication

The [collected volume](R2D-Addenda-251-258.pdf) contains the eight papers. The titles on the contents page open the papers. Select the upper left running header of an article to return to the contents. The number at the foot of a page identifies the addendum and its local page.

For the priority claim, start with the four positions in §258.7, then read §§258.2–5 for the construction and converse. For the distinction between a count of replacements and an arithmetic height, compare the two doubling experiments in §§255.2 and 255.4. Sections 255.5–6 give the polynomial construction and its numerical profile.

| Paper | Manuscript | Standalone | Lean module | Theorems and lemmas |
|---|---|---|---|---:|
| 251 | [What Must Langlands Preserve?](addenda/addendum-251-what-must-langlands-preserve.md) | [PDF](pdf/R2D-Addendum-251.pdf) | [Source](R2D/Addendum251.lean) | 28 |
| 252 | [How Much Arithmetic Does Enclosure Determine?](addenda/addendum-252-how-much-arithmetic-does-enclosure-determine.md) | [PDF](pdf/R2D-Addendum-252.pdf) | [Source](R2D/Addendum252.lean) | 22 |
| 253 | [The Geometry of Compatible Replacements](addenda/addendum-253-the-geometry-of-compatible-replacements.md) | [PDF](pdf/R2D-Addendum-253.pdf) | [Source](R2D/Addendum253.lean) | 24 |
| 254 | [The Arithmetic Cost of a Geometric Distinction](addenda/addendum-254-the-arithmetic-cost-of-a-geometric-distinction.md) | [PDF](pdf/R2D-Addendum-254.pdf) | [Source](R2D/Addendum254.lean) | 22 |
| 255 | [What Does Arithmetic Height Count?](addenda/addendum-255-what-does-arithmetic-height-count.md) | [PDF](pdf/R2D-Addendum-255.pdf) | [Source](R2D/Addendum255.lean) | 30 |
| 256 | [What Forces Equal Replacement Intervals?](addenda/addendum-256-what-forces-equal-replacement-intervals.md) | [PDF](pdf/R2D-Addendum-256.pdf) | [Source](R2D/Addendum256.lean) | 28 |
| 257 | [The Enclosing Origin of the Arithmetic Reference](addenda/addendum-257-the-enclosing-origin-of-the-arithmetic-reference.md) | [PDF](pdf/R2D-Addendum-257.pdf) | [Source](R2D/Addendum257.lean) | 18 |
| 258 | [Enclosing Multiplicity and the Absolute Shtuka](addenda/addendum-258-enclosing-multiplicity-and-the-absolute-shtuka.md) | [PDF](pdf/R2D-Addendum-258.pdf) | [Source](R2D/Addendum258.lean) | 34 |
| | **Total** | | | **206** |

[Canon verification guide](https://github.com/r2dscience/r2d-canon-publication/blob/main/formal-verification.qmd) · [Checksums](SHA256SUMS) · [Previous project](../Addendum250/README.md)

## Check the mathematics

Read the [proof guide](PROOFS.md) for the hypotheses of the main results and the [declaration index](THEOREMS.md) to locate each proof. The papers provide additional mathematical arguments and references. The Lean project is self-contained given the pinned Lean distribution. It uses the standard library and has no external package dependencies.

With Lean 4.19.0, Lake and Python 3.9 or later available, run `lake clean` and `bash verify.sh` from this directory for a fresh check. To run each step individually, use the following commands.

```sh
lake build
python3 verify.py
python3 examples/examples.py
```

The first command builds all eight modules through `R2D.lean`. The second also builds the project, checks each module with warnings treated as errors, regenerates the index and runs each `#print axioms` query in [Audit.lean](Audit.lean). To inspect the queries directly after building, run `lake env lean Audit.lean`. The third command independently enumerates the finite examples using Python's standard library. Leave assertions enabled.

The project includes the [build report](verification/verification.txt), [axiom dependencies](verification/axioms.txt) and [example output](verification/examples.txt). To check the exact distributed files on a system with GNU coreutils, run `sha256sum -c SHA256SUMS` before regenerating outputs. The recorded Lean version string includes the platform.

## Rebuild the PDFs

The manuscripts reference PNG figures for Markdown readers. The PDF renderer uses the corresponding vector figures. Install Pandoc 3, XeLaTeX with the packages in [header.tex](render/header.tex), the fonts Noto Serif, IBM Plex Sans, Latin Modern Math and DejaVu Sans Mono, and the Python packages PyMuPDF and ReportLab. For the cover, set the environment variables `PLEX_REGULAR` and `PLEX_BOLD` to the paths of the regular and bold IBM Plex Sans TrueType files if needed.

```sh
python3 render/render.py
python3 render/volume.py
```

To rebuild one article, pass its number to the first command. The second command assembles all eight PDFs and reads the counts from the verification report. Changes to fonts or typesetting software can affect pagination.

© 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
