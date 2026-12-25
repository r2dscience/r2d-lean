# R²D Addendum 206 — π Before Geometry

*Which reciprocal exchange selects the circle?*  
Josh E. Baker · 25 December 2026 · Author-approved for canon publication

## Where to begin

- [Read Addendum 206 in the canon](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-206-pi-before-geometry.html).
- Read the [manuscript](text/addendum-206-pi-before-geometry.md) or the [print edition](text/R2D-Addendum-206-Pi-Before-Geometry.pdf). Keep the PNG beside the Markdown file.
- The [proof index](PROOFS.md) maps the mathematical claims to the Lean files. [Identification.lean](R2D206/Identification.lean) contains the two combined results.
- The [build and arithmetic record](verification/run.txt) and [axiom report](verification/axioms.txt) describe the enclosed source. The audit covers 113 named theorem declarations in ten modules, including the supporting lemmas. The [tests](Tests.lean) are separate.

## Reproduce the verification

Use Git, Lean through elan, and Python 3.10 or newer with assertions enabled. Run the commands in the directory containing this file. The initial setup needs access to the Lean toolchain and the pinned packages. The project specifies Lean 4.19.0 and mathlib commit `c44e0c8ee63ca166450922a373c7409c5d26b00b`. Keep the supplied manifest.

```sh
lake exe cache get
python3 verify.py
```

The cache command downloads compiled mathlib artifacts. On a POSIX shell the smaller `lake exe cache get $(cat imports.txt)` requests the imported modules and their dependencies. The full cache is optional. The verification command builds the package with warnings treated as errors, checks the mathlib revision, runs ten regression examples, compares every name in the source with Lean's axiom report and runs the two exact arithmetic checks. A new report goes to standard output. The optional `--record` flag also replaces the local copy of `verification/axioms.txt`.

For Lean alone, use the following commands.

```sh
lake --wfail build R2D206
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The numerical checks use only the Python standard library. Run `python3 count_checks.py` for the binary intervals and `python3 checks.py` for the mixed comparisons, reference matrices and polygon bounds. Both use exact arithmetic before converting endpoints to outward-rounded decimals.

## Scope

The count recurrence defines a common real number by nested rational bounds. Identifying it with π uses the Wallis product. The second construction begins with two bounded signed readings, a closed convex comparison domain, its stated symmetries and a nontrivial reversible change preserving pools and fixing the specified unequal mixture. Lean derives the transformation and the domain and equates its measure with the count limit. The physical interpretation of occupancy is an R²D claim in the manuscript. The rational polygons illustrate finite resolution. Their area argument is given in the text.

## Print sources

The optional print scripts are independent of the proof build. They use Pandoc, Tectonic, Python, PyMuPDF, ReportLab and DejaVu Sans on Linux. Run them from this directory. The last command regenerates the PDF under `text/`. The supplied print layout expects one page per numbered section.

```sh
python3 typeset.py
tectonic --keep-logs proof.tex
python3 finish.py
```

Copyright © 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE). Mathlib and Lean are fetched separately.
