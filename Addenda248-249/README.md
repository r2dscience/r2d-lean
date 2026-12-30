# R²D Addenda 248 and 249

Josh E. Baker · December 30, 2026 · Author-approved canon publication

[Addendum 248 in the canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-248-arithmetic-reciprocity-before-numerical-multiplicity.md) · [Addendum 249 in the canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-249-irreversible-enclosure-and-reversible-arithmetic.md) · [Checksums](SHA256SUMS)

**[248 — Arithmetic Reciprocity Before Numerical Multiplicity](R2D-Addendum-248.pdf)**  
[Editable source](addenda/addendum-248-arithmetic-reciprocity-before-numerical-multiplicity.md)

**[249 — Irreversible Enclosure and Reversible Arithmetic](R2D-Addendum-249.pdf)**  
[Editable source](addenda/addendum-249-irreversible-enclosure-and-reversible-arithmetic.md)

## Principal result

When transitions depend only on the enclosing classes and allow every choice of representatives, changing the number of realizations within those classes preserves every common reversible reading. Theorem 248.1 proves this without assuming finite or equal class sizes. Theorems 248.3 and 248.4 identify the additional conditions giving the character χ₄. Theorem 249.3 tests for them directly on a finite relation of permitted changes.

See [PROOFS.md](PROOFS.md) for hypotheses, exact names and the boundary between the formal results and the physical interpretations. [THEOREMS.md](THEOREMS.md) lists each declaration and its line number. The [summary](records/summary.txt) counts 151 public theorem declarations, including lemmas, across eight modules. Four additional private lemmas are excluded. This count is a source inventory.

## Reproduce the checks

Use Lean 4.19.0 and the matching Lake, Bash and Python 3.9 or newer. The file [lean-toolchain](lean-toolchain) selects the version for Elan. Lean's standard library suffices. All Python verification scripts use the standard library. A local installation of the toolchain permits offline verification.

From this project directory run

```sh
bash verify.sh
```

This builds [R2D.lean](R2D.lean), regenerates the index and [audit queries](checks/Audit.lean), runs Lean's `#print axioms` on every public theorem, checks the dependency list and independently enumerates partitions for five finite relations. It replaces the local reports in `records/`. For a clean run, use `lake clean` before running the script. No precompiled objects are included.

The individual commands are

```sh
lake build
python3 checks/audit.py
python3 checks/partitions.py
```

The proof audit permits the standard logical principles `propext`, `Classical.choice` and `Quot.sound`. The [complete axiom report](records/axioms.txt) shows exactly which each theorem uses. No declaration depends on `sorryAx` or a project-specific axiom. The external cyclotomic identification and physical inputs are documented in the guide.

## Reproduce the papers

The PDFs are supplied at the root. The Markdown files reference PNG figures in `addenda/figures/Addenda248-249/`. Keep these paths together. The same folder contains scalable copies for print and the SVG sources.

For optional typesetting, install Pandoc 3, XeLaTeX with standard LaTeX packages, Liberation Serif, Lato and Latin Modern Math. Run `python3 typeset/build.py` to recreate both documents under `build/`. A second pass refreshes PDF metadata if prompted by LaTeX. Regenerate the supplied figures only if needed with `python3 typeset/figures.py` using Inkscape and DejaVu Sans. Typesetting is independent of proof checking.

Before regenerating the reports, run `sha256sum -c SHA256SUMS` in this directory to verify the published files. A fresh build may list modules in a different order in `records/build.log`.

© 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
