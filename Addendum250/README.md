# R²D Addendum 250

## The Enclosing Origin of Higher-Dimensional Arithmetic Representations

Josh E. Baker · December 30, 2026 · Author-approved canon publication

[Addendum 250 in the canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-250-the-enclosing-origin-of-higher-dimensional-arithmetic-representations.md) · [Checksums](SHA256SUMS)

[Read the paper](R2D-Addendum-250.pdf) · [Edit the Markdown](addenda/addendum-250-the-enclosing-origin-of-higher-dimensional-arithmetic-representations.md) · [Proof guide](PROOFS.md) · [Theorem index](THEOREMS.md)

The four roots of $x^4=2$ form two pairs under squaring. At 17 both pairs reverse. At 73 all four roots stay fixed. One determinant agrees at both primes. The trace distinguishes them. The paper develops this example into a dimension theorem for independently reversible pairs and explains the arithmetic ingredients needed for a global comparison.

## Verify the mathematics

The Lean project uses Lean 4.19.0 and its bundled standard library. It has no external Lake dependencies. With this toolchain available through elan or on your path, run the following commands from this project directory. The full check also requires Bash and Python 3.9 or newer.

```bash
lake clean
bash verify.sh
```

For the Lean proofs alone, run `lake build`. To read the main theorem statements interactively, open [Bridge.lean](R2D/Bridge.lean) and [Minimum.lean](R2D/Minimum.lean) in a Lean editor. The entry point [R2D.lean](R2D.lean) imports all nine modules.

The full check regenerates the theorem index, [audit commands](checks/Audit.lean) and verification logs. The [audit summary](records/summary.txt) counts 153 public theorem declarations, including supporting lemmas. Six private helpers are excluded. The [per-declaration report](records/axioms.txt) records the output of Lean's `#print axioms`. The [proof guide](PROOFS.md) describes the hypotheses of the declarations. Hypotheses supplied as theorem arguments are distinct from axiom dependencies.

## Repeat the coefficient comparison

The [numerical check](checks/R2D-Quartic-Reciprocity-Check.py) uses exact integers and the Python standard library. It independently calculates the odd coefficients from root counts and Euler factors, from the eta quotient, and from the signed theta sum. It also checks the eight permitted matrices and an example involving a single simultaneous twist at 30 primes.

The [run log](records/numerics.txt) and [10,000 prime rows](records/primes.csv) are included. The CSV columns `fourth_roots` and `square_roots` give counts. The determinant is in `chi4`. To produce a separate CSV, use a new destination filename.

```bash
python3 checks/R2D-Quartic-Reciprocity-Check.py --csv reproduced.csv
```

## Rebuild the paper

The PDF and all figures are supplied. For typesetting, install Pandoc, XeLaTeX with the packages listed in [build.py](typeset/build.py), Liberation Serif, Lato and Latin Modern Math. Run `python3 typeset/build.py` from this folder. The result is written to `build/R2D-Addendum-250.pdf`. The Markdown uses PNG figures and the PDF build uses their vector equivalents. To regenerate the diagrams from their exact permutation data, install Inkscape and DejaVu Sans and run `python3 typeset/figures.py` first.

This paper continues [Addenda 248 and 249](../Addenda248-249/README.md). All Lean declarations needed for this project are included here. The earlier project is not required.

Before regenerating the reports, run `sha256sum -c SHA256SUMS` in this directory to verify the published files. A fresh build may list modules in a different order in `records/build.log`.

© 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
