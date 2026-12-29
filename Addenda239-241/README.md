# Gravitational Area and the Unreadability of Its Recurrence

**R²D Addenda 239–241** · Josh E. Baker · December 28, 2026  
Author-approved for canon publication

[Proof guide](PROOFS.md) · [Theorem index](THEOREMS.md) · [Axiom audit](verification/axioms.txt) · [Verification record](verification/clean-run.txt) · [Independent checks](verification/examples.txt)

Four local closures and a fourfold change in multiplicity can accompany one enclosing occurrence or two. Both passages admit every final realization. One observation at the second closure distinguishes them.

**Theorem 241.4.** Under the stated replacement law, with fixed branching, a readable local tally and a readable nonzero area change, the directed recurrence is recoverable exactly when the geometric mean of the identification multiplicities is recoverable.

The whole-count proof compares products by integer powers before any area calibration. The proof guide identifies the input from Addendum 208, the real analysis and the physical assumptions separately.

## One argument across three addenda

| Addendum | Canon | Text at verification | Lean modules |
|:---|:---|:---|:---|
| 239 · Continuous Gravitational Geometry from Discrete Multiplicity | [Manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-239-continuous-gravitational-geometry-from-discrete-multiplicity.md) | [Copy](text/addendum-239-continuous-gravitational-geometry-from-discrete-multiplicity.md) | [Area](lean/Area.lean) |
| 240 · The Distinction That Gravitational Quantization Must Preserve | [Manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-240-the-distinction-that-gravitational-quantization-must-preserve.md) | [Copy](text/addendum-240-the-distinction-that-gravitational-quantization-must-preserve.md) | [Renewal](lean/Renewal.lean) · [Partitions](lean/Partitions.lean) |
| 241 · Gravitational Area and the Unreadability of Its Recurrence | [Manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-241-gravitational-area-and-the-unreadability-of-its-recurrence.md) | [Copy](text/addendum-241-gravitational-area-and-the-unreadability-of-its-recurrence.md) | [Readability](lean/Readability.lean) · [ExactMean](lean/ExactMean.lean) · [Gains](lean/Gains.lean) · [Passages](lean/Passages.lean) |

**239**  Admitting all pairs at a new threshold changes a whole count. In the limiting family of Addendum 208, adjacent ratios can approach one from above, and a doubling can be divided into arbitrarily many equal logarithmic increments.

**240**  The same local choices can supply either ordered histories or their totals. At fixed branching, the receiving multiplicity repeats a common factor exactly when the mean number of continuation pairs identified as one stays the same.

**241**  The exact integer proof is in [ExactMean](lean/ExactMean.lean). [Passages](lean/Passages.lean) joins it to the complete record criterion and checks both schedules for every final realization.

The seven modules contain 130 named theorems. [Theorem data](verification/theorems.csv) · [Verification script](verify.py) · [Checksums](SHA256SUMS)

## Check the proofs and finite examples

Use Python 3.10 or later and Lean 4.19.0 with Lake. The pinned Lean toolchain includes all imported libraries. No external Lean packages or Python packages are needed for verification. Run these commands from the directory containing this file.

~~~sh
python3 verify.py --numerical
~~~

The verifier checks SHA-256 digests, copies the Lean sources into a clean temporary directory, builds with warnings treated as errors, runs the axiom audit, compares the named theorems with their inventory and reproduces the finite examples. It prints **PASS** on success. Omitting `--numerical` skips only the Python calculations. The independent examples can also be run with `python3 checks/reproduce.py`. To inspect just the formal development, run the following commands.

~~~sh
cd lean
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
~~~

See [PROOFS.md](PROOFS.md) for the mathematical hypotheses and the limits of the formalization. The [inventory](verification/theorems.csv) lists all **130 named theorems** with their source lines and axiom dependencies. [Build output](verification/build.txt), [full axiom audit](verification/axioms.txt) and [finite checks](verification/examples.txt) are included.

## Scope and credit

The canonical text is maintained in [R²D Canon and Addenda](https://github.com/r2dscience/r2d-canon-publication) by Josh E. Baker and Julie A. Ellsworth. The text directory preserves a copy of the manuscripts and figures at verification. The numerical checks are separate from the formal theorems. The physical identification of one enclosing occurrence remains an input.

Software and formalizations © 2026 Josh E. Baker. All rights reserved.
