# R²D Addendum 263 — Geometry Before Observation

**Josh E. Baker · 31 December 2026 · Educational addendum**

[Canon source](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-263-geometry-before-observation.md) · [Web edition](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-263-geometry-before-observation.html) · [Illustrated manuscript](addenda/addendum-263-geometry-before-observation.md) · [Proof guide](PROOFS.md)

How many observations does it take to establish that exactly two of four places can be filled in six ways? We can count the possibilities before taking any pictures. The six figures carry that distinction from a binomial count through a finite ruler, a clocked exchange and a phase-sensitive detector record.

[Figure 5 · Geometry Before Observation](addenda/figures/Addendum263/R2D-05-Geometry-Before-Observation.png) · [All six figures](addenda/figures/Addendum263) · [Counting notes](Notes/Counting-notes.txt) · [Alt text](Notes/Alt-text.txt)

## Formal results

Lean 4.19.0 checks **112 named theorems and supporting lemmas** across two projects. All seven modules were compiled with warnings treated as errors. Each named result was audited for axiom dependencies. The allowed set comprises only Lean’s standard propext, Classical.choice and Quot.sound.

| Project | Results | Index | Checks | Axioms |
| --- | ---: | --- | --- | --- |
| Finite counts and observations | 64 | [Declarations](THEOREMS.md) | [Record](verification/verification.txt) | [Audit](verification/axioms.txt) |
| Real analysis and grid comparison | 48 | [Declarations](Analysis/THEOREMS.md) | [Record](Analysis/verification/verification.txt) | [Audit](Analysis/verification/axioms.txt) |

The finite project uses just the Lean standard library. The [real analysis](Analysis/README.md) uses the same pinned Mathlib revision as Addendum 198. The [independent enumeration](checks/record.py) uses Python’s standard library and checks the six illustrations against the examples.

## Reproduce the verification

Start in this directory with the pinned toolchain, Lake and Python 3.10 or later. The first command checks the supplied files before regenerating any verification records.

```sh
sha256sum -c SHA256SUMS
bash verify.sh
```

For the remaining 48 declarations, keep the finite build in place and follow [the analytic instructions](Analysis/README.md#reproduce). The final module imports both projects to verify the real threshold for the exact finite grids.

The geometric interpretation, exchange schedule, measurement boundary and coherent-addition model are explicit in [the guide](PROOFS.md). The detector screen is simulated. The proof counts include intermediate lemmas and do not count Python checks as theorems.
