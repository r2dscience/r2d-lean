# R²D Addendum 207 — Occupancy Before Observation

*What can an observer read from a succession of closures?*  
Josh E. Baker · December 25, 2026 · Author-approved for canon publication

## Manuscript and proofs

- [Authoritative text in the R²D canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-207-occupancy-before-observation.md) · [Manuscript at verification](text/addendum-207-occupancy-before-observation.md)
- The [proof index](PROOFS.md) maps ten numbered theorems, the corollary and related results to [R2D207.lean](R2D207.lean) and its 13 modules.
- [Build record](verification/run.txt) · [Axiom report](verification/axioms.txt) · [Regression examples](Tests.lean)

The three-orbit example gives two catalogs with identical pair counts and disjoint sets of triangle areas. Their mean areas agree. Recording the mean of the squared areas before the links are lost recovers the entire distribution for the specified pair counts. The [joint comparison](R2D207/Regions.lean) and [variance bound](R2D207/Inference.lean) show what a signed reversal adds under the stated positivity conditions.

## Reproduce the Lean verification

Use Git, Lean via elan and Python 3.10 or later. Keep the supplied manifest. Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. The first build needs access to those external packages. The project contains its own Lean sources and uses the pinned external dependencies.

Run these commands inside the Addendum207 directory.

```sh
lake exe cache get
python3 verify.py
```

On a POSIX shell, `lake exe cache get $(cat imports.txt)` requests only the imported mathlib modules and their dependencies. The full cache is optional. Run Python with assertions enabled. The script builds with warnings treated as errors, checks the mathlib revision, compiles 22 regression examples, audits theorem dependencies and runs the two independent exact arithmetic checks. The optional `--record` flag replaces the copy of the axiom report in the working directory.

To run the Lean steps individually, use the following commands.

```sh
lake --wfail build R2D207
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The report covers 160 named theorems and supporting lemmas, including four adaptations of Addendum 206. The 22 examples are additional checks. The audit matches every named theorem in the source modules with a Lean dependency report. Only `propext`, `Classical.choice` and `Quot.sound` occur across those reports.

## Independent checks

`python3 history_checks.py` enumerates histories, fibers, collisions and selected recovery and error formulas. `python3 checks.py` checks the joint catalogs, diagonal and reversal entries, partial traces, area moments and grid counts. Both use the Python standard library.

The [license](LICENSE) reserves rights to the original work. Lean, mathlib and the other external dependencies retain their own licenses. The supplied SHA256SUMS covers the files as distributed, before any rebuild.
