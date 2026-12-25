# R²D Addendum 208 — Multiplicity Before Gravitational Area

*When does the shell count also measure gravitational support?*  
Josh E. Baker · December 25, 2026 · Author-approved for canon publication

## Read the addendum

- [Authoritative text in the R²D canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-208-multiplicity-before-gravitational-area.md) · [Manuscript at verification](text/addendum-208-multiplicity-before-gravitational-area.md)
- [Proof index](PROOFS.md) maps the 15 numbered theorems, the corollary and the opening count to the 15 modules imported by [R2D208.lean](R2D208.lean).
- [Build and test record](verification/run.txt), [dependency audit](verification/axioms.txt) and [regression examples](Tests.lean).

The shell result is a limit of exact counts between consecutive thresholds. The completion result counts replacements with the rest of a record fixed. A common calibration requires the same mean fraction of available replacements at every gap. The final section identifies the additional conditions needed to read that fraction in a static spherical comparison.

## Reproduce the Lean verification

Use Git, Lean via elan and Python 3.10 or later. Keep the supplied manifest. Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b` are pinned. The first build needs access to those external packages. The project contains its own Lean sources and uses the pinned external dependencies.

Run these commands inside the Addendum208 directory.

```sh
lake exe cache get
python3 verify.py
```

On a POSIX shell, `lake exe cache get $(cat imports.txt)` requests only the imported mathlib modules and their dependencies. The full cache is optional. Run Python with assertions enabled. The script builds with warnings treated as errors, checks the mathlib revision, compiles 28 regression examples, audits theorem dependencies and runs the two independent exact arithmetic checks. The optional `--record` flag replaces the copy of the axiom report in the working directory.

To run the Lean steps individually, use the following commands.

```sh
lake --wfail build R2D208
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The build audited 194 named theorem and lemma declarations. The 28 examples are additional checks. Only `propext`, `Classical.choice` and `Quot.sound` occur in the theorem dependency reports. Consult the [proof index](PROOFS.md) for the precise role of the lattice estimates and physical premises.

## Independent checks

[checks.py](checks.py) compares exact integer counts with enumeration, checks shell products and sign comparisons, and generates the convergence table. [clock_checks.py](clock_checks.py) checks the 26-label opening, the two-boundary construction, the completion criterion over 255 nonempty joint domains, and exact tick interpolation. Both use the Python standard library.

The [license](LICENSE) reserves rights to the original work. External dependencies retain their respective licenses. The supplied SHA256SUMS covers the files as distributed before any rebuild.
