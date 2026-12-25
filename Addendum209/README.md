# R²D Addendum 209 — Recursive Orbital Replacement and the Hopf Fibration

*What returns after one orbit?*  
Josh E. Baker · December 25, 2026 · Author-approved for canon publication

## Read the addendum

- [Authoritative text in the R²D canon](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-209-recursive-orbital-replacement-and-the-hopf-fibration.md) · [Manuscript at verification](text/addendum-209-recursive-orbital-replacement-and-the-hopf-fibration.md)
- [Proof index](PROOFS.md) for all 15 theorems and both corollaries
- [Lean entry point](R2D209.lean), [regression examples](Tests.lean) and [audit commands](Audit.lean)
- [Build and test record](verification/run.txt) and [theorem dependencies](verification/axioms.txt)

Reversing either recurrence mark changes the first count in the opening example from four to sixteen. Reversing both leaves the entire position record unchanged. A test with a new partner distinguishes the two presentations of that same record. The addendum asks which comparisons the next enclosing boundary must preserve.

Sections 209.2–7 give the counting criterion. Sections 209.8–13 apply it across the completed planar family and identify the ordinary and finer clocks. Sections 209.14–17 count what a shared reference retains and connect the result to the conditional multiplicities of Addendum 208.

## Verify the proofs

Use Git, Lean via elan and Python 3.10 or later. Keep the supplied manifest. The project pins Lean 4.19.0 and mathlib revision `c44e0c8ee63ca166450922a373c7409c5d26b00b`. The first build requires access to these external packages. The project contains its own Lean sources and uses the pinned external dependencies.

Run the following from the Addendum209 directory.

```sh
lake exe cache get
python3 verify.py
```

On a POSIX shell, `lake exe cache get $(cat imports.txt)` requests the imported mathlib modules and their dependencies. The full cache is optional. Run Python with assertions enabled. The script builds with warnings treated as errors, checks the mathlib revision, compiles the examples, audits the theorem declarations and runs two independent enumerations. Passing `--record` replaces the copy of the axiom report in the working directory.

The Lean steps can also be run individually.

```sh
lake --wfail build R2D209
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The recorded build checks 141 named theorem declarations across 11 modules, including intermediate results. All 32 additional regression examples passed. The only logical dependencies in the complete axiom audit are `propext`, `Classical.choice` and `Quot.sound`. The [proof index](PROOFS.md) distinguishes the formal statements from the geometric and physical arguments in the manuscript.

## Independent checks

[checks.py](checks.py) enumerates both finite grids, reduces closed turns and tests the ellipse identities in exact arithmetic. [clock_checks.py](clock_checks.py) checks the opening example, one-mark updates, crossed comparisons, graph counts, retained references and return times. Both scripts use only the Python standard library.

The [license](LICENSE) reserves rights to the original work. External dependencies retain their respective licenses. SHA256SUMS covers the distributed files before any local rebuild.
