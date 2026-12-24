# R²D Formal Foundations · Addendum 195

**What Does the Hopf Fibration Count?**  
Josh E. Baker · 23 December 2026 · Published proof companion

[Proof guide](Report.md) · [Theorem index](Index.md) · [Build record](Verification.txt) · [Audit](audit.txt) · [Canon](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-195-what-does-the-hopf-fibration-count.html) · [Manuscript](text/addendum-195-what-does-the-hopf-fibration-count.md)

## Reproduce the checks

The project pins Lean 4.19.0 and Mathlib v4.19.0. Start in this directory with Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. The first run needs network access for the toolchain, dependencies and Mathlib cache.

```sh
python3 verify.py --get-cache
```

For later runs with the dependencies already available, use `python3 verify.py`. The supplied verification record used a clean project directory with matching dependencies already available via Lake package overrides. The source archive omits the compiler and downloaded packages.

To run individual stages after dependency setup, use

```sh
lake --wfail build R2D195
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
python3 checks.py
```

The full verifier also compares the output with the saved audit, theorem index, exact arithmetic checks and companion checksums. It checks the supplied snapshot. After editing a proof, the individual commands let you test the revised source independently of those records.

## What was checked

- Eleven source modules contain 68 named theorems, including intermediate lemmas. The [proof guide](Report.md) connects them to the five numbered theorems, two corollaries and opening lemma of Addendum 195.
- [Tests.lean](Tests.lean) checks 26 examples. [Audit.lean](Audit.lean) inspects 109 project theorem declarations, including generated helpers. The only transitive axiom dependencies are `propext`, `Quot.sound` and `Classical.choice`. The build uses no proof placeholders or additional axioms.
- [checks.py](checks.py) independently enumerates finite comparison tables and tests signed windings, distinct collections, coprime sizes and two-stage counts using exact arithmetic. See [checks.txt](checks.txt) for the ranges and totals.
- Theorem 195.4 is checked in explicit disk coordinates. Lean derives the integer degree equation from the continuous unordered families and constructs distinct readings for every admissible size. The geometric interpretation of these coordinates is in the manuscript.

## Provenance

[Comparison.lean](R2D195/Comparison.lean) adapts 16 named theorems from the preliminary R²D study of the Hopf fibration. The remaining modules add 52 results. The earlier study used an integer winding equation as a hypothesis for its arithmetic tests. The present proof derives that equation for arbitrary signed input and output transitions. [R2D195.lean](R2D195.lean) imports every module. This project requires no earlier R²D source tree.

© 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
