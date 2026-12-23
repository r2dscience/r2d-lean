# R²D Formal Foundations · Addendum 192

**When Do Two Rulers Count as One?**  
Josh E. Baker · 23 December 2026 · Published proof companion

[Canon](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-192-when-do-two-rulers-count-as-one.html) · [Proof guide](Report.md) · [Theorem index](Index.md) · [Build record](Verification.txt) · [Audit](audit.txt) · [Manuscript](text/addendum-192-when-do-two-rulers-count-as-one.md)

## Reproduce the checks

The project pins Lean 4.19.0 and Mathlib v4.19.0. Start in this directory with Git, [Elan](https://github.com/leanprover/elan) and Python 3.10 or later. The first run needs network access for the toolchain, dependencies and Mathlib cache.

```sh
python3 verify.py --get-cache
```

For later runs with the dependencies already available, use `python3 verify.py`. The supplied verification record used a clean project directory with matching dependencies already available via Lake package overrides. The source archive omits the compiler and downloaded packages.

To run individual stages after dependency setup, use

```sh
lake --wfail build R2D192
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
python3 checks.py
```

The full verifier also compares the output with the saved audit, theorem index, exact arithmetic checks and companion checksums. It checks the supplied snapshot. After editing a proof, the individual commands let you test the revised source independently of those records.

## What was checked

- Nine source modules contain 99 named theorems. Ten are adapted from Addendum 190. The other 89 include intermediate lemmas, examples and results developed for this investigation. The manuscript has six numbered theorems, two corollaries and an opening lemma.
- [Tests.lean](Tests.lean) checks 19 examples separately. [Audit.lean](Audit.lean) inspects all 126 project theorem declarations, including Lean-generated helpers. The only transitive axiom dependencies are `propext`, `Quot.sound` and `Classical.choice`. No extra logical axioms or proof placeholders are used.
- [checks.py](checks.py) enumerates all nested readings on labeled domains of sizes one through six. It uses exact products of rational numbers for sums of logarithms. See [checks.txt](checks.txt) for the totals and the larger examples.
- The area interpretation is an explicit hypothesis in `R2D192.area_from_contrast`. Lean checks the implication in both directions under the stated assumptions. The physical applicability of that identification remains open.

## Provenance

[Background.lean](R2D192/Background.lean) adapts the logarithmic calibration and response results from `R2D190.Calibration` and `R2D190.Response` at revision `10b0ef2f7f8da969faf6864f707932d3b412e0e0`. This companion builds without a separate Addendum 190 project. [R2D192.lean](R2D192.lean) imports every companion module.

© 2026 Josh E. Baker. All rights reserved. See [LICENSE](LICENSE).
