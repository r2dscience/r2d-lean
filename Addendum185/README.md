# R²D Formal Foundations · Addendum 185

**Recursive Replacement, Finite Resolving Power, and the Two Readability Horizons**

Lean research companion · December 22, 2026  
Software and addendum by Josh E. Baker · R²D canon by Josh E. Baker and Julie A. Ellsworth  
All rights reserved. See [LICENSE](LICENSE).

[Read Addendum 185](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-185-recursive-replacement-finite-resolving-power-and-the-two-readability-horizons.html) · [Text in this repository](Results.md) · [Guide by section](Theorems.md) · [Theorem index](Index.md) · [Verification record](Verification.txt)

## What the proofs establish

Recognizing the first completion of an interval requires the intermediate positions to remain distinct if a common permitted step preserves equality of complete records. The two trials use the same number of positions separately. For positive counts $d$ and $r$ in one common comparison, let $H=\ln(d/r)$. The first completed step at or beyond the larger count determines the finish in each trial. The least common allowance of positions, including the origin, is

$$
K_{\min}=1+\left\lceil e^{|H|}\right\rceil.
$$

At a ratio of two to one, three positions suffice. At three to one, four are required. Reversing the two counts exchanges the roles of the trials.

The equivalence in §185.7 quantifies over all external sequences of positive count pairs. It uses the attained classes of a nested comparison as the available positions. A single divergent sequence can exceed a growing allowance. An allowance that grows with the source can also keep both trials possible.

The recovery test in §185.8 is separate. A failed direct trial can leave an answer recoverable from the allowed pairs or another retained reading. The proof treats equality of readings on the admitted domain. Applications to physical horizons need calibration, physical access to the proposed comparisons and evidence of two compatible realizations with identical surviving records and distinct missing readings.

## Files and provenance

- [Addendum185.lean](R2DProofs/Addendum185.lean) contains ten new theorems on the endpoint counts, minimum allowance and common bound.
- [Recovery185.lean](R2DProofs/Recovery185.lean) contains ten new theorems on determining the two answers from the complete record, including the switch examples.
- The [published ReplacementClosure project](https://github.com/r2dscience/r2d-lean/tree/1a46306c1eff48e4e1b8e221d9d8ca130a8a1f5e/ReplacementClosure) supplies the earlier counted comparison results. The [project imports](R2DProofs.lean) include those modules, six modules from [Part I](../PartI/README.md) and all supporting R²D proofs for this comparison. The [index](Index.md) lists the 20 theorems in the two files above and 121 supporting results in eleven further modules.
- [Tests.lean](Tests.lean) contains twelve separate checks. They cover the latch, cycle counts, successive splitting, the finite wheels, span and ratio examples, growing allowance and the switch records.
- [Audit.lean](Audit.lean) inspects project declarations and transitive proof dependencies. The [local audit](audit.txt) covered 721 theorem declarations across 37 modules including the root, dependencies and compiler-generated helpers. The audit permits only propext, Quot.sound and Classical.choice and rejects project logical axioms.

## Reproduce the local checks

This directory is a standalone Lake project. Lean and mathlib are pinned to 4.19.0. With Elan, Git and Python 3.10 or later installed, run this command from the repository root.

```sh
python3 Addendum185/verify.py --get-cache
```

The verifier builds both libraries, runs the examples, checks the theorem index and source links and compares the audit with the saved report. Omit `--get-cache` when matching dependencies are available. For direct use from this directory, the equivalent Lean commands are

```sh
lake exe cache get
lake --wfail build R2DPartI R2DProofs
lake env lean -DwarningAsError=true Tests.lean
lake env lean -DwarningAsError=true Audit.lean
```

The first command fetches the dependency cache. The [recorded clean build](Verification.txt) used matching local package paths. Compiled objects, mathlib and other third-party packages are excluded. With GNU coreutils, check the supplied files from this directory using `sha256sum -c SHA256SUMS`.

AI assisted with formalization, documentation and testing.
