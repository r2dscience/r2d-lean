# R²D Addendum 232 — What Must a Fixed Area Distinguish?

*Complementary completion, background growth and cosmological area*  
Josh E. Baker · December 28, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-232-what-must-a-fixed-area-distinguish.md) · [Text at verification](text/addendum-232-what-must-a-fixed-area-distinguish.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Build record](verification/run.txt)

## Principal result

In the restricted renewal of Addendum 231, four fixed marks and the current label suffice for every subsequent report even as the background doubles. Requiring complementary completion of an opening of length $m$ distinguishes $2^m$ beginnings with the same background history. A single selected position requires at least $2^m$ positions. If all joint binary assignments are permitted, $m$ positions suffice and are necessary.

## Formal verification

This standalone project uses Lean 4.19.0 and its standard library. The five modules contain 68 named theorems. Independent checks cover 32,193 future reports and 349,525 completion tests.

[Independent calculations](checks.py) · [Checked examples](verification/checks.csv) · [Verification script](verify.py) · [Checksums](SHA256SUMS)

## Verify the project

Use Python 3.10 or later and the Lean toolchain specified in [lean-toolchain](lean-toolchain). From this folder run

```sh
python3 verify.py
```

The verifier checks SHA-256 digests, copies the project inputs into a fresh temporary directory, builds all modules with warnings treated as errors, audits theorem dependencies and matches the source index. It also runs [checks.py](checks.py) with exact finite comparisons and compares the results with the included records.

To run only the Lean build and dependency check, use

```sh
lake --wfail build
lake env lean -DwarningAsError=true Audit.lean
```

## Scope

The finite theorems use counts in a common unit. The manuscript evaluates the logarithms and the isotropic square-root relation. The physical identification of the receiving background, the area unit and the allowable spatial configurations requires independent evidence.

The dependency audit includes Lean-generated theorem declarations. The count of 68 refers only to named theorems in the listed sources. The accepted foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`.

Copyright © 2026 Josh E. Baker. All rights reserved.
