# R²D Addendum 227 — Which End of a Passage Is Later?

*Common orientation, opposed occurrence counts and the assignment of chronology*  
Josh E. Baker · December 28, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-227-which-end-of-a-passage-is-later.md) · [Text at verification](text/addendum-227-which-end-of-a-passage-is-later.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Build record](verification/run.txt)

## Principal result

Simultaneous reversal preserves the comparisons of Addendum 226. Under Postulate 5, a whole background count required at an intermediate cut can distinguish two chronologies even when both give whole counts at the endpoints.

## Formal verification

This standalone Lean 4.19.0 project contains 30 named theorems in 3 modules. It verifies simultaneous reversal, the endpoint and intermediate-cut criteria, repeated whole-count solutions and the bound at a marked end.

The order test uses the directional assignment of the Second Law. Independent checks cover 228,528 comparisons of two consecutive segments.

[Interactive comparison](example.html) · [Checked examples](verification/checks.csv) · [Independent calculations](checks.py) · [Verification script](verify.py) · [Checksums](SHA256SUMS)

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

## Interactive comparison

Choose the two segment ratios and the marked count. Compare both chronological assignments at every cut. Open [example.html](example.html) locally in a browser. The optional command `node verify-example.cjs` exercises the comparison logic using simple control substitutes. Saved results appear in [example.txt](verification/example.txt).

## Scope

The logarithmic interpretation, the strict reference result of Addendum 226 and the physical identification of an enclosing background are used in the text.

The dependency audit includes Lean-generated theorem declarations. The count of 30 refers only to named theorems in the listed sources. The accepted foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`.

Copyright © 2026 Josh E. Baker. All rights reserved.
