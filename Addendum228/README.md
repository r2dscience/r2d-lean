# R²D Addendum 228 — What Must a Return Renew?

*Continuation of an enclosing comparison and the sign of the background change*  
Josh E. Baker · December 28, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-228-what-must-a-return-renew.md) · [Text at verification](text/addendum-228-what-must-a-return-renew.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Build record](verification/run.txt)

## Principal result

When the same factor carries every viable count into a viable count at the next cut, the count in units of the minimum required for continuation cannot decrease. A repeatable five-switch pattern can still contain a decreasing step.

## Formal verification

This standalone Lean 4.19.0 project contains 91 named theorems in 6 modules. It verifies the minimum required for renewal, both cycle criteria, the square of the complete multiplier and the four- and five-switch classifications.

The distinction between a positive lower bound and an indivisible unit is tested on 3,969 two-type systems. The switch checks cover 4,094 assignments of orientation.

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

Change the number of switches and invert individual splits to compare the floor criterion with the whole-count criterion. Open [example.html](example.html) locally in a browser. The optional command `node verify-example.cjs` exercises the comparison logic using simple control substitutes. Saved results appear in [example.txt](verification/example.txt).

## Scope

Passage to logarithmic coordinates, scaling to an arbitrary real lower bound and the identification of a particular physical requirement are treated in the text.

The dependency audit includes Lean-generated theorem declarations. The count of 91 refers only to named theorems in the listed sources. The accepted foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`.

Copyright © 2026 Josh E. Baker. All rights reserved.
