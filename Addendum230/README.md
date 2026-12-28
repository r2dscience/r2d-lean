# R²D Addendum 230 — What Survives the Same Background Increase?

*Common distinctions, uniform realization and the finite multiplicity of four switches*  
Josh E. Baker · December 28, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-230-what-survives-the-same-background-increase.md) · [Text at verification](text/addendum-230-what-survives-the-same-background-increase.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Build record](verification/run.txt)

## Principal result

The occupied positions of a joint table determine which answers remain readable in both classifications. Five four-switch comparisons give the same ratio of 9/4 and attain every possible maximum from one through four common answers.

## Formal verification

This standalone Lean 4.19.0 project contains 45 named theorems in 3 modules. It verifies the component criterion for common answers, the group-size bounds, unrestricted regrouping and all five joint tables.

The checks include 3,042 comparisons of answer profiles and initial group sizes. Identifying the ratio with a realized loss requires the additional correspondence specified in the manuscript.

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

Select each joint realization and inspect the components of its 36 by 16 table. Open [example.html](example.html) locally in a browser. The optional command `node verify-example.cjs` exercises the comparison logic using simple control substitutes. Saved results appear in [example.txt](verification/example.txt).

## Scope

The unrestricted arithmetic of the group sizes is formalized separately from the test of permitted incidence in Addendum 231. The physical assignment of native multiplicities to leg counts and of group sizes to the receiving background remains an independent requirement.

The dependency audit includes Lean-generated theorem declarations. The count of 45 refers only to named theorems in the listed sources. The accepted foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`.

Copyright © 2026 Josh E. Baker. All rights reserved.
