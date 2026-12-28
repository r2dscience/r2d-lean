# R²D Addendum 231 — When Must the Background Increase?

*Required distinctions, permitted renewals and the necessity of nonreciprocity*  
Josh E. Baker · December 28, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-231-when-must-the-background-increase.md) · [Text at verification](text/addendum-231-when-must-the-background-increase.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Build record](verification/run.txt)

## Principal result

A positive increment is necessary when every successful permitted uniform reading has fewer labels than the first reading. If nondecreasing steps can be freely composed along the indicated paths, sustained necessity in a finite comparison is equivalent to the absence of a reachable cycle of unit steps.

## Formal verification

This standalone Lean 4.19.0 project contains 60 named theorems in 4 modules. It verifies the optimal label count, the eight-case example, the weighted matching criterion, the two renewal maps and the finite cycle criterion.

The independent enumeration tests 74,954 permitted-pair tables through four rows and four columns. The five projects for Addenda 227–231 contain 315 distinct public theorems in 23 modules.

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

Change the required answer or admit another reading of the same eight triples. Compare the successful group sizes. Open [example.html](example.html) locally in a browser. The optional command `node verify-example.cjs` exercises the comparison logic using simple control substitutes. Saved results appear in [example.txt](verification/example.txt).

## Scope

The formalization uses a strict or unit mark for each step of the last theorem. The logarithmic bound follows in the text. The identification of the admissible comparison in muscle and the physical conditions that sustain it require independent evidence.

The dependency audit includes Lean-generated theorem declarations. The count of 60 refers only to named theorems in the listed sources. The accepted foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`.

Copyright © 2026 Josh E. Baker. All rights reserved.
