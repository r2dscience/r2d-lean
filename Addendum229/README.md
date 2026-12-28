# R²D Addendum 229 — Does the Background Count the Returns?

*Exact retention, interchangeable passages and the calibration of a return count*  
Josh E. Baker · December 28, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-229-does-the-background-count-the-returns.md) · [Text at verification](text/addendum-229-does-the-background-count-the-returns.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Build record](verification/run.txt)

## Principal result

At eight switches, a background count of 20 can reach 80 in either two or three returns. In the specified family of split comparisons, eight is the smallest fixed ensemble permitting equal products with different tallies.

## Formal verification

This standalone Lean 4.19.0 project contains 89 named theorems in 7 modules. It verifies finite phase readings, the eight-switch threshold, the sharp midpoint bound, repeated substitution and the calibration criterion in additive coordinates.

The calculation checks 8,191 mixtures of the two complete passages and 349,524 arrangements for the completion test. The physical interpretation of the return unit is specified separately.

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

Substitute passages of lengths two and three. Compare midpoint answers and complete the same final test. Open [example.html](example.html) locally in a browser. The optional command `node verify-example.cjs` exercises the comparison logic using simple control substitutes. Saved results appear in [example.txt](verification/example.txt).

## Scope

The last two modules state the ordered additive laws and the Archimedean and division hypotheses used in the proofs. The interpretation of that coordinate as a logarithm and the physical identification of a switch comparison are supplied in the text.

The dependency audit includes Lean-generated theorem declarations. The count of 89 refers only to named theorems in the listed sources. The accepted foundational dependencies are `propext`, `Quot.sound` and `Classical.choice`.

Copyright © 2026 Josh E. Baker. All rights reserved.
