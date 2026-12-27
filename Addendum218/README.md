# R²D Addendum 218 — When the Moon Returns

*What changes in the enclosing One when the subordinate ones return?*  
Josh E. Baker · December 27, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-218-when-the-moon-returns.md) · [Text at verification](text/addendum-218-when-the-moon-returns.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Axiom audit](verification/axioms.txt) · [Build record](verification/run.txt)

The lunar comparison continues [Addendum 215](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-215-the-form-of-an-orbit.md). The same normalized area that describes one marked orbit can be recovered from two ways of changing it under a common tidal calibration. Knowing that area and three aggregate rates still leaves one freedom in the pairing of the four selected terms. Within the stated model a separate measurement of the dissipated power in either selected pair resolves it. The total dissipated power is insensitive to the exchange.

## Reproduce the results

With Lean 4.19.0, Lake and Python 3.10 or later on your path, run from this directory

~~~sh
python3 verify.py
~~~

The verifier checks SHA256SUMS, copies only source inputs to a temporary directory, builds the six modules with warnings treated as errors, audits all theorem dependencies, and checks the theorem catalogue and regenerated numerical tables. No third-party Lean or Python packages are needed. The pinned toolchain must be installed for an offline run.

To inspect a single stage, use

~~~sh
lake --wfail build R2D218
lake env lean -DwarningAsError=true Audit.lean
python3 checks.py
~~~

The last command rewrites the three numerical CSVs with the same inputs. The verifier does this in its temporary directory. The entry point [R2D218.lean](R2D218.lean) imports the six modules. The audit covers 50 explicit theorems, plus Lean-generated theorem declarations. It permits only the standard foundations propext, Quot.sound and Classical.choice.

## Read the examples

- [Samples](verification/samples.csv) compares common replication with the movement of a single mark.
- [Slopes](verification/slopes.csv) preserves the exact fractions obtained from the printed decimals of the published tidal model.
- [Exchange](verification/exchange.csv) compares those recession contributions with an alternative constructed at one fixed state. The last columns are changes of dissipated power in the two selected pairs.

The paper identifies the assumptions for transferring the count results into measured quantities. The numerical comparison uses publications cited in the manuscript. It does not fit lunar laser ranges or determine the further enclosing occurrence in Part III.

Copyright © 2026 Josh E. Baker. All rights reserved.
