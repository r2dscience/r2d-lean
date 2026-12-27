# R²D Addendum 214 — What Must Occur Together?

*I could give you any two returns. Why did I refuse the third?*  
Josh E. Baker · December 26, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-214-what-must-occur-together.md) · [Text at verification](text/addendum-214-what-must-occur-together.md) · [Proof index](PROOFS.md) · [Build record](verification/run.txt) · [Axiom audit](verification/axioms.txt)

The comparison distinguishes three kinds of agreement. A reading may recover the same number of attachments, the same number of occurrences of each joint state, or the same correspondence among complete returns. The examples R and S show why these tests differ.

## Inspect the result

- [Results.lean](R2D214/Results.lean) specializes the general theorems to the catalogue. Start with `free_profiles`, `paired_profiles`, `half_iff`, `at_117` and `optimal`.
- [Matching.lean](R2D214/Matching.lean) supplies the completion theorem for arbitrary subsets of an even number of marked places. A Boolean list identifies the places that are prescribed. The permutation in `Paired` witnesses the pairing. The original ordered list of marks stays fixed.
- [Joint.lean](R2D214/Joint.lean) and [Order.lean](R2D214/Order.lean) prove the two converse examples. In the second, even equal counts of all four joint states permit an assignment with no complementary matching.
- [Returns.csv](verification/Returns.csv) lists all 232 distinct marked cycles. Each partner column is a witness at a given beginning. The identifiers are one-based. [Profiles.csv](verification/Profiles.csv) lists all 465 count triples and witnesses for the variable row.

## Reproduce

The project uses Lean 4.19.0, Lake and the Lean standard library. Python 3.10 or later suffices for the separate checks. No Mathlib, nonstandard Python package or generated theorem input is required. From this directory, with the pinned Lean toolchain available, run

~~~sh
python3 verify.py
~~~

The verifier checks the package hashes and copies the Lean sources into an empty temporary directory. It builds with warnings treated as errors, audits every theorem in the nine modules, accounts for all explicit theorem declarations and compares both regenerated CSV files byte for byte. The independent Python calculation enumerates eight-position state words, while Lean enumerates starting assignments and change words. The general proof for arbitrary choices of positions is in Lean.

To run the parts directly, use

~~~sh
lake --wfail build R2D214
lake env lean -DwarningAsError=true Audit.lean
python3 checks.py
~~~

The last command regenerates the two CSV files. [R2D214.lean](R2D214.lean) imports the full development. The declarations in the proof index include the private helpers. The total in the audit also counts Lean-generated declarations. The allowed axiom dependencies are propext, Quot.sound and Classical.choice. The finite decisions use kernel reduction.

## Interpretation

The rule requiring the second row to split into complementary pairs is an independently specified condition of the example. Its partners are free to vary with the whole assignment. The observation compares which choices can be completed. A comparison of their frequencies or the number of completions asks a different question. No identification with actual muscle kinetics is assumed. The threshold at 117 applies to exact agreement in this model.

Manuscript and software © 2026 Josh E. Baker. R²D canon by Josh E. Baker and Julie A. Ellsworth. All rights reserved.

