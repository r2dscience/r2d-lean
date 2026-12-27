# R²D Addendum 215 — The Form of an Orbit

*How much of an ellipse can I recover without measuring a distance?*  
Josh E. Baker · December 26, 2026 · Author-approved for canon publication

[Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-215-the-form-of-an-orbit.md) · [Text at verification](text/addendum-215-the-form-of-an-orbit.md) · [Proof guide](PROOFS.md) · [Theorem index](verification/theorems.csv) · [Build record](verification/run.txt) · [Axiom audit](verification/axioms.txt)

The four samples in Addendum 209 give an effective fraction of $32/41$. The ratio of the semiaxes is $4/5$. Section 215.6 shows why sampling the clock at four places and integrating the clock between marks give different answers. Section 215.8 recovers the normalized area and relative radii from a complete record of time and direction at the focus, with a test of whether the proposed ellipse fits the record.

## Inspect the result

- [Pairing](R2D215/Pairing.lean) and [Refinement](R2D215/Refinement.lean) count agreements and resolve cells. The theorem `two_shares` recovers the two complementary shares from ordered sums and differences.
- [Inverse](R2D215/Inverse.lean) characterizes exact finite realizations. The theorem `finite_inverse_iff` gives a square test and `recover_phase_and_factor` recovers the normalized phase counts and coefficient.
- [Clock](R2D215/Clock.lean) shows how registered reciprocal profiles select a clock at fixed total. The two explicit clocks have identical totals and opposite end assignments.
- [Area](R2D215/Area.lean) proves the cleared local weight identity, the criterion for equality under an inverse split and the arithmetic of the four-sample correction.
- [Shells](R2D215/Shells.lean) gives the obstruction to a common scaling at two shared radii. [Returns](R2D215/Returns.lean) proves that the ordinary marks and a terminal weighted total can agree while the number of complete returns differs.

Lean verifies the finite statements. The manuscript gives the analytic proofs and describes the physical assumptions needed to interpret the readings. The [proof guide](PROOFS.md) maps individual results to the source.

## Reproduce

With Lean 4.19.0, Lake and Python 3.10 or later available, run from this directory

~~~sh
python3 verify.py
~~~

The verifier checks the package hashes and builds the seven modules in a fresh temporary directory with warnings treated as errors. The audit includes all 68 public theorems, 17 private helpers and Lean-generated theorem declarations. The permitted dependencies are propext, Quot.sound and Classical.choice. The verifier matches the theorem index and checks three regenerated numerical tables. It uses only the Lean and Python standard libraries.

To run the parts directly, use

~~~sh
lake --wfail build R2D215
lake env lean -DwarningAsError=true Audit.lean
python3 checks.py
~~~

The last command writes the three tables to the verification directory. [Phase samples and intervals](verification/sample-and-bin.csv) compares the two limiting procedures. [Clock intervals](verification/clock-bins.csv) compares the Kepler clock (+1) with the exchanged clock (−1). [Mercury](verification/mercury-model.csv) reports model contrasts using the nominal elements in (210.29). No new observational data were fitted.

The source manifest covers the project files and verification records. The numerical comparison allows relative tolerance 1e-11 and absolute tolerance 1e-12 for floating-point results. Integer and rational assertions in the checks are exact.
