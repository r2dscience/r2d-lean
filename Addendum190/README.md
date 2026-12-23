# The Common Reference and the Gravitational Factor of Four

**R²D Formal Foundations · Addendum 190**  
Josh E. Baker · December 23, 2026

[Canon chapter](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-190-the-common-reference-and-the-gravitational-factor-of-four.html) · [Proof guide](Report.md) · [Theorem index](Index.md) · [Verification record](Verification.txt) · [Axiom audit](audit.txt)

The comparison asks whether the mean score changes when one triple of marks is reversed and the reference stays fixed. Counting nine ordered pairs gives the difference directly. With any balanced table, equal pooling over all three placements gives the same difference. Separate equality at each placement also constrains the entries of the table.

The project proves the opening lemma and the five numbered mathematical theorems of the addendum and includes exact examples. Physical inputs to the de Sitter calculation are explicit parameters and hypotheses. No theorem asserts that a horizon admits the proposed switch comparison.

## Verification

Install Elan, Git and Python 3.10 or later. From this directory run

~~~sh
python3 verify.py --get-cache
~~~

The toolchain and manifest pin Lean 4.19.0 and Mathlib v4.19.0. The first run requires access to the dependency sources and build cache. With dependencies available, run the same checks using

~~~sh
python3 verify.py
~~~

Matching local Lake package directories are supported by passing --packages with a Lake package override JSON file. The verification record used that option. The stand-alone finite checks use only the Python standard library and run offline with

~~~sh
python3 checks.py
~~~

## What the verifier checks

The verifier builds the ten proof modules under R2D190, checks [18 examples](Tests.lean) with warnings treated as errors, re-runs the dependency audit, checks the inventory of 102 named theorems and compares the exact finite output with [checks.txt](checks.txt). It also checks the distributed file hashes. The [audit program](Audit.lean) includes the helper theorems that Lean generates during compilation.

The proof of the quadratic law is [here](R2D190/Extension.lean). The separate proof of the logarithmic law is [here](R2D190/Calibration.lean). Their compatibility for every nonnegative coefficient is expressed by [shared_grid](R2D190/Bridge.lean).

This companion is separate from the archived v0.1.0 release. The source includes no third-party toolchain or dependency binaries. [Rights reserved](LICENSE).
