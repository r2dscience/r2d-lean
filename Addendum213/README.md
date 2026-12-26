# R²D Addendum 213 — The Form of Muscle

*Did the form change when the count stayed at two?*  
Josh E. Baker · December 26, 2026 · Author-approved for canon publication

- [Authoritative manuscript](https://github.com/r2dscience/r2d-canon-publication/blob/main/addenda/addendum-213-the-form-of-muscle.md) · [Text at verification](text/addendum-213-the-form-of-muscle.md)
- [Match the manuscript to the Lean declarations](PROOFS.md)
- [Review the build and independent checks](verification/run.txt) · [Axiom dependencies](verification/axioms.txt)
- [Import all ten modules](R2D213.lean) · [Audit every named theorem](Audit.lean)

## Scope

The opening four-place example distinguishes the identities of the attached heads, the attachment count in each pair and the total. Two groupings can have the same multiplicities while disagreeing about which assignments can replace each other.

The mechanical application requires an independently specified comparison, the class interval rule and matched recurrence weights. The Lean results take those assumptions as inputs. The semicircle is a limit across references. All five numerical rows describe the model.

## Reproduce

Use Lean and Lake 4.19.0 with Python 3.10 or later, from this directory. The manifest pins Mathlib and its dependencies. On a fresh machine, obtain the packages and their compiled cache first.

~~~sh
lake exe cache get
lake --wfail build R2D213
lake env python3 verify.py
~~~

The verifier checks the project hashes, compiles each addendum module and the import file in a fresh temporary directory, treats Lean warnings as errors, runs the complete axiom audit and reruns the independent checks. It excludes prior local project builds from the import path. It expects compiled Mathlib dependencies. Run the arithmetic checks separately with the following command.

~~~sh
python3 checks.py
~~~

The recorded run used the pinned Lean version with locally available Mathlib modules. A source rebuild of the ProofWidgets web assets was unavailable in the offline cache. The check used the Lean compiler directly on all project sources. A separate Lake build of the same addendum sources also passed with the compiled dependencies supplied locally. The package here uses the standard Git dependency manifest and omits all third-party binaries.
