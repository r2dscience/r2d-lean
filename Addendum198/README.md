# R²D Addendum 198 — π Before Radius

**Josh E. Baker · December 24, 2026 · Author-approved canon companion.**

The manuscript develops dimensionless finite threshold counts, their Gaussian limit, recursive replacement of inherited weights, and a conditional Keplerian shell–area comparison. See Index.md for the correspondence between the text and the formal development.

## Reproduce the Lean checks

Pinned Lean 4.19.0, mathlib commit c44e0c8ee63ca166450922a373c7409c5d26b00b.

Install Lean using elan, enter this directory, and run:

    lake exe cache get Mathlib/Data/Nat/Choose/Sum.lean Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean Mathlib/Data/Real/Pi/Wallis.lean Mathlib/Tactic.lean
    lake --wfail build R2D198
    lake env lean -DwarningAsError=true Tests.lean
    lake env lean -DwarningAsError=true Audit.lean

The included manifest records the resolved dependency revisions. The build and audit are separate from the ordinary Python calculation:

    python -m pip install numpy
    python checks.py

See Verification.txt, audit.txt and checks.txt for the recorded results. No binary compiler or mathlib cache is included.

## Scope

The formal development proves finite counting identities, the binomial/Wallis limit (including convergence of the peak-normalized area), an exact logarithmic tail bound, gamma coefficient computations conditional on the moment identity, shell derivatives, real redistribution linearity and two-direction selection, the non-additivity of inherited Gaussian weights, the antipodal quotient, oriented area pairing, Kepler anomaly integration and conditional cubic scale identity. The complete Riemann-sum threshold convergence theorem and the product/layer-measure identification are given in the manuscript, not mechanized end-to-end in this development. Physical ruler/clock calibration, the selected shell reference and transitive return are stated mathematical/physical premises, not consequences of a Lean theorem about binomial coefficients.

[Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html).
