# R²D Addendum 200 — What Does the Gravitational Horizon Count?

**Josh E. Baker · December 24, 2026 · Author-approved canon companion**

This independent Lean 4.19.0 project proves the elementary and reciprocal native multiplicity identities, the exact product comparison and its normalized logarithmic limit, and the rectangularity criterion for independent coordinate replacement. The normalized receiving-label limit is an explicit hypothesis inherited from Addenda 198–199. The physical gravitational interpretation, common Planck area calibration and unit reference are explicit conditions, not newly proved physical statements.

## Reproduce

Install Lean via elan and Git. From this directory run:

    lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.SpecificLimits.Basic Mathlib.Data.Nat.Choose.Basic Mathlib.Tactic
    lake --wfail build R2D200
    lake env lean -DwarningAsError=true Tests.lean
    lake env lean -DwarningAsError=true Audit.lean

Lean and Mathlib are pinned. The cache download may require network access. No caches or generated object files are shipped.

Independent checks (Python 3, NumPy, SciPy):

    python -m pip install numpy scipy
    python checks.py

The exact integer tests count native assignment multiplicities. High-resolution tests evaluate adjacent native log ratios, not a preassigned disk membership. See checks.txt.

## Scope

The exact adjacent and reciprocal binomial ratios, unit-log limit, finite owner-product ratio and its log, conditional native limit/difference, uniform reciprocal sum bounds and convergence under a sublinear continuation bound, independent-copy scaling, rectangularity and quarter identity are kernel-checked. The receiving threshold limit itself, the manuscript's fixed multi-step limit and earlier assignment-weight integral are analytic manuscript arguments. The projected count is a relative log-multiplicity comparison only for the specified joint enclosure. A projected area alone cannot determine the multiplicity of hidden continuations or its reference offset.

See Index.md, Verification.txt, audit.txt and checks.txt. This package accompanies the author-approved canon addendum. The [published manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-200-what-does-the-gravitational-horizon-count.html) is authoritative.
