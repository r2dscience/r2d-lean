# R²D Addendum 202 — Recursive Replacement Before Gravitational Entropy

**Josh E. Baker · December 24, 2026 · Author-approved canon companion**

Common enclosing background, continuation neutrality, and the multiplicity of the receiving boundary.

This reproducible Lean 4.19.0 project formalizes the five numbered counting theorems and thirteen supporting named theorems in the manuscript (18 new named theorems total). It includes an unchanged copy of the Addendum 200 Lean source as a pinned local dependency. The finite common-section criterion supplies native receiving coverage without assuming equal, independent, or even symmetric excess continuation multiplicity.

## Reproduce

Install Lean via elan and Git. From this directory run:

    lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Deriv Mathlib.Analysis.SpecificLimits.Basic Mathlib.Data.Nat.Choose.Basic Mathlib.Tactic Mathlib.Data.ZMod.Basic
    lake --wfail build R2D202
    lake env lean -DwarningAsError=true Tests.lean
    lake env lean -DwarningAsError=true Audit.lean
    python3 checks.py
    sha256sum -c SHA256SUMS

Lean and Mathlib are pinned. Downloading dependencies may require network access; no caches, generated object files or environment-specific symlinks are included. The independent Python checks use only the standard library. `Verification.txt`, `audit.txt`, `checks.txt` record the original run. The Axioms audit includes the inherited quarter identity only as a scope check.

## Scope

The formal results distinguish complete extension-count ratios from native receiving cardinalities. The receiving reclassification is explicitly the equivalence identifying precisely those complete realizations with the same native receiving identity. Full native coverage is a substantive condition, supplied here by one common admissible continuation for the entire joint domain. Mere background symmetry, unreadability or complete marginal support does not establish that condition. The geometric receiving-count limit, one independently composable native comparison per label, physical area calibration and reference offset remain as in Addendum 200. The manuscript's conditional gravitational mapping is not a proof that a physical horizon must realize this native construction.

See `Index.md` for theorem-to-manuscript correspondence. [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-202-recursive-replacement-before-gravitational-entropy.html).
