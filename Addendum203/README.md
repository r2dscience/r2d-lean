# R²D Addendum 203 — Primes Before Arithmetic Entropy

**Josh E. Baker · December 24, 2026 · Author-approved canon companion**

Elementary enclosing replacement, prime entropy units, and the logarithmic multiplicity of the integers.

This reproducible Lean 4.19.0 project formalizes five theorem groups in 29 named theorems, covering logarithmic atoms, stable cyclic quotient classifications, prime-index covers, joint/shared multiplicity, and the exact logarithmic growth of the full joint integer recurrence.

## Reproduce

Install Lean via elan and Git. From this directory run:

    lake exe cache get Mathlib.Analysis.SpecialFunctions.Log.Basic Mathlib.Data.Nat.Factorization.Basic Mathlib.Data.Nat.ModEq Mathlib.NumberTheory.VonMangoldt Mathlib.Tactic
    lake --wfail build R2D203
    lake env lean -DwarningAsError=true Tests.lean
    lake env lean -DwarningAsError=true Audit.lean
    python3 checks.py
    sha256sum -c SHA256SUMS

Lean and Mathlib are pinned. Downloading dependencies may require network access. No caches, compiled objects, or environment-specific symlinks are included. The independent Python tests use only the standard library. Verification.txt, audit.txt and checks.txt record the original checks.

## Scope

The prime entropy decomposition is numerical. The prime-index replacement criterion requires the full lattice of stable cyclic receiving classifications: an arbitrary enclosing boundary need not admit that lattice. The von Mangoldt and Chebyshev identities are classical exact arithmetic; the contribution is their derivation and interpretation in the specified enclosing compatibility model, not a new prime-distribution theorem. No assumption of an entropy quantum or a proof of the Riemann hypothesis is involved. The manuscript's discussion of monotone log normalization, the all-permutation counterexample, physical calibration and the absence of a universal entropy quantum complements the five formal theorem groups; it is not separately claimed as machine proved here.

See Index.md for the exact theorem-to-manuscript correspondence. [Canon manuscript](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-203-primes-before-arithmetic-entropy.html).
