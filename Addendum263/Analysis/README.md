# Geometry Before Observation · Real-valued proofs

This supplement contains 48 named theorems and supporting lemmas in three modules. The finite proofs in the parent project need only Lean's standard library. This project uses Lean 4.19.0 and the same Mathlib revision as [Addendum 198](https://github.com/r2dscience/r2d-lean/tree/main/Addendum198).

| Figure | What the proof establishes |
| --- | --- |
| 1 | The sum of the binomial column heights gives the area formula after division by the central height and by √m. For four places its square is 32/9. For m positive, the square equals (2 + 1/m) times the mth Wallis product. Its limit is π, which also equals the square of the integral of exp(−x²). |
| 2 | The product of two limiting bells takes equal values exactly at equal squared radii. At the 1/e cutoff the closed region is the unit disk. |
| 3A | Mathlib's exponential bounds place e between 271/100 and 272/100. When integer tests at both endpoints agree, the same test holds for e. At fixed positive area, √(A/N) strictly decreases with positive N and tends to zero. |
| 5 | Squaring and adding the real and imaginary components of the coherent sum gives the relative-phase formula. A π shift reverses its cross term. The zero and π readings are (a + b)² and (a − b)². Opposite phases give the same intensity. |

[Real identities](Analytic.lean) · [Gaussian profile](Profile.lean) · [Exact grid](GridBridge.lean) · [Declaration index](THEOREMS.md) · [Axiom audit](verification/axioms.txt)

## How the grid comparison works

The finite project’s `Grid.exact_grid` can be instantiated at each endpoint. For any signed site set A equal to the product of its two rising factors, and B equal to the product of its two falling factors. Both endpoint tests then describe membership in the same finite grid. The equivalence of these tests is exactly the premise of `threshold_of_agreement`, which proves that A ≤ B exp(1) gives the same verdict. The [grid comparison](GridBridge.lean) uses both modules. It proves the factorial ratio identity for every offset, certifies the 9, 101 and 405 sites at the real cutoff, and relates that same test to the asymptotic disk criterion.

## Scope

The count limit follows directly from Wallis. Equality with the squared Gaussian integral does not require interchanging integration and a limit. For any convergent sequence of rescaled signed offsets, Profile proves convergence to the corresponding Gaussian value. The two-row threshold eventually gives the correct disk verdict away from the exact limiting circle. See also the [text of Addendum 198, §§1–2](https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-198-pi-before-radius.html). The quantum application assumes coherent amplitudes and a specified relative phase. Its intensity identities do not identify a particle history or derive the physical action scale.

## Reproduce

First run `bash verify.sh` in the [parent project](../README.md). This builds the finite grid that GridBridge imports. Then run the following in this directory with the pinned Lean toolchain and Python 3.10 or later.

```sh
lake exe cache get Mathlib/Data/Real/Pi/Wallis.lean Mathlib/Data/Nat/Choose/Sum.lean Mathlib/Data/Complex/ExponentialBounds.lean Mathlib/Analysis/SpecialFunctions/Gaussian/GaussianIntegral.lean Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean Mathlib/Tactic/FieldSimp.lean Mathlib/Tactic/Ring.lean Mathlib/Tactic/Linarith.lean
lake env python3 verify.py
```

The script compiles all three modules with warnings treated as errors, creates the index and audit, checks all named results, and regenerates the [verification record](verification/verification.txt). It puts the parent finite build and its own output directory on LEAN_PATH alongside the pinned Mathlib dependencies.
