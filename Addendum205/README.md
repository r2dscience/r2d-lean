# R²D Addendum 205 — Recursive Replacement Before Arithmetic Cancellation

**Josh E. Baker · December 24, 2026 · Author-approved for canon publication**

Enclosing signed neutrality, quotient closure, and the limits of multiplicity preservation.

This reproducible Lean 4.19.0 project accompanies the manuscript. It checks 44 named finite counting theorems in nine theorem groups, including the actual restricted Möbius divisor identity, the exact carry recursion and prime transport, the quotient-domain cardinality and antichain results, the concentration obstruction, and the quotient inverse and sharp response norm. It concludes the present arithmetic research route without asserting an RH proof.

## Reproduce

Install Lean via elan and Git. From this directory run:

    lake exe cache get Mathlib.NumberTheory.ArithmeticFunction Mathlib.Data.Nat.Sqrt Mathlib.Algebra.BigOperators.Group.Finset.Powerset Mathlib.Tactic
    lake --wfail build R2D205
    lake env lean -DwarningAsError=true Tests.lean
    lake env lean -DwarningAsError=true Audit.lean
    python3 checks.py
    sha256sum -c SHA256SUMS

Lean and mathlib are pinned. The dependency download may require network access. No build caches, compiled objects, or environment-specific links are included. The independent Python checks use only the standard library.

## Scope

The count of quotient boundaries is bounded by 2 floor(sqrt N); the amplitude of a signed carry is not bounded by that result. The concentration theorem shows that exact signed neutrality and quotient closure alone are insufficient; its large-prime example is outside the selected finite logarithmic resolution. The manuscript derives conditional stability of the square-root bound, but neither the amplitude bound nor RH is proved. Asymptotic deductions and the infinite CRT-tail argument are distinguished from checked finite identities. See Index.md for the exact correspondence. The addendum is author-approved for canon publication.
