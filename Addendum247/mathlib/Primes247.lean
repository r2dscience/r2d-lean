import R2D247.PrimeFlip
import Mathlib.NumberTheory.PrimesCongruentOne

/-!
R²D Addendum 247 • Mathlib supplement • Josh E. Baker

Mathlib's elementary theorem on primes congruent to one supplies the sole
prime-existence premise of the general obstruction. No density theorem is needed.
-/

namespace R2D247.PrimeFlip

/-- The prime predicate used in the core project agrees with Mathlib's. -/
theorem prime_iff_mathlib {p : Nat} : Prime p ↔ Nat.Prime p :=
  Nat.prime_def.symm

/-- A prime equal to one modulo the requested positive modulus. -/
theorem primesOneMod_mathlib : PrimesOneMod := by
  intro m hm
  obtain ⟨p, hp, hlt, he⟩ := Nat.exists_prime_gt_modEq_one 1 (Nat.ne_of_gt hm)
  obtain ⟨k, hk⟩ := (Nat.modEq_iff_dvd' hlt.le).mp he.symm
  exact ⟨p, k, prime_iff_mathlib.mpr hp, by omega⟩

/-- Excluding the primes of any positive B still leaves a counterexample
to each proposed positive period. -/
theorem masked_no_period_mathlib {B M : Nat} (hB : 0 < B) (hM : 0 < M) :
    ¬ ∀ n : Nat, 0 < n → masked B (n + M) = masked B n :=
  masked_no_period primesOneMod_mathlib hB hM

end R2D247.PrimeFlip
