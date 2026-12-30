import Std

/-!
# Ordinary prime numbers

A shared definition for the prime-flip model and the finite tests.
-/

namespace R2D247.PrimeFlip

/-- A prime exceeds one and has only the two trivial divisors. -/
def Prime (p : Nat) : Prop := 1 < p ∧ ∀ d, d ∣ p → d = 1 ∨ d = p

/-- Euclid's lemma, from the elementary gcd identities. -/
theorem prime_dvd_mul {p m n : Nat} (hp : Prime p) (h : p ∣ m * n) :
    p ∣ m ∨ p ∣ n := by
  rcases hp.2 _ (Nat.gcd_dvd_left p m) with h1 | h2
  · right
    have hd := Nat.dvd_gcd_mul_iff_dvd_mul.mpr h
    rwa [h1, Nat.one_mul] at hd
  · left
    have hd := Nat.gcd_dvd_right p m
    rwa [h2] at hd

end R2D247.PrimeFlip
