import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import R2D247.Samples
import R2D247.Reciprocity

/-!
# Addendum 247 · From simultaneous nonsquares to quadratic characters

Quadratic reciprocity and the supplementary law at 2 are imported from Mathlib.
The finite sample construction and the definition of a character table come
from the main proof package. The discriminant d need not be squarefree.
-/

namespace R2D247.Bridge

/-- The integral Jacobi character of a positive odd modulus d, evaluated
at n. Only the case d ≡ 5 mod 8 is needed in the sample construction. -/
def jacobiReading (d n : Nat) : Int := jacobiSym (n : Int) d

theorem jacobi_remainder (d n : Nat) : jacobiReading d (n % d) = jacobiReading d n := by
  unfold jacobiReading
  rw [Int.natCast_mod, ← jacobiSym.mod_left]

/-- This reading descends to the required multiplicative table and
vanishes exactly outside its units. -/
theorem jacobi_realized {d : Nat} (hd : 0 < d) : Realized (jacobiReading d) d := by
  letI : NeZero d := ⟨Nat.ne_of_gt hd⟩
  refine ⟨⟨hd, fun i => jacobiReading d i.val, ?_, ?_, ?_⟩, fun n _ => jacobi_remainder d n⟩
  · change jacobiReading d (1 % d) = 1
    rw [jacobi_remainder, jacobiReading, Nat.cast_one, jacobiSym.one_left]
  · intro i j
    change jacobiReading d (i.val * j.val % d) =
      jacobiReading d i.val * jacobiReading d j.val
    rw [jacobi_remainder]
    unfold jacobiReading
    rw [Nat.cast_mul, jacobiSym.mul_left]
  · intro i
    change jacobiSym (i.val : Int) d ≠ 0 ↔ Nat.gcd i.val d = 1
    rw [ne_eq, jacobiSym.eq_zero_iff_not_coprime, Int.gcd_natCast_natCast, not_ne_iff]

/-- The elementary enumeration of residues in the main package rules out
all square roots in the residue ring. -/
theorem nonsquare_zmod {p d : Nat} [NeZero p] (h : Samples.NonSquare p d) :
    ¬IsSquare ((d : Int) : ZMod p) := by
  rw [Int.cast_natCast]
  rintro ⟨x, hx⟩
  apply h ⟨x.val, x.val_lt⟩
  change x.val * x.val % p = d % p
  rw [← ZMod.val_mul, ← hx, ZMod.val_natCast]

/-- At 2 the chosen residue 5 mod 8 gives −1. At odd primes the residue
1 mod 4 permits interchanging numerator and denominator without a sign. -/
theorem jacobi_negative {p d : Nat} (hp : PrimeFlip.Prime p)
    (h : Samples.negativeAt d p) : jacobiReading d p = -1 := by
  obtain ⟨h8, h⟩ := h
  unfold jacobiReading
  rcases h with rfl | ⟨hp2, hns⟩
  · have h2 : d % 2 = 1 := by omega
    rw [Nat.cast_ofNat, jacobiSym.at_two (Nat.odd_iff.mpr h2),
      ZMod.χ₈_nat_eq_if_mod_eight, h2, h8]
    decide
  · have hprime : Nat.Prime p := Nat.prime_def.mpr hp
    letI : Fact (Nat.Prime p) := ⟨hprime⟩
    have ho : Odd p := hprime.eq_two_or_odd'.resolve_left (by omega)
    have h4 : d % 4 = 1 := by omega
    rw [jacobiSym.quadratic_reciprocity_one_mod_four' ho h4,
      ZMod.nonsquare_iff_jacobiSym_eq_neg_one]
    exact nonsquare_zmod hns

/-- For every finite sample of primes there exists a single Jacobi
character of modulus d ≡ 5 mod 8 taking value −1 at every sampled prime. -/
theorem all_finite_jacobi {ps : List Nat} (pr : ∀ p ∈ ps, PrimeFlip.Prime p) :
    ∃ d, 0 < d ∧ d % 8 = 5 ∧ Realized (jacobiReading d) d ∧
      ∀ p ∈ ps, jacobiReading d p = -1 := by
  obtain ⟨d, hd, h8, hs⟩ := Samples.every_sample_has_negative_signs ps pr
  exact ⟨d, hd, h8, jacobi_realized hd, fun p hp => jacobi_negative (pr p hp) (hs p hp)⟩

/-- The finite matching assertion with no additional arithmetic hypotheses. -/
theorem all_finite {ps : List Nat} (pr : ∀ p ∈ ps, PrimeFlip.Prime p) :
    ∃ (d : Nat) (F : Nat → Int), Realized F d ∧ ∀ p ∈ ps, F p = -1 := by
  obtain ⟨d, _, _, hd, hs⟩ := all_finite_jacobi pr
  exact ⟨d, jacobiReading d, hd, hs⟩

end R2D247.Bridge
