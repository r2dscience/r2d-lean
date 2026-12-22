import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.BigOperators.GroupWithZero.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Rat.Cast.CharZero
import Mathlib.Data.Rat.Lemmas
import Mathlib.Tactic.Ring

/-!
# Rational local comparisons as exact balances of finite counts

For a nonempty finite set of sites with arbitrary finite local alphabets,
a product of rational local maps taking A to B exists precisely when a
product of integer local maps takes A to a **single positive integer
multiple** of B. The multiplier and the maps work across all entries.

For integer data the signed equalities are equivalent to balances of
natural counts. These arguments do not replace the external scalar
extension theorem about joint spectral values.
-/

namespace R2DSpectral.Integers

open Finset
universe u v w

/-- All entries of one finite rational table have a common positive denominator. -/
theorem clear_table {E : Type*} [Fintype E] (f : E → ℚ) :
    ∃ d : ℕ, 0 < d ∧ ∃ g : E → ℤ, ∀ e, (g e : ℚ) = (d : ℚ) * f e := by
  classical
  let d := ∏ e, (f e).den
  have hd : 0 < d := Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr (fun e _ => (f e).den_nz))
  have he (e : E) : ∃ z : ℤ, (z : ℚ) = (d : ℚ) * f e := by
    have hdiv : (f e).den ∣ d := dvd_prod_of_mem (fun j => (f j).den) (mem_univ e)
    obtain ⟨k, hk⟩ := hdiv
    refine ⟨k * (f e).num, ?_⟩
    have hne : ((f e).den : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (f e).den_nz
    have hnum := (div_eq_iff hne).mp (Rat.num_div_den (f e))
    rw [Int.cast_mul, Int.cast_natCast, hnum, hk, Nat.cast_mul]
    ring
  exact ⟨d, hd, fun e => (he e).choose, fun e => (he e).choose_spec⟩

variable {ι : Type u} {I : ι → Type v} {O : ι → Type w}

/-- A local matrix at each site, written output-index first. -/
abbrev Local (I : ι → Type v) (O : ι → Type w) (R : Type*) :=
  ∀ i, O i → I i → R

/-- A table indexed by the complete records of all sites. -/
abbrev Table (I : ι → Type v) (R : Type*) := (∀ i, I i) → R

/-- Regard a family of integer matrices as rational matrices. -/
def liftMaps (L : Local I O ℤ) : Local I O ℚ := fun i b a => (L i b a : ℚ)

/-- Multiply all entries of the matrix at i by the same scalar d i. -/
def scaleMaps (d : ι → ℚ) (L : Local I O ℚ) : Local I O ℚ :=
  fun i b a => d i * L i b a

variable [Fintype ι] [DecidableEq ι] [∀ i, Fintype (I i)]

/-- Apply the local matrices simultaneously, by summing over complete input records. -/
def applyMaps {R : Type*} [CommRing R] (L : Local I O R) (A : Table I R) : Table O R :=
  fun b => ∑ a, A a * ∏ i, L i (b i) (a i)

/-- Scaling at individual sites gives a single uniform scale on the output. -/
theorem apply_scale (d : ι → ℚ) (L : Local I O ℚ) (A : Table I ℚ) (b : ∀ i, O i) :
    applyMaps (scaleMaps d L) A b = (∏ i, d i) * applyMaps L A b := by
  simp only [applyMaps, scaleMaps, prod_mul_distrib, mul_sum]
  exact sum_congr rfl (fun _ _ => mul_left_comm _ _ _)

/-- Exact local rational restriction between two tables. -/
def RationalComparison (A : Table I ℚ) (B : Table O ℚ) : Prop :=
  ∃ L : Local I O ℚ, ∀ b, applyMaps L A b = B b

/-- Cast a product of integer local maps through a full contraction. -/
theorem apply_cast (L : Local I O ℤ) (A : Table I ℤ) (b : ∀ i, O i) :
    applyMaps (liftMaps L) (fun a => (A a : ℚ)) b = (applyMaps L A b : ℚ) := by
  simp only [applyMaps, liftMaps, Int.cast_sum, Int.cast_mul, Int.cast_prod]

variable [Nonempty ι] [∀ i, Fintype (O i)]

/-- Clear the denominators of the local maps. The reverse direction divides
one local matrix by the common output multiplier. -/
theorem rational_iff_scaled (A : Table I ℚ) (B : Table O ℚ) :
    RationalComparison A B ↔
      ∃ (m : ℕ), 0 < m ∧ ∃ L : Local I O ℤ,
        ∀ b, applyMaps (liftMaps L) A b = (m : ℚ) * B b := by
  classical
  constructor
  · rintro ⟨L, h⟩
    have hc (i : ι) := clear_table (fun t : O i × I i => L i t.1 t.2)
    let d : ι → ℕ := fun i => (hc i).choose
    have hd (i : ι) : 0 < d i := (hc i).choose_spec.1
    let G : Local I O ℤ := fun i b a => (hc i).choose_spec.2.choose (b, a)
    have hg : liftMaps G = scaleMaps (fun i => (d i : ℚ)) L := by
      funext i b a
      exact (hc i).choose_spec.2.choose_spec (b, a)
    refine ⟨∏ i, d i, Nat.pos_of_ne_zero (prod_ne_zero_iff.mpr
      (fun i _ => (hd i).ne')), G, ?_⟩
    intro b
    rw [hg, apply_scale, h b, Nat.cast_prod]
  · rintro ⟨m, hm, L, h⟩
    let j : ι := Classical.arbitrary ι
    let d : ι → ℚ := fun i => if j = i then (m : ℚ)⁻¹ else 1
    have hd : (∏ i, d i) = (m : ℚ)⁻¹ :=
      Fintype.prod_ite_eq j (fun _ => (m : ℚ)⁻¹)
    have hne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    refine ⟨scaleMaps d (liftMaps L), fun b => ?_⟩
    rw [apply_scale, hd, h b, inv_mul_cancel_left₀ hne]

/-- For integer data the projectively scaled comparison is an equality over
the integers, including when B is the zero table. -/
theorem rational_iff_integer (A : Table I ℤ) (B : Table O ℤ) :
    RationalComparison (fun a => (A a : ℚ)) (fun b => (B b : ℚ)) ↔
      ∃ m : ℕ, 0 < m ∧ ∃ L : Local I O ℤ,
        ∀ b, applyMaps L A b = (m : ℤ) * B b := by
  rw [rational_iff_scaled]
  have h (x y : ℤ) (m : ℕ) : (x : ℚ) = (m : ℚ) * (y : ℚ) ↔ x = (m : ℤ) * y := by
    have hm : (((m : ℤ) * y : ℤ) : ℚ) = (m : ℚ) * (y : ℚ) := by
      rw [Int.cast_mul, Int.cast_natCast]
    rw [← hm, Int.cast_inj]
  simp only [apply_cast, h]

/-- Move each negative contribution across the equality. Both totals are
natural numbers. No assumption about the signs of the input entries is needed. -/
def Balance {E : Type*} [Fintype E] (f : E → ℤ) (t : ℤ) : Prop :=
  (∑ e, (f e).toNat) + (-t).toNat = (∑ e, (-f e).toNat) + t.toNat

theorem signed_sum_iff_balance {E : Type*} [Fintype E] (f : E → ℤ) (t : ℤ) :
    (∑ e, f e) = t ↔ Balance f t := by
  have h : (∑ e, f e) =
      ((∑ e, (f e).toNat : ℕ) : ℤ) - ((∑ e, (-f e).toNat : ℕ) : ℤ) := by
    rw [Nat.cast_sum, Nat.cast_sum, ← sum_sub_distrib]
    exact sum_congr rfl (fun i _ => by omega)
  rw [h]
  unfold Balance
  omega

/-- A witness consists of one set of signed local weights and one positive
multiplier. Every output entry must balance using that same witness. -/
def BalancedComparison (A : Table I ℤ) (B : Table O ℤ) : Prop :=
  ∃ m : ℕ, 0 < m ∧ ∃ L : Local I O ℤ, ∀ b : ∀ i, O i,
    Balance (fun a => A a * ∏ i, L i (b i) (a i)) ((m : ℤ) * B b)

/-- A rational restriction of integer tables is exactly a simultaneous
natural-count balance with signed local weights. -/
theorem rational_iff_balanced (A : Table I ℤ) (B : Table O ℤ) :
    RationalComparison (fun a => (A a : ℚ)) (fun b => (B b : ℚ)) ↔
      BalancedComparison A B := by
  rw [rational_iff_integer]
  simp only [applyMaps, BalancedComparison, signed_sum_iff_balance]

end R2DSpectral.Integers
