/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import R2D244.Classification

/-!
# R²D Addendum 244 · The replacement that reverses the direction

All extensions come from a single fixed list of distinct pairs. Only
the classification varies. The integers, their products, and the lack
of a decoder are unconditional. The logarithmic notation of (244.2)
and (244.3) is handled by specifying the laws used in each result.
-/

namespace R2D244.Direction

open Classification Classification.Impl

inductive Mark where
  | u | v | w
  deriving DecidableEq, Repr

open Mark

def allowed : Impl → List Mark
  | a | c => [u, v]
  | b => [u, v, w]
  | d => [u]

/-- Each element is a complete implementation–mark pair. The list is
independent of the higher-state classification. -/
def pairs : List (Impl × Mark) :=
  implementations.flatMap (fun x => (allowed x).map (fun z => (x, z)))

theorem mem_pairs_iff (x : Impl) (z : Mark) :
    (x, z) ∈ pairs ↔ z ∈ allowed x := by
  cases x <;> cases z <;> decide

theorem pairs_nodup : pairs.Nodup := by decide

theorem total_pairs : pairs.length = 8 := rfl

def theta (π : Reading) (i : Bool) : Nat :=
  (pairs.filter (fun p => π p.1 == i)).length

/-- Direct evaluation counts the admitted pairs in each class. -/
theorem counts_A : theta A false = 5 ∧ theta A true = 3 := by decide

theorem counts_B : theta B false = 3 ∧ theta B true = 5 := by decide

theorem counts_exhaust_pairs {π : Reading} (h : Admissible π) :
    theta π false + theta π true = pairs.length := by
  rcases (admissible_iff π).mp h with rfl | rfl <;> rfl

theorem counts_positive {π : Reading} (h : Admissible π) (i : Bool) :
    0 < theta π i := by
  rcases (admissible_iff π).mp h with rfl | rfl <;> cases i <;> decide

/-- Neither higher-state label by itself determines the number of marks
available at the implementation. -/
theorem marks_do_not_descend {π : Reading} (h : Admissible π) :
    ¬ ∃ f : Bool → Nat, ∀ x, f (π x) = (allowed x).length := by
  rintro ⟨f, hf⟩
  rcases (admissible_iff π).mp h with rfl | rfl
  · have bad : 2 = 3 := (hf a).symm.trans (hf b)
    contradiction
  · have bad : 2 = 1 := (hf a).symm.trans (hf d)
    contradiction

/-- The count comparison gives the sign as soon as the substitution is known. -/
theorem direction_iff_substitution {π : Reading} (h : Admissible π) :
    theta π true < theta π false ↔ π b = π a := by
  rcases (admissible_iff π).mp h with rfl | rfl <;> decide

theorem reverse_iff_distinction {π : Reading} (h : Admissible π) :
    theta π false < theta π true ↔ π b ≠ π a := by
  rcases (admissible_iff π).mp h with rfl | rfl <;> decide

/-- Counts and the entire alternation from a cannot determine even
the sign. A decoder may use the fixed motion and mark table freely. -/
theorem no_direction_decoder :
    ¬ ∃ read : (Bool → Nat) → (Nat → Bool) → Prop,
      ∀ π, Admissible π → (read (W π) (history π) ↔ theta π true < theta π false) := by
  rintro ⟨read, hr⟩
  have ha := (hr A A_admissible).mpr (by decide)
  rw [same_W, same_history] at ha
  exact (by decide : ¬ theta B true < theta B false) ((hr B B_admissible).mp ha)

section Ratios
variable {G : Type}

/-- A reading of positive rational numbers, independent of the way
a ratio is written. The two arguments are numerator and denominator. -/
def RespectsRatios (L : Nat → Nat → G) : Prop :=
  ∀ i j k l, 0 < i → 0 < j → 0 < k → 0 < l →
    i*l = k*j → L i j = L k l

def ProductToSum [Add G] (L : Nat → Nat → G) : Prop :=
  ∀ i j k l, 0 < i → 0 < j → 0 < k → 0 < l →
    L (i*k) (j*l) = L i j + L k l

def Increasing [LT G] (L : Nat → Nat → G) : Prop :=
  ∀ i j k l, 0 < i → 0 < j → 0 < k → 0 < l →
    i*l < k*j → L i j < L k l

/-- Exact cross-products underlying (244.2). K₁/K₀ has numerator
t₁*w₀ and denominator w₁*t₀, where t denotes the enclosing count. -/
theorem cross_identity (w₀ w₁ t₀ t₁ : Nat) :
    (w₁ * (t₁*w₀)) * t₀ = t₁ * (w₀ * (w₁*t₀)) := by
  ac_rfl

/-- Equation (244.2) for arbitrary positive counts and any ratio reading
mapping products to sums. No monotonicity is needed. -/
theorem log_identity [Add G] {L : Nat → Nat → G}
    (well : RespectsRatios L) (prod : ProductToSum L)
    {w₀ w₁ t₀ t₁ : Nat} (p : 0 < w₀) (q : 0 < w₁) (r : 0 < t₀) (s : 0 < t₁) :
    L w₁ w₀ + L (t₁*w₀) (w₁*t₀) = L t₁ t₀ := by
  rw [← prod _ _ _ _ q p (Nat.mul_pos s p) (Nat.mul_pos q r)]
  exact well _ _ _ _ (Nat.mul_pos q (Nat.mul_pos s p))
    (Nat.mul_pos p (Nat.mul_pos q r)) s r (cross_identity w₀ w₁ t₀ t₁)

def deltaS (L : Nat → Nat → G) (π : Reading) : G :=
  L (W π true) (W π false)

def deltaP (L : Nat → Nat → G) (π : Reading) : G :=
  L (theta π true * W π false) (W π true * theta π false)

theorem total_reading [Add G] {L : Nat → Nat → G}
    (well : RespectsRatios L) (prod : ProductToSum L)
    {π : Reading} (h : Admissible π) :
    deltaS L π + deltaP L π = L (theta π true) (theta π false) := by
  have pos (i) : 0 < W π i := by rw [h.balanced]; decide
  exact log_identity well prod (pos false) (pos true)
    (counts_positive h false) (counts_positive h true)

theorem deltaS_zero [Zero G] {L : Nat → Nat → G}
    (well : RespectsRatios L) (one : L 1 1 = 0)
    {π : Reading} (h : Admissible π) : deltaS L π = 0 := by
  unfold deltaS
  rw [h.balanced, h.balanced]
  exact (well 2 2 1 1 (by decide) (by decide) (by decide) (by decide) rfl).trans one

/-- Exact values from (244.3). Product additivity is unnecessary here. -/
theorem deltaP_values {L : Nat → Nat → G} (well : RespectsRatios L) :
    deltaP L A = L 3 5 ∧ deltaP L B = L 5 3 := by
  constructor
  · exact well 6 10 3 5 (by decide) (by decide) (by decide) (by decide) rfl
  · exact well 10 6 5 3 (by decide) (by decide) (by decide) (by decide) rfl

/-- For signs alone, strict order and normalization at unity suffice. -/
theorem opposite_signs [Zero G] [LT G] {L : Nat → Nat → G}
    (inc : Increasing L) (one : L 1 1 = 0) :
    deltaP L A < 0 ∧ 0 < deltaP L B := by
  rw [← one]
  constructor
  · exact inc 6 10 1 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact inc 1 1 10 6 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- Theorem 244.2. The laws, local multiplicities, observed histories
and implementation–mark pairs are fixed. The sign reverses. -/
theorem direction_reversal [Zero G] [LT G] {L : Nat → Nat → G}
    (inc : Increasing L) (one : L 1 1 = 0) :
    Admissible A ∧ Admissible B ∧ A ≠ B ∧ W A = W B ∧ history A = history B ∧
    (∀ x z, (x, z) ∈ pairs ↔ z ∈ allowed x) ∧
    deltaP L A < 0 ∧ 0 < deltaP L B :=
  ⟨A_admissible, B_admissible, A_ne_B, same_W, same_history,
    mem_pairs_iff, opposite_signs inc one⟩

end Ratios
end R2D244.Direction
