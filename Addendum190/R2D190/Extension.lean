import R2D190.Placement
import R2D190.Scaling

/-! # Equally admitted pairs at every size and scale

One large entry, n small entries. Multiplicities in both copies come from
positions, even when two marks have the same numerical value.
-/
noncomputable section
namespace R2D190.Extension
open Pairs Placement

def uniform (k : ℕ) : Table k := fun _ _ => 1

theorem uniform_balanced (k : ℕ) : Balanced (uniform k) k := by
  constructor <;> intro i <;> simp [uniform]

variable {h : ℝ → ℝ}

theorem nine_pairs (S : Score h) (i j : Fin 3) :
    9 * delta (uniform 3) 3 h i j = h 2 - 4 * h 1 := by
  have e := mean_gap (uniform_balanced 3) (by decide) S i j
  norm_num [uniform] at e ⊢
  linarith

theorem n_pairs (S : Score h) (n : ℕ) (i j : Fin (n+1)) (a d : ℝ) :
    gap (uniform (n+1)) h i j a d = h (2*a) - (n : ℝ)^2 * h (2*d) := by
  rw [gap_formula (uniform_balanced _) S]
  simp only [uniform, Nat.cast_one, Nat.cast_add]
  ring

/-- Gap with one mark n*d and n copies of -d, and all pairs admitted once. -/
def Invariant (h : ℝ → ℝ) : Prop :=
  ∀ n : ℕ, 0 < n → ∀ d : ℝ, gap (uniform (n+1)) h 0 0 (n*d) d = 0

theorem invariant_iff_natLaw (S : Score h) : Invariant h ↔ Scaling.NatLaw h := by
  constructor
  · intro e n hn t
    have ht := e n hn (t/2)
    rw [n_pairs S, show (2:ℝ) * (n * (t/2)) = n * t by ring,
        show (2:ℝ) * (t/2) = t by ring] at ht
    exact sub_eq_zero.mp ht
  · intro e n hn d
    rw [n_pairs S, show (2:ℝ) * (n * d) = n * (2*d) by ring, e n hn, sub_self]

theorem invariant_iff_square (S : Score h) (hc : Continuous h) :
    Invariant h ↔ ∀ t : ℝ, h t = t^2 * h 1 :=
  (invariant_iff_natLaw S).trans (Scaling.quadratic_iff hc S.even)

theorem every_scale (c : ℝ) : Invariant (fun t => t^2 * c) := by
  have S : Score (fun t => t^2 * c) := ⟨by ring, fun t => by ring⟩
  exact (invariant_iff_natLaw S).mpr (Scaling.square_law c)

/-- The result constrains ratios while the unit score can be assigned freely. -/
theorem free_unit (c : ℝ) :
    ∃ f : ℝ → ℝ, Score f ∧ Invariant f ∧ f 1 = c ∧ f 2 = 4 * c := by
  refine ⟨fun t => t^2*c, ⟨by ring, fun _ => by ring⟩, every_scale c, ?_, ?_⟩ <;> ring

end R2D190.Extension
