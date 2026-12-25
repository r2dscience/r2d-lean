import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # Recoverability through a retained record, and sharp error -/
namespace R2D207.Observation
set_option autoImplicit false
noncomputable section
variable {U R V : Type*}

/-- Only values the record can take need an interpretation. -/
def Reads (r : U → R) (g : U → V) :=
  ∃ d : Set.range r → V, ∀ u, d (Set.rangeFactorization r u) = g u

theorem factor_iff (r : U → R) (g : U → V) :
    Reads r g ↔ ∀ u v, r u = r v → g u = g v := by
  constructor
  · rintro ⟨d,hd⟩ u v he
    rw [← hd u, ← hd v, show Set.rangeFactorization r u = Set.rangeFactorization r v
      from Subtype.ext he]
  · intro h
    refine ⟨fun y => g (Classical.choose y.property),fun u => h _ u ?_⟩
    exact Classical.choose_spec (Set.rangeFactorization r u).property

theorem no_postprocessing {r : U → R} {g : U → V} (h : ¬ Reads r g)
    {S : Type*} (a : R → S) : ¬ Reads (a ∘ r) g := by
  intro h'
  apply h
  exact (factor_iff _ _).mpr (fun u v eq => (factor_iff _ _).mp h' u v (congrArg a eq))

theorem replay_iff (r : U → R) (g : U → V) (k : ℕ) (hk : 0 < k) :
    Reads (fun u (_ : Fin k) => r u) g ↔ Reads r g := by
  rw [factor_iff, factor_iff]
  exact ⟨fun h u v e => h u v (funext fun _ => e),
    fun h u v e => h u v (congrFun e ⟨0,hk⟩)⟩

/-- Sharp error for any set of answers with attained endpoints. -/
def Safe (A : ℝ → Prop) (guess radius : ℝ) := ∀ v, A v → |v - guess| ≤ radius

theorem minimax {A : ℝ → Prop} {l h : ℝ}
    (lo : A l) (hi : A h) (bounds : ∀ z, A z → l ≤ z ∧ z ≤ h) :
    Safe A ((h+l)/2) ((h-l)/2) ∧
    ∀ g d, Safe A g d → (h-l)/2 + |g-(h+l)/2| ≤ d := by
  constructor
  · intro v hv
    obtain ⟨a,b⟩ := bounds v hv
    rw [abs_le]
    constructor <;> linarith
  · intro g d hgd
    have a := (abs_le.mp (hgd l lo)).1
    have b := (abs_le.mp (hgd h hi)).2
    rw [← le_sub_iff_add_le',abs_le]
    constructor <;> linarith

theorem best_iff {A : ℝ → Prop} {l h : ℝ} (lo : A l) (hi : A h)
    (bounds : ∀ z, A z → l ≤ z ∧ z ≤ h) (g d : ℝ) :
    Safe A g d ↔ (h-l)/2 + |g-(h+l)/2| ≤ d := by
  refine ⟨(minimax lo hi bounds).2 g d,?_⟩
  intro hh z hz
  obtain ⟨a,b⟩ := bounds z hz
  rw [← le_sub_iff_add_le',abs_le] at hh
  rw [abs_le]
  constructor <;> linarith

end
end R2D207.Observation
