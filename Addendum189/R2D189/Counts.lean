import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Equal counts on an enclosing domain. A classification need not be uniform. -/
noncomputable section
open scoped Classical
namespace R2D189
variable {Ω α : Type} [Fintype Ω]

def Average.avg (g : Ω → ℝ) : ℝ := (∑ a, g a) / Fintype.card Ω

def size (X : Ω → α) (a : Ω) : ℕ := Fintype.card {b // X b = X a}

theorem size_pos (X : Ω → α) (a : Ω) : 0 < size X a :=
  Fintype.card_pos_iff.mpr ⟨⟨a, rfl⟩⟩

def entropy (X : Ω → α) : ℝ :=
  Real.log (Fintype.card Ω) - Average.avg (fun a => Real.log (size X a))

end R2D189
