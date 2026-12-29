import Renewal

/-! R²D Addendum 240. Uniform coverings of the same twenty-four complete
cases with a two-valued required answer. Josh E. Baker, December 2026. -/
namespace R2D.A240.Partitions

def initial (x : Fin 24) : Fin 4 := ⟨x.val / 6, by omega⟩
def middle (x : Fin 24) : Fin 6 := ⟨x.val / 4, by omega⟩
def finalCut (x : Fin 24) : Fin 8 := ⟨x.val / 3, by omega⟩
def answer (x : Fin 24) : Nat := x.val / 12
def groupSize {w : Nat} (f : Fin 24 → Fin w) (y : Fin w) : Nat :=
  tally 24 (fun x => if f x = y then 1 else 0)

theorem sizes :
    (∀ y, groupSize initial y = 6) ∧
    (∀ y, groupSize middle y = 4) ∧
    (∀ y, groupSize finalCut y = 3) := by decide

theorem retained (x : Fin 24) :
    (initial x).val / 2 = answer x ∧
    (middle x).val / 3 = answer x ∧
    (finalCut x).val / 4 = answer x := by
  simp [initial,middle,finalCut,answer,Nat.div_div_eq_div_mul]

theorem original_lost : ¬∃ f : Fin 6 → Fin 4, ∀ x, f (middle x) = initial x := by
  rintro ⟨f,h⟩
  have e : middle 5 = middle 6 := by decide
  exact (by decide : initial 5 ≠ initial 6)
    ((h 5).symm.trans ((congrArg f e).trans (h 6)))

theorem original_recovered (x : Fin 24) :
    (finalCut x).val / 2 = (initial x).val := by
  simp [initial,finalCut,Nat.div_div_eq_div_mul]

end R2D.A240.Partitions
