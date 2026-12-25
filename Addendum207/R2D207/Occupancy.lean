import R2D207.Observation
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Which weighted totals can a retained occupancy determine? -/
namespace R2D207.Occupancy
open Finset R2D207.Observation
set_option autoImplicit false
noncomputable section

variable {U Y E : Type*} [Fintype U] [Fintype Y] [DecidableEq Y]

def project (r : U → Y) (w : U → ℕ) (y : Y) :=
  ∑ x, if r x = y then w x else 0

def total (w : U → ℕ) (g : U → ℝ) := ∑ x, (w x:ℝ)*g x

theorem push_total (r : U → Y) (w : U → ℕ) (d : Y → ℝ) :
    total (project r w) d = total w (d ∘ r) := by
  unfold total project
  push_cast
  simp only [sum_mul,ite_mul,zero_mul]
  rw [sum_comm]
  simp

theorem total_preserved (r : U → Y) (w : U → ℕ) :
    ∑ y, project r w y = ∑ x, w x := by
  unfold project
  rw [sum_comm]
  simp

def single [DecidableEq U] (u : U) (x : U) : ℕ := if u = x then 1 else 0

theorem single_total [DecidableEq U] (u : U) (g : U → ℝ) :
    total (single u) g = g u := by
  simp [total,single,ite_mul]

omit [Fintype Y] in
theorem single_project [DecidableEq U] (r : U → Y) (u : U) :
    project r (single u) = single (r u) := by
  funext y
  unfold project
  rw [sum_eq_single u]
  · simp [single]
  · intro x _ h
    simp [single,Ne.symm h]
  · simp

/-- The test on individual realizations is exact even if only the
histogram of their retained labels is available. -/
theorem total_iff (r : U → Y) (g : U → ℝ) :
    (∀ w v, project r w = project r v → total w g = total v g) ↔ Reads r g := by
  classical
  constructor
  · intro h
    apply (factor_iff r g).mpr
    intro u v he
    have p := h (single u) (single v) (by rw [single_project, single_project, he])
    rwa [single_total, single_total] at p
  · rintro ⟨d,hd⟩ w v he
    let D := fun y => if h : y ∈ Set.range r then d ⟨y,h⟩ else 0
    have hg : g = D ∘ r := by
      funext u
      simp only [D,Function.comp_apply,dif_pos (Set.mem_range_self u)]
      exact (hd u).symm
    rw [hg,← push_total, ← push_total,he]

omit [Fintype Y] in
/-- Each counted occurrence contributes one to exactly one retained class. -/
theorem marks [Fintype E] [DecidableEq U] (r : U → Y) (u : E → U) :
    project r (fun x => ∑ e, if u e = x then 1 else 0) =
      fun y => ∑ e, if r (u e) = y then 1 else 0 := by
  funext y
  change (∑ x, if r x = y then ∑ e, (if u e = x then 1 else 0 : ℕ) else 0) = _
  have h (x : U) : (if r x = y then ∑ e, (if u e = x then 1 else 0 : ℕ) else 0)
      = ∑ e, (if r x = y then single (u e) x else 0) := by
    by_cases he : r x = y <;> simp [he,single]
  simp_rw [h]
  rw [sum_comm]
  exact sum_congr rfl fun e _ => congrFun (single_project r (u e)) y

end
end R2D207.Occupancy
