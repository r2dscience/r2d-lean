import R2DPartI.CountRules
import R2DPartI.Occupied

/-!
# Two count readings of one specified comparison

Count contributions are added over disjoint native alternatives.
One batch has the same physical meaning across the two classes. A
common replication count per reading can be chosen independently.
The count rules below are tested as candidate descriptions of actual
occurrence and occupancy. An arbitrary observed record need not have
this form. The earlier ClassData.reps field is never used in the
definition of a predicted count.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.PartI.RuleConsequences
open CountRules Occupied Realization

variable {X Y : Type} [Fintype X] [Fintype Y]

def tally (F : ℕ → ℕ) (i : ClassData X) : ℕ := ∑ x, F (i.admitted x)

def difference (F : ℕ → ℕ) (r : ℕ) (i : ClassData X) (k : ClassData Y) : ℝ :=
  Real.log (((r : ℝ) * tally F k) / ((r : ℝ) * tally F i))

def native (_i : ClassData X) (_k : ClassData Y) : ℝ :=
  Real.log ((Fintype.card Y : ℝ) / Fintype.card X)

def productive (i : ClassData X) (k : ClassData Y) : ℝ :=
  asymmetry (Readings.deltaP (K i) (K k)) (Real.log (q i) - Real.log (q k))

variable (i : ClassData X) (k : ClassData Y)

theorem support : tally once i = (Finset.univ.filter fun x => 0 < i.admitted x).card := by
  have e (n : ℕ) : once n = if 0 < n then 1 else 0 := by cases n <;> simp [once]
  simp [tally, e]

theorem all_live (live : ∀ x, 0 < i.admitted x) : tally once i = Fintype.card X := by
  rw [support]
  simp [live]

theorem extensions : tally id i = kept i := rfl

variable {F G : ℕ → ℕ} {r s : ℕ}

theorem first (li : ∀ x, 0 < i.admitted x) (lk : ∀ y, 0 < k.admitted y)
    (hr : 0 < r) : difference once r i k = native i k := by
  rw [difference, all_live i li, all_live k lk,
      mul_div_mul_left _ _ (Nat.cast_pos.mpr hr : (0 : ℝ) < r).ne']
  rfl

theorem second (hi : Positive i) (hk : Positive k) (hs : 0 < s) :
    difference id s i k = native i k + productive i k := by
  have wi : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr hi.native
  have wk : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr hk.native
  have ti : (0 : ℝ) < theta i := Nat.cast_pos.mpr hi.extensions
  have tk : (0 : ℝ) < theta k := Nat.cast_pos.mpr hk.extensions
  have ai : (0 : ℝ) < kept i := Nat.cast_pos.mpr hi.remaining
  have ak : (0 : ℝ) < kept k := Nat.cast_pos.mpr hk.remaining
  rw [difference, extensions, extensions,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr hs : (0 : ℝ) < s).ne',
    native, productive, asymmetry, Readings.deltaP, K, K, Readings.K, Readings.K, q, q,
    Real.log_div ak.ne' ai.ne', Real.log_div wk.ne' wi.ne',
    Real.log_div tk.ne' wk.ne', Real.log_div ti.ne' wi.ne',
    Real.log_div ai.ne' ti.ne', Real.log_div ak.ne' tk.ne']
  ring

/-- One strictly ordered response, at any single nontrivial arity,
settles the quantitative laws on all live classes in this restricted
model. No observed macrostate ratio is an input. -/
theorem split_response (hi : Positive i) (hk : Positive k)
    (li : ∀ x, 0 < i.admitted x) (lk : ∀ y, 0 < k.admitted y)
    (hF : Rule F) (hG : Rule G) {d : ℕ} (hd : 1 < d) (order : F d < G d)
    (hr : 0 < r) (hs : 0 < s) :
    Proportional (difference F r i k) (native i k) 0 ∧
    BiasedOccupancy (difference G s i k) (difference F r i k) (productive i k) := by
  have pick : F = once ∧ G = id := by
    rcases classification.mp hF with rfl|rfl <;> rcases classification.mp hG with rfl|rfl
    · exact False.elim (lt_irrefl _ order)
    · exact ⟨rfl,rfl⟩
    · simp [once, show d ≠ 0 by omega] at order
    · exact False.elim (lt_irrefl _ order)
  rw [pick.1, pick.2, first i k li lk hr, second i k hi hk hs]
  simp [Proportional, BiasedOccupancy]

/-- Nonzero contrast identifies both rules if the two readings are
known to satisfy the laws. If the contrast vanishes the comparison
cannot identify which of the two rules supplied either count. -/
theorem identification (hi : Positive i) (hk : Positive k)
    (li : ∀ x, 0 < i.admitted x) (lk : ∀ y, 0 < k.admitted y)
    (hF : Rule F) (hG : Rule G) (hr : 0 < r) (hs : 0 < s) :
    (Proportional (difference F r i k) (native i k) 0 ∧
      BiasedOccupancy (difference G s i k) (difference F r i k) (productive i k)) ↔
      (productive i k = 0 ∨ (F = once ∧ G = id)) := by
  have ne : once ≠ (id : ℕ → ℕ) := fun h =>
    (by decide : once 2 ≠ id 2) (congrFun h 2)
  rcases classification.mp hF with rfl|rfl <;> rcases classification.mp hG with rfl|rfl <;>
    simp [Proportional, BiasedOccupancy, first i k li lk hr, first i k li lk hs,
      second i k hi hk hs, second i k hi hk hr, ne, ne.symm, eq_comm]
  intro h
  rw [← h, add_zero, add_zero]

/-- Under the independently counted coordinate restriction one does
not have to fit a retention increment to the occupancy result. -/
theorem coordinate_response (hi : Positive i) (hk : Positive k)
    (li : ∀ x, 0 < i.admitted x) (lk : ∀ y, 0 < k.admitted y)
    (hF : Rule F) (hG : Rule G) (order : F 2 < G 2)
    (hr : 0 < r) (hs : 0 < s)
    {b di dk : ℕ} (u : Coordinates i b di) (v : Coordinates k b dk) :
    Proportional (difference F r i k) (native i k) 0 ∧
    BiasedOccupancy (difference G s i k) (difference F r i k)
      (asymmetry (Readings.deltaP (K i) (K k)) (Real.log b * ((dk : ℝ) - di))) := by
  rw [coordinate_calibration i k hi hk u v]
  exact split_response i k hi hk li lk hF hG (by decide) order hr hs

end R2D.PartI.RuleConsequences
