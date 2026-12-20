import R2DPartI.PreservedExpression
import R2DPartI.StructuralExample

/-!
# Four configurations of five places under two specifications

Both examples have the same independently specified families of admitted
extensions, native counts and occurrence counts. They differ in which
combinations are expressed together. They test consistency and do not
identify a particular physical system.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.CoverExample
open EnclosingCover PreservedExpression CountedChanges StructuralExample

/-- Four B alternatives survive intact. For A the enclosing restriction
allows one of two settings at each of six base alternatives. -/
def bData : Data (Fin 4) where
  W := 2
  Θ := 4
  ν := 4
  q := 1
  native := by decide
  possible := by decide
  actual := by decide
  live := one_pos
  bounded := le_rfl
  calibration := by norm_num

def aData : Data (Fin 6) where
  W := 2
  Θ := Fintype.card (Fin 6 × Bool)
  ν := 4
  q := 1/2
  native := by decide
  possible := by simp
  actual := by decide
  live := by norm_num
  bounded := by norm_num
  calibration := by norm_num

theorem exact_occurrence : (aData.ν : ℝ) / bData.ν = (aData.W : ℝ) / bData.W := by norm_num [aData, bData]

theorem factors : Readings.K aData.W aData.Θ = 6 ∧ Readings.K bData.W bData.Θ = 2 ∧
    bData.q = 1 ∧ aData.q = 1/2 := by norm_num [Readings.K, aData, bData]

theorem nonzero : bias bData aData = Real.log (3/2) ∧ 0 < bias bData aData := by
  have e := calibrated bData aData exact_occurrence
  have z : Real.log ((aData.ν : ℝ) / bData.ν) = 0 := by norm_num [aData, bData]
  rw [z, zero_add, Fintype.card_fin, Fintype.card_fin] at e
  rw [← e]
  norm_num
  exact Real.log_pos (by norm_num)

/-- Evolving the parent comparison is unnecessary. Each row is a
simultaneous assignment. Adjacent indices r and r+1 name its B places. -/
def balanced : Comparison (Fin 4) (Fin 4) (Fin 6) 5 2 where
  p r j := !(j.val == r.val || j.val == r.val+1)
  f r x := x.val % 2 == r.val % 2
  g r y := y.val % 2 == r.val % 2
  strict := by decide
  permitted := by decide +kernel
  expressed := by decide +kernel
  total := by decide +kernel

def uneven : Comparison (Fin 4) (Fin 4) (Fin 6) 5 2 where
  p r j := j.val != r.val
  f r x := x == r
  g r y := y.val / 2 != r.val % 2
  strict := by decide
  permitted := by decide +kernel
  expressed := by decide +kernel
  total := by decide +kernel

theorem fixed_domain (r : Fin 4) :
    family instanceA (balanced.p r) ∧ family instanceA (uneven.p r) ∧
    (actual (balanced.p r)).occurs = (actual (uneven.p r)).occurs ∧
    (actual (balanced.p r)).occupancy false = EnclosingCover.occupied balanced.f r ∧
    (actual (balanced.p r)).occupancy true = EnclosingCover.occupied balanced.g r ∧
    (actual (uneven.p r)).occupancy false = EnclosingCover.occupied uneven.f r ∧
    (actual (uneven.p r)).occupancy true = EnclosingCover.occupied uneven.g r := by
  refine ⟨?_,?_,rfl,?_⟩
  · revert r
    unfold family
    decide +kernel
  · revert r
    unfold family
    decide +kernel
  · simp only [StructuralExample.occupied]
    revert r
    decide +kernel

theorem tests :
    (∀ r, continuations 2 1 (balanced.p r) = 2) ∧
    (∀ r, continuations 2 1 (uneven.p r) = 4) := by decide +kernel

theorem both_preserve : Preserves balanced ∧ Preserves uneven := by
  constructor
  · intro r s d hd h
    rw [show d = 1 by omega, tests.1, tests.1]
  · intro r s d hd h
    rw [show d = 1 by omega, tests.2, tests.2]

theorem counts (r : Fin 4) :
    EnclosingCover.occupied balanced.f r = 2 ∧ EnclosingCover.occupied balanced.g r = 3 ∧
    EnclosingCover.occupied uneven.f r = 1 ∧ EnclosingCover.occupied uneven.g r = 4 := by
  revert r
  decide +kernel

theorem cover : Regular balanced.f 2 ∧ Regular balanced.g 2 := by
  unfold Regular
  decide +kernel

theorem stable_law (r : Fin 4) : Law balanced bData aData r :=
  derive balanced bData aData both_preserve.1 cover.1 cover.2 (by decide) exact_occurrence r

theorem unequal : Regular uneven.f 1 ∧ (∀ y, 0 < incidence uneven.g y) ∧
    mean uneven.f = 1 ∧ mean uneven.g = 8/3 := by
  have one : Regular uneven.f 1 := by unfold Regular; decide +kernel
  refine ⟨one, by decide +kernel, by rw [regular_mean one]; norm_num, ?_⟩
  have h : ∑ y, incidence uneven.g y = 16 := by decide +kernel
  rw [mean, h]
  norm_num

theorem stable_failure (r : Fin 4) : ¬ Law uneven bData aData r := by
  obtain ⟨f,g⟩ := (identifiable uneven).mp both_preserve.2
  obtain ⟨u,v⟩ := PreservedExpression.positive uneven r
  rw [Law, p2_iff bData aData f g r u v exact_occurrence, unequal.2.2.1, unequal.2.2.2]
  norm_num

end R2D.PartI.CoverExample
