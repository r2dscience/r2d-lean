import R2DPartI.Realization
import R2DPartI.Occupied
import R2DPartI.Background

/-!
# One finite example of compatible readings

The local label returns i → k → i. Each label has one native alternative.
The two contexts use different compatible extensions and different
numbers of repetitions. We count repetitions per alternative, never
summing over both endpoints. The binary peer counts 1,1 are parameters
of a separate paired comparison, not the native label multiplicities.

All readings below coexist arithmetically. We have chosen the two
contexts, restrictions, comparison domains and recurrence data. This
example supplies no physical selection law for those choices and does
not identify the upper background contribution with the P5 increment.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.WorkedCycle
open Realization Occupied BinaryLegs

abbrev High := Central 1 1 × Unit
abbrev Low := Opposed 1 1 × Unit
abbrev Before := Opposed 1 1 × Fin 3
abbrev After := Central 1 1 × Fin 3

theorem counts :
    Fintype.card High = 4 ∧ Fintype.card Low = 1 ∧
    Fintype.card Before = 3 ∧ Fintype.card After = 12 := by
  simp only [High, Low, Before, After, Central, Opposed, Fintype.card_prod,
    cell_count, Coins.W_eq_choose, Fintype.card_unit, Fintype.card_fin]
  decide

def η : ℝ := (Fintype.card Low : ℝ) / Fintype.card High
def dΦ : ℝ := Real.log ((Fintype.card After : ℝ) / Fintype.card Before)

theorem paired : FiniteEfficiency η 1 1 ∧ SecondLaw dΦ η ∧ 0 < dΦ :=
  Background.paired_laws (by decide) (by decide) (Equiv.refl High) (Equiv.refl Low)
    (Equiv.refl Before) (Equiv.refl After)

def iH : ClassData Unit :=
  ⟨fun _ => Fintype.card High, fun _ => 1, fun _ => 1, fun _ => by norm_num⟩
def kH : ClassData Unit :=
  ⟨fun _ => Fintype.card High, fun _ => 4, fun _ => 2, fun _ => by norm_num⟩
def kL : ClassData Unit :=
  ⟨fun _ => Fintype.card Low, fun _ => 2, fun _ => 1, fun _ => by norm_num⟩
def iL : ClassData Unit :=
  ⟨fun _ => Fintype.card Low, fun _ => 2, fun _ => 2, fun _ => by norm_num⟩

theorem occurrences :
    nu iH = 4 ∧ nu kH = 4 ∧ nu kL = 1 ∧ nu iL = 1 := by
  simp [nu, iH, kH, kL, iL, counts.1, counts.2.1]

theorem slots :
    Fintype.card (Pairs iH) = 4 ∧ Fintype.card (Pairs kH) = 8 ∧
    Fintype.card (Pairs kL) = 1 ∧ Fintype.card (Pairs iL) = 2 := by
  rw [count iH (Equiv.refl _), count kH (Equiv.refl _),
    count kL (Equiv.refl _), count iL (Equiv.refl _)]
  norm_num [joint, iH, kH, kL, iL, counts.1, counts.2.1]

def dP (x y : ClassData Unit) : ℝ := Readings.deltaP (K x) (K y)
def dR (x y : ClassData Unit) : ℝ := Real.log (q x) - Real.log (q y)
def dA (x y : ClassData Unit) : ℝ := asymmetry (dP x y) (dR x y)
def dτ (x y : ClassData Unit) : ℝ := Real.log ((nu y : ℝ) / nu x)
def dG (x y : ClassData Unit) : ℝ :=
  Real.log ((Fintype.card (Pairs y) : ℝ) / Fintype.card (Pairs x))

def LocalLaws (x y : ClassData Unit) : Prop :=
  Proportional (dτ x y) (Real.log ((Fintype.card Unit : ℝ) / Fintype.card Unit)) 0 ∧
  BiasedOccupancy (dG x y) (dτ x y) (dA x y)

private theorem local_laws (x y : ClassData Unit) (hx : Positive x) (hy : Positive y)
    (same : nu y = nu x) : LocalLaws x y := by
  constructor
  · have h : (0 : ℝ) < nu x := Nat.cast_pos.mpr hx.occurrences
    simp [Proportional, dτ, same, div_self h.ne']
  · exact p2_of_balance x y (Equiv.refl _) (Equiv.refl _) hx hy (dR := dR x y) rfl
      (balanced_repetitions x (r := x.reps ()) (fun _ => rfl))
      (balanced_repetitions y (r := y.reps ()) (fun _ => rfl))

theorem both_contexts : LocalLaws iH kH ∧ LocalLaws kL iL := by
  constructor <;> apply local_laws
  all_goals
    try constructor
  all_goals norm_num [iH, kH, kL, iL, nu, theta, kept, joint, counts.1, counts.2.1]

theorem retentions : dR iH kH = Real.log 2 ∧ dR kL iL = -Real.log 2 := by
  norm_num [dR, q, kept, theta, iH, kH, kL, iL, one_div, Real.log_inv]
  simp [one_div, Real.log_inv]

def closureA : ℝ := dA iH kH + dA kL iL

theorem closure :
    dP iH kH + dP kL iL = Real.log 4 ∧
    dR iH kH + dR kL iL = 0 ∧ closureA = Real.log 4 := by
  have p : dP iH kH + dP kL iL = Real.log 4 := by
    norm_num [dP, Readings.deltaP, K, Readings.K, theta, iH, kH, kL, iL]
  have r : dR iH kH + dR kL iL = 0 := by rw [retentions.1, retentions.2, add_neg_cancel]
  refine ⟨p,r,?_⟩
  unfold closureA dA asymmetry
  linarith

private theorem log_four : Real.log 4 = Real.log 2 + Real.log 2 := by
  rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
  norm_num

/-- P4 has one enclosing recurrence per local recurrence. The P5
increment strictly exceeds the background contribution in P4. -/
theorem recurrence :
    RecurrenceLaw closureA (Real.log 2) (Real.log 2) 1 1 1 ∧
    Real.log 2 * 1 < dΦ := by
  constructor
  · simp [RecurrenceLaw, closure.2.2, log_four]
  · have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
    have eq : dΦ = Real.log 4 := by
      unfold dΦ
      rw [counts.2.2.1, counts.2.2.2]
      norm_num
    rw [eq, log_four, mul_one]
    linarith

theorem coexistence :
    LocalLaws iH kH ∧ LocalLaws kL iL ∧ FiniteEfficiency η 1 1 ∧
    RecurrenceLaw closureA (Real.log 2) (Real.log 2) 1 1 1 ∧
    SecondLaw dΦ η ∧ Real.log 2 * 1 ≠ dΦ :=
  ⟨both_contexts.1, both_contexts.2, paired.1, recurrence.1, paired.2.1, recurrence.2.ne⟩

end R2D.PartI.WorkedCycle
