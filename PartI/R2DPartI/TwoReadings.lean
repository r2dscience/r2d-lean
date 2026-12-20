import R2DPartI.JointReading
import R2DPartI.RuleConsequences

/-!
# Deriving two aggregates directly from one comparison of partitions

Here there is no universal numerical response function and no monotonicity
assumption. Each classification acts on actual extension labels. Counts
add across disjoint native alternatives and count the image within each
alternative. All conditions identifying these mathematical readings with
physical observations are additional inputs.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.TwoReadings
open JointReading RuleConsequences Occupied Realization

variable {A O G : Type} (p : A → O) (q : A → G)

structure Readout {X : Type} (i : ClassData X) where
  occurrence : ∀ x, Fin (i.admitted x) → ℕ
  occupied : ∀ x, Fin (i.admitted x) → ℕ
  live : ∀ x, 0 < i.admitted x
  lower : ∀ x, Joint p (occurrence x)
  upper : ∀ x, Joint q (occupied x)

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {i : ClassData X} {k : ClassData Y}
variable (u : Readout p q i) (v : Readout p q k)

def countO := ∑ x, (Finset.univ.image (u.occurrence x)).card
def countG := ∑ x, (Finset.univ.image (u.occupied x)).card

theorem counts {a b : A} (same : p a = p b) (apart : q a ≠ q b) :
    countO p q u = Fintype.card X ∧ countG p q u = kept i := by
  have both (x : X) : (Finset.univ.image (u.occurrence x)).card = 1 ∧
      (Finset.univ.image (u.occupied x)).card = i.admitted x := by
    letI : Nonempty (Fin (i.admitted x)) := ⟨⟨0,u.live x⟩⟩
    simpa only [Fintype.card_fin] using response (u.lower x) (u.upper x) same apart
  constructor
  · simp [countO, fun x => (both x).1]
  · exact Finset.sum_congr rfl (fun x _ => (both x).2)

def dO (r : ℕ) := Real.log (((r : ℝ) * countO p q v) / ((r : ℝ) * countO p q u))
def dG (s : ℕ) := Real.log (((s : ℝ) * countG p q v) / ((s : ℝ) * countG p q u))

/-- Equal repetition factors within each reading may differ across readings. -/
theorem both_laws {a b : A} (same : p a = p b) (apart : q a ≠ q b)
    (hi : Positive i) (hk : Positive k) {r s : ℕ} (hr : 0 < r) (hs : 0 < s)
    {base di dk : ℕ} (ci : Coordinates i base di) (ck : Coordinates k base dk) :
    Proportional (dO p q u v r) (native i k) 0 ∧
    BiasedOccupancy (dG p q u v s) (dO p q u v r)
      (asymmetry (Readings.deltaP (K i) (K k)) (Real.log base * ((dk : ℝ) - di))) := by
  have e := counts p q u same apart
  have f := counts p q v same apart
  rw [dO, dG, e.1, f.1, e.2, f.2, ← all_live i u.live, ← all_live k v.live]
  exact coordinate_response i k hi hk u.live v.live
    CountRules.once_rule CountRules.every_rule (by decide) hr hs ci ck

/-- Simultaneous witness for these structural assumptions on every
live class, with a fixed binary reference and no relation fitted to
observed macrostate ratios. -/
def exampleReading (c : ClassData X) (h : ∀ x, 0 < c.admitted x) :
    Readout (fun _ : Bool => ()) (id : Bool → Bool) c where
  occurrence _ _ := 0
  occupied _ j := j.val
  live := h
  lower _ := blind_joint (fun _ _ => rfl) (fun _ _ => rfl)
  upper _ := faithful_joint Function.injective_id Fin.val_injective

end R2D.PartI.TwoReadings
