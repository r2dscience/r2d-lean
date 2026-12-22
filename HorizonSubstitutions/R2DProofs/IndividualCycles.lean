import R2DProofs.CompatibleLimits
import R2DProofs.FiniteCycles

/-!
# Every individual cycle becomes identifiable in finite depth

The first two marks identify a position and its period. A prefix
with no mark is possible to every finite depth. No admitted finite
cycle supports that answer at every depth.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.IndividualCycles
open CountedContext RepeatedMark FiniteCycles CompatibleLimits

theorem after_mark (x : Slot) : (step (walk step x.rem x)).rem = x.width := by
  simp [step,down x le_rfl,width]

theorem two_marks (x : Cut Slot) :
    Resolved read E (x.1.rem + (x.1.width+1)) x := by
  intro y e
  have h := (window _ _ _ _ _).mp e
  have k : x.1.rem = y.1.rem := first_mark h (Or.inl (by omega))
  let a := step (walk step x.1.rem x.1)
  let b := step (walk step x.1.rem y.1)
  have aa : a.rem = x.1.width := after_mark _
  have bb : b.rem = y.1.width := by unfold b; rw [k]; exact after_mark _
  have v (j : ℕ) (hj : j ≤ x.1.width) :
      flag (walk step j a) = flag (walk step j b) := by
    have u := h (x.1.rem+(j+1)) (by omega)
    rw [add x.1 x.1.rem (j+1),add y.1 x.1.rem (j+1)] at u
    exact u
  have t := first_mark v (Or.inl aa.le)
  exact (full_eq x y).mpr (slot_eq (aa.symm.trans (t.trans bb)) k)

theorem individually : Individual read E := fun x => ⟨_,two_marks x⟩

def late (n : ℕ) : Cut Slot := (⟨n+1,n+1,le_rfl⟩,false)

theorem blank {j n : ℕ} (hj : j ≤ n) :
    flag (walk step j (late n).1) = false := by
  apply Bool.eq_false_iff.mpr
  have v : (late n).1.rem = n+1 := rfl
  exact fun t => (show j ≠ (late n).1.rem by omega) ((marked _ (by omega)).mp t)

theorem compatible : Chain read E late := by
  intro n
  apply (window _ _ _ _ _).mpr
  intro j hj
  exact (blank hj).trans (blank (show j ≤ n+1 by omega)).symm

theorem missing : ¬ ∃ x, ∀ n, atDepth n (late n) x := by
  rintro ⟨x,h⟩
  have k := (window _ _ _ _ _).mp (h x.1.rem) x.1.rem le_rfl
  have z := (marked x.1 le_rfl).mpr rfl
  exact Bool.false_ne_true (((blank (le_refl x.1.rem)).symm.trans k).trans z)

theorem fails : ¬ Realizes read E := fun all => missing (all late compatible)

theorem local_but_no_uniform :
    Individual read E ∧ ¬ ∃ n, ∀ x, Resolved read E n x := by
  refine ⟨individually,?_⟩
  rintro ⟨n,h⟩
  exact never n ((uniform read E n).mpr h)

end R2D.Proofs.IndividualCycles
