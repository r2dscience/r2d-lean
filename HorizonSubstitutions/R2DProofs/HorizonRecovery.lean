import R2DProofs.PairedCarry
import R2DProofs.FixedRead

/-!
# Recovering a specified distinction in the actual limiting comparison

One fixed domain X, two binary target answers and any retained reference.
Import the Addendum 185 instrument, including all its permitted thresholds.
The reference may itself be a whole profile. Its cost is not included in
the per-trial allowance. The horizon predicates below are those of Part I.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.HorizonRecovery
open R2D.PartI R2D.PartI.Carry Horizons Filter MetricRead
variable {X Y : Type} (g : X → Y) (q : X → Record)

def view (D R : ℕ → ℕ) (b : ℕ) : Limits.Resolution X (Y × Set Record) Bool Bool :=
  ⟨fun x => (g x, (Relative.instrument D R b).label (q x)),
    fun x => (q x).1, fun x => (q x).2⟩

def first (x : X) := (g x,(q x).1)
def second (x : X) := (g x,(q x).2)
def joint (x : X) := (g x,q x)

variable {D R : ℕ → ℕ} {b : ℕ}

theorem tail_eq (hd : ∀ i, 0 < D i) (hr : ∀ i, 0 < R i) (x y : X) :
    (view g q D R b).label x = (view g q D R b).label y ↔
    ∀ᶠ n in atTop, Recovery185.observed g q b (D n) (R n) x =
      Recovery185.observed g q b (D n) (R n) y := by
  simp only [view, Relative.instrument, Prod.mk.injEq, limit_eq,
    Recovery185.observed, same_comparisons (hd _) (hr _)]
  constructor
  · rintro ⟨e,h⟩
    exact h.mono fun _ t => ⟨e,t⟩
  · intro h
    exact ⟨h.exists.choose_spec.1,h.mono fun _ t => t.2⟩

theorem first_eq (hd : ∀ i, 0 < D i) (hr : ∀ i, 0 < R i) (hb : 0 < b)
    (h : Tendsto (Relative.contrast D R) atTop atTop) (x y : X) :
    (view g q D R b).label x = (view g q D R b).label y ↔ first g q x = first g q y := by
  rw [tail_eq g q hd hr]
  have s := (gravitational D R hd hr).mp h b hb
  simp only [first,Prod.mk.injEq]
  constructor
  · intro e
    obtain ⟨i,u,v⟩ := (s.and e).exists
    exact (Recovery185.only_d _ _ u _ _).mp v
  · intro e
    exact s.mono fun _ u => (Recovery185.only_d _ _ u _ _).mpr e

theorem second_eq (hd : ∀ i, 0 < D i) (hr : ∀ i, 0 < R i) (hb : 0 < b)
    (h : Tendsto (Relative.contrast D R) atTop atBot) (x y : X) :
    (view g q D R b).label x = (view g q D R b).label y ↔ second g q x = second g q y := by
  rw [tail_eq g q hd hr]
  have s := (quantum D R hd hr).mp h b hb
  simp only [second,Prod.mk.injEq]
  constructor
  · intro e
    obtain ⟨i,u,v⟩ := (s.and e).exists
    exact (Recovery185.only_r _ _ u _ _).mp v
  · intro e
    exact s.mono fun _ u => (Recovery185.only_r _ _ u _ _).mpr e

theorem gravity_iff (hd : ∀ i, 0 < D i) (hr : ∀ i, 0 < R i) (hb : 0 < b)
    (h : Tendsto (Relative.contrast D R) atTop atTop) :
    (view g q D R b).distinctionHorizon (Relative.contrast D R) ↔
      ¬ Determines (first g q) (fun x => (q x).2) := by
  have k := first_eq g q hd hr hb h
  unfold Limits.Resolution.distinctionHorizon
  rw [determines_iff,determines_iff,determines_iff]
  simp only [k,h,true_and]
  exact and_iff_right (fun x y e => (Prod.mk.inj e).2)

theorem quantum_iff (hd : ∀ i, 0 < D i) (hr : ∀ i, 0 < R i) (hb : 0 < b)
    (h : Tendsto (Relative.contrast D R) atTop atBot) :
    (view g q D R b).recurrenceHorizon (Relative.contrast D R) ↔
      ¬ Determines (second g q) (fun x => (q x).1) := by
  have k := second_eq g q hd hr hb h
  unfold Limits.Resolution.recurrenceHorizon
  rw [determines_iff,determines_iff,determines_iff]
  simp only [k,h,true_and]
  exact and_iff_right (fun x y e => (Prod.mk.inj e).2)

theorem reverse_diverges (h : Tendsto (Relative.contrast D R) atTop atTop) :
    Tendsto (Relative.contrast R D) atTop atBot := by
  simpa [Function.comp_def, Relative.contrast, neg_sub] using tendsto_neg_atTop_atBot.comp h

/-- Same inputs, instrument and allowance in the two models. Even for
arbitrary divergent source counts the two Part I horizon predicates are
true in the unlinked model and false in the linked model. -/
theorem matched (hd : ∀ i, 0 < D i) (hr : ∀ i, 0 < R i) (hb : 0 < b)
    (h : Tendsto (Relative.contrast D R) atTop atTop) (l : Bool) :
    let v := view (PairedCarry.ref l) PairedCarry.axes
    ((v D R b).distinctionHorizon (Relative.contrast D R) ↔ l = false) ∧
    ((v R D b).recurrenceHorizon (Relative.contrast R D) ↔ l = false) := by
  dsimp only
  rw [gravity_iff _ _ hd hr hb h,quantum_iff _ _ hr hd hb (reverse_diverges h)]
  change (¬ Determines (PairedCarry.grav l) PairedCarry.occ ↔ l = false) ∧
    (¬ Determines (PairedCarry.quant l) PairedCarry.a ↔ l = false)
  rw [PairedCarry.gravity,PairedCarry.quantum]
  cases l <;> simp

theorem doubling (hb : 0 < b) (l : Bool) :
    let v := view (PairedCarry.ref l) PairedCarry.axes
    ((v wide unit b).distinctionHorizon (H 2 1) ↔ l = false) ∧
    ((v unit wide b).recurrenceHorizon (H 1 2) ↔ l = false) := by
  have p : H 2 1 = Relative.contrast wide unit := by
    funext n
    simp [common_counts 2 1 (by decide) (by decide),Relative.contrast,wide,unit]
  have r : H 1 2 = Relative.contrast unit wide := by
    funext n
    simp [common_counts 1 2 (by decide) (by decide),Relative.contrast,wide,unit]
  rw [p,r]
  exact matched (fun n => by unfold wide; positivity) (fun _ => Nat.zero_lt_one) hb
    (p ▸ positive) l

end R2D.Proofs.HorizonRecovery
