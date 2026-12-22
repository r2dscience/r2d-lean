import R2DProofs.RecursivePairs

/-!
# Matching the depth, multiplicity and interval comparison

Only one reading survives, without an auxiliary reference. Index n
denotes a separate comparison of depth n. We choose the multiplicity
2^n and one unit as the two step sizes. That calibration is explicit.
A route or a lower identity is never supplied to the observer.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.NoReference
open R2D.PartI R2D.PartI.Carry RecursivePairs Horizons MetricRead Filter

def pair (l : Bool) (n : ℕ) (x : Level n) : Record := (x.1,top l n x)
def read (l : Bool) (n b d r : ℕ) :=
  Recovery185.observed (fun _ : Level n => ()) (pair l n) b d r

theorem distinguish (l : Bool) (m : ℕ) {b d r : ℕ} (h : OnlyFirst b d r) :
    Determines (read l (m+1) b d r) Prod.fst ∧
    (Determines (read l (m+1) b d r) (top l (m+1)) ↔ l = true) := by
  have k := Recovery185.only_d (fun _ : Level (m+1) => ()) (pair l (m+1)) h
  refine ⟨(determines_iff _ _).mpr (fun x y e => ((k x y).mp e).2),?_⟩
  rw [← (both_directions l m).2,determines_iff,determines_iff]
  simp only [read,k,pair,true_and]

theorem recur (l : Bool) (m : ℕ) {b d r : ℕ} (h : OnlyFirst b r d) :
    Determines (read l (m+1) b d r) (top l (m+1)) ∧
    (Determines (read l (m+1) b d r) Prod.fst ↔ l = true) := by
  have k := Recovery185.only_r (fun _ : Level (m+1) => ()) (pair l (m+1)) h
  refine ⟨(determines_iff _ _).mpr (fun x y e => ((k x y).mp e).2),?_⟩
  rw [← (both_directions l m).1,determines_iff,determines_iff]
  simp only [read,k,pair,true_and]

/-- Select a count pair supplied by the same hierarchy. The trial
failure does not imply either pattern of inference about the answers. -/
theorem comparison (l : Bool) (b : ℕ) (hb : 0 < b) :
    Tendsto (H 2 1) atTop atTop ∧ Tendsto (H 1 2) atTop atBot ∧
    ∀ᶠ n in atTop,
      (∀ e, Nat.card {x : Level n // top l n x = e} = wide n) ∧
      OnlyFirst b (wide n) 1 ∧ ¬ Determines (top l n) id ∧
      Determines (read l n b (wide n) 1) Prod.fst ∧
      (Determines (read l n b (wide n) 1) (top l n) ↔ l = true) ∧
      Determines (read l n b 1 (wide n)) (top l n) ∧
      (Determines (read l n b 1 (wide n)) Prod.fst ↔ l = true) := by
  have h : H 2 1 = Relative.contrast wide unit := by
    funext n
    simp [common_counts 2 1 (by decide) (by decide),Relative.contrast,wide,unit]
  have up : Tendsto (Relative.contrast wide unit) atTop atTop := h ▸ positive
  have good := (gravitational wide unit (by intro; unfold wide; positivity)
    (fun _ => Nat.zero_lt_one)).mp up b hb
  refine ⟨positive,negative, (good.and (eventually_ge_atTop 1)).mono ?_⟩
  rintro (_|m) ⟨ok,p⟩
  · omega
  · have d := distinguish l m ok
    exact ⟨multiplicity l _,ok,path_lost l m,d.1,d.2,recur l m ok⟩

/-- Separate from the growing family above, one may fix any positive
depth and vary the comparison geometry on that fixed domain.
This version uses the original Part I predicates at the limit. -/
theorem fixed_depth (l : Bool) (m b : ℕ) (hb : 0 < b) :
    let v := HorizonRecovery.view (fun _ => ()) (pair l (m+1))
    ((v wide unit b).distinctionHorizon (H 2 1) ↔ l = false) ∧
    ((v unit wide b).recurrenceHorizon (H 1 2) ↔ l = false) := by
  have p : H 2 1 = Relative.contrast wide unit := by
    funext n
    simp [common_counts 2 1 (by decide) (by decide),Relative.contrast,wide,unit]
  have r : H 1 2 = Relative.contrast unit wide := by
    funext n
    simp [common_counts 1 2 (by decide) (by decide),Relative.contrast,wide,unit]
  have hw : ∀ n, 0 < wide n := by intro; unfold wide; positivity
  have hu : ∀ n, 0 < unit n := fun _ => Nat.zero_lt_one
  have g := (both_directions l m).2
  have q := (both_directions l m).1
  dsimp only
  rw [p,r,HorizonRecovery.gravity_iff _ _ hw hu hb (p ▸ positive),
    HorizonRecovery.quantum_iff _ _ hu hw hb (r ▸ negative)]
  simp only [HorizonRecovery.first,HorizonRecovery.second,pair,determines_iff,Prod.mk.injEq,
    true_and] at g q ⊢
  rw [g,q]
  cases l <;> simp

end R2D.Proofs.NoReference
