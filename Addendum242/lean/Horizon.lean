/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Comparison
import Calibration

/-!
# R²D Addendum 242 · A quantum comparison at a gravitational horizon

All propositions refer to one map q of complete surviving observations
and one choice of counted cycles c. Absolute units can vary across histories.
-/
namespace R2D.A242
open R2D.A241 Calibration

variable {X Q A : Type} [Zero A] [Add A] {q : X → Q} {c d : X → Tally}
variable {u : X → A} (laws : AddLaws A)
include laws

/-- The two elementary spacings suffice with no independent reading of L. -/
theorem pair_decoder (nz : ∀ x, u x ≠ 0)
    (upper : Retains q (fun x => times (c x).N (u x)))
    (lower : Retains q (fun x => times (c x).L (u x))) :
    ReadsRate q c := by
  apply (determined_iff_constant _ _).mpr
  intro x y eq
  exact equal_pairs laws (nz x) (upper x y eq) (lower x y eq)

/-- Four energy endpoints. Each pair spans one occupation on that
channel. Its zero, its starting occupation and its scale may be hidden. -/
theorem four_endpoints (nz : ∀ x, u x ≠ 0)
    (a b : X → A) (m n : X → Nat)
    (hs : Retains q (fun x => level (a x) (times (c x).N (u x)) (m x)))
    (hf : Retains q (fun x => level (a x) (times (c x).N (u x)) (m x+1)))
    (ls : Retains q (fun x => level (b x) (times (c x).L (u x)) (n x)))
    (lf : Retains q (fun x => level (b x) (times (c x).L (u x)) (n x+1))) :
    ReadsRate q c := by
  apply (determined_iff_constant _ _).mpr
  intro x y eq
  exact endpoints_recover laws (nz x) (hs x y eq) (hf x y eq) (ls x y eq) (lf x y eq)

/-- Incompatibility for actual pairs of calibrated readings. -/
theorem no_joint_pair (nz : ∀ x, u x ≠ 0) (hidden : Hidden q c) :
    ¬ (Retains q (fun x => times (c x).N (u x)) ∧
       Retains q (fun x => times (c x).L (u x))) := by
  rintro ⟨h,l⟩
  exact (hidden_iff_no_decoder q c).mp hidden (pair_decoder laws nz h l)

section Relative
variable [Mul A] (mul : ProductLaws A)
include mul

/-- Equality of ratios is expressed by cross-products. -/
def RatioRead (q : X → Q) (a b : X → A) : Prop :=
  ∀ x y, q x = q y → a x * b y = a y * b x

theorem elementary_ratio_iff (nz : ∀ x, u x ≠ 0) :
    RatioRead q (fun x => times (c x).N (u x)) (fun x => times (c x).L (u x)) ↔
      ReadsRate q c := by
  rw [determined_iff_constant]
  constructor
  · intro r x y eq
    exact (ratio_iff laws mul (nz x) (nz y)).mp (r x y eq)
  · intro r x y eq
    exact (ratio_iff laws mul (nz x) (nz y)).mpr (r x y eq)

/-- Strongest exclusion. Even a ratio alone would recover the directed rate. -/
theorem incompatibility (nz : ∀ x, u x ≠ 0) (h : Hidden q c) :
    ¬ RatioRead q (fun x => times (c x).N (u x))
                  (fun x => times (c x).L (u x)) :=
  fun r => (hidden_iff_no_decoder _ _).mp h ((elementary_ratio_iff laws mul nz).mp r)

/-- A jump in each channel can span a different number of native steps. -/
theorem observed_gaps_iff (nz : ∀ x, u x ≠ 0) :
    RatioRead q (fun x => times (d x).N (times (c x).N (u x)))
                (fun x => times (d x).L (times (c x).L (u x))) ↔
    ReadsRate q (fun x => combine (c x) (d x)) := by
  have e := elementary_ratio_iff (c := fun x => combine (c x) (d x)) (q := q) laws mul nz
  simpa only [nested_copies laws, combine, Nat.mul_comm] using e

/-- An exact statement for the two accessible energy changes, using the
same record at every stage. No equality of the two skip counts is assumed. -/
theorem recovery_iff_step_ratio (nz : ∀ x, u x ≠ 0)
    (cp : ∀ x, 0 < (c x).N) (dp : ∀ x, 0 < (d x).N)
    (r : RatioRead q (fun x => times (d x).N (times (c x).N (u x)))
                     (fun x => times (d x).L (times (c x).L (u x)))) :
    ReadsRate q c ↔ ReadsRate q d :=
  relative_steps_iff cp dp ((observed_gaps_iff laws mul nz).mp r)
end Relative
end R2D.A242
