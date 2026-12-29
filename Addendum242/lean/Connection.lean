/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Horizon
import Gains

/-!
# R²D Addendum 242 · Joining the area comparison to the gap comparison

In the real interpretation D is the dimensionless area change. The supplied
log gain g plus the mean log identification v equals the log branching B.
The additive law D = N g comes from Addendum 241. The new observation is
the ratio of the accessible spacings, written (N a)/(L b).
-/
namespace R2D.A242.Connection
open R2D.A241 Gain

variable {A : Type} [Add A] [Zero A] (law : Laws A)
include law

theorem iterated_sum (m n : Nat) (g : A) :
    times m (times n g) = times (m*n) g := by
  induction m with
  | zero => rw [Nat.zero_mul,times,times]
  | succ m ih => rw [times,ih,Nat.succ_mul,split_times law]

/-- When the local count L is held fixed the two gap readings determine
N a / b. Equality of D and of N a / b fixes b g / a. We use only the
cross-multiplied form, which needs no division on A. -/
theorem invariant_gain {N K a b c d : Nat} {g h : A} (kpos : 0 < K)
    (area : times N g = times K h) (spectral : (N*a)*d = (K*c)*b) :
    times (b*c) g = times (d*a) h := by
  apply law.scale K _ _ kpos
  rw [iterated_sum law, iterated_sum law]
  calc
    times (K*(b*c)) g = times ((K*c)*b) g := by rw [show K*(b*c) = K*c*b by ac_rfl]
    _ = times ((N*a)*d) g := by rw [spectral]
    _ = times (d*a) (times N g) := by rw [iterated_sum law, show N*a*d=d*a*N by ac_rfl]
    _ = times (K*(d*a)) h := by rw [area,iterated_sum law,Nat.mul_comm (d*a) K]

variable {X Q : Type} {q : X → Q} {c s : X → Tally}

/-- Two readable quantities together can still leave both factors
unreadable. This implication does not assume a nonzero area change. -/
theorem gain_per_observed_step (g : X → A) (pos : ∀ x, 0 < (c x).N)
    (lread : Retains q (fun x => (c x).L))
    (area : Retains q (fun x => times (c x).N (g x)))
    (spectral : ReadsRate q (fun x => combine (c x) (s x))) :
    ∀ x y, q x = q y →
      times ((s x).L * (s y).N) (g x) = times ((s y).L * (s x).N) (g y) := by
  intro x y eq
  have w := (determined_iff_constant _ _).mp spectral x y eq
  change ((c x).N*(s x).N)*((c y).L*(s y).L) =
         ((c y).N*(s y).N)*((c x).L*(s x).L) at w
  apply invariant_gain law (pos y) (area x y eq)
  have ll : (c x).L = (c y).L := lread x y eq
  rw [ll] at w
  apply Nat.mul_right_cancel (c y).local_pos
  calc
    _ = ((c x).N*(s x).N)*((c y).L*(s y).L) := by ac_rfl
    _ = _ := w
    _ = _ := by ac_rfl

/-- Complete-record counterpart of Theorem 241.4. -/
theorem count_and_mean (B : A) (g v : X → A) (pos : ∀ x, 0 < (c x).N)
    (lread : Retains q (fun x => (c x).L))
    (rel : ∀ x, g x + v x = B)
    (nz : ∀ x, times (c x).N (g x) ≠ 0)
    (area : Retains q (fun x => times (c x).N (g x))) :
    ReadsRate q c ↔ Retains q v := by
  have t : ∀ x y, q x = q y → (SameRate (c x) (c y) ↔ v x = v y) := by
    intro x y e
    rw [same_local_iff (lread x y e)]
    exact count_iff_mean law (pos x) (nz x) rfl (area x y e) (rel x) (rel y)
  rw [determined_iff_constant]
  exact ⟨fun r x y e => (t x y e).mp (r x y e),
         fun r x y e => (t x y e).mpr (r x y e)⟩

/-- Given a readable nonzero D, L and gap ratio, identifying the mean
log identification is equivalent to identifying the relative step count. -/
theorem mean_iff_step_ratio (B : A) (g v : X → A)
    (pos : ∀ x, 0 < (c x).N) (stepPos : ∀ x, 0 < (s x).N)
    (lread : Retains q (fun x => (c x).L))
    (rel : ∀ x, g x + v x = B)
    (nz : ∀ x, times (c x).N (g x) ≠ 0)
    (area : Retains q (fun x => times (c x).N (g x)))
    (spectral : ReadsRate q (fun x => combine (c x) (s x))) :
    Retains q v ↔ ReadsRate q s :=
  (count_and_mean law B g v pos lread rel nz area).symm.trans
    (relative_steps_iff pos stepPos spectral)

/-- Theorem 242.7 in a single statement. Start with the individual log
balance at each enclosing step and the two actual, calibrated energy
changes. The endpoint area law and the observed ratio law are derived
here. The energy readings and the logarithmic quantities may inhabit
different spaces. The conclusions are the invariant and the two
equivalences of recoverability, all for the same complete record. -/
theorem joint_reading {E : Type} [Zero E] [Add E] [Mul E]
    (ad : Calibration.AddLaws E) (pr : Calibration.ProductLaws E)
    (u : X → E) (unit : ∀ x, u x ≠ 0)
    (B : A) (m z : X → Nat → A) (D g v : X → A)
    (pos : ∀ x, 0 < (c x).N) (stepPos : ∀ x, 0 < (s x).N)
    (balance : ∀ x i, i < (c x).N → m x (i+1) + z x i = m x i + B)
    (average : ∀ x, total (c x).N (z x) = times (c x).N (v x))
    (rel : ∀ x, g x + v x = B)
    (ends : ∀ x, m x 0 + D x = m x (c x).N)
    (nz : ∀ x, D x ≠ 0)
    (lread : Retains q (fun x => (c x).L)) (area : Retains q D)
    (measured : RatioRead q
      (fun x => Calibration.times (s x).N (Calibration.times (c x).N (u x)))
      (fun x => Calibration.times (s x).L (Calibration.times (c x).L (u x)))) :
    (∀ x y, q x = q y →
      times ((s x).L * (s y).N) (g x) = times ((s y).L * (s x).N) (g y)) ∧
    (ReadsRate q c ↔ Retains q v) ∧ (Retains q v ↔ ReadsRate q s) := by
  have delta (x : X) : D x = times (c x).N (g x) :=
    passage law (m x) (z x) _ (balance x) (average x) (rel x) (ends x)
  have nonzero (x : X) : times (c x).N (g x) ≠ 0 := by
    rw [← delta x]
    exact nz x
  have seen : Retains q (fun x => times (c x).N (g x)) :=
    fun x y e => (delta x).symm.trans ((area x y e).trans (delta y))
  have gaps := (observed_gaps_iff (q := q) (c := c) (d := s) ad pr unit).mp measured
  exact ⟨gain_per_observed_step law g pos lread seen gaps,
         count_and_mean law B g v pos lread rel nonzero seen,
         mean_iff_step_ratio law B g v pos stepPos lread rel nonzero seen gaps⟩
end R2D.A242.Connection
