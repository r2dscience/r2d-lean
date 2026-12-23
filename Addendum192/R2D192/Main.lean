import R2D192.Assembly
import R2D192.Classification
import R2D192.Scalar

/-!
# The counting and comparison theorems together

The unit P is the common crossover length. The following are statements
about scores. Equating a mean score with a physical change of area is an
extra premise, explicit in the last theorem.
-/

noncomputable section
namespace R2D192
open Real

variable {J : ℝ → ℝ → ℝ} {r P q g : ℝ}

theorem coefficient_identity (hp : 0 < P)
    (bal : J P P + J (-P) P = 4*P^2) :
    (J P P - J (-P) P)/P^2 = 4 - 2*J (-P) P/P^2 := by
  field_simp
  linarith

theorem homogeneous_four (hp : 0 < P) (s : Calibrated J P r) :
    4*r = 4 ↔ SameAfter J P := by
  rw [classify_joint hp s, duplicate_iff hp]
  constructor <;> intro h <;> linarith

theorem same_iff_square (hp : 0 < P) (s : Calibrated J P r) :
    SameAfter J P ↔ ∀ a b, J a b = (a+b)^2 := by
  rw [classify_joint hp s, duplicate_iff hp]
  constructor
  · rintro rfl a b
    unfold joint
    ring
  · intro h
    have e := h 1 1
    unfold joint at e
    linarith

/-- Two settings leave the individual squares undetermined. -/
theorem two_settings :
    scoreDiff 1 1 1 2 2 4 = 27 ∧ scoreDiff 2 (1/2) 1 2 2 4 = 27 ∧
      scoreDiff (1/2) 2 1 2 2 4 = 243/4 := by
  norm_num [scoreDiff]

/-- A concrete four-record comparison at the half coefficient. -/
theorem four_records (a b : ℝ) :
    joint (1/2) a b = (3*(a+b)^2+(a-b)^2)/4 := by
  unfold joint
  ring

variable {ι α β : Type*} [Fintype ι] [DecidableEq α] [DecidableEq β]

theorem classified_mean (s : Calibrated J P r)
    (hq : 0 < q) (hg : 0 < g) (prod : q*g = P^2)
    (X : ι → α) (f : α → β) :
    meanResponse J q g X (f ∘ X) =
      4*r*P^2 * (readingEntropy X - readingEntropy (f ∘ X)) := by
  rw [mean_response, log_loss_entropy, s.contrast q g hq hg prod]

theorem four_iff_same [Nonempty ι] (hp : 0 < P) (s : Calibrated J P r)
    (hq : 0 < q) (hg : 0 < g) (prod : q*g = P^2)
    (X : ι → α) (f : α → β) (d : ∀ i, width (f ∘ X) i = 2*width X i) :
    meanResponse J q g X (f ∘ X) = 4*P^2*log 2 ↔ SameAfter J P := by
  rw [mean_response, log_loss_doubling X f d, s.contrast q g hq hg prod,
      mul_left_inj' (log_pos (by norm_num : (1:ℝ) < 2)).ne',
      mul_left_inj' (sq_pos_of_pos hp).ne', homogeneous_four hp s]

/-- Even a fully multiplicative count with a balanced comparison allows two. -/
theorem half_doubling [Nonempty ι] (q g : ℝ) (X : ι → α) (f : α → β)
    (d : ∀ i, width (f ∘ X) i = 2*width X i) :
    meanResponse (joint (1/2)) q g X (f ∘ X) = 2*(q*g)*log 2 := by
  rw [mean_response, log_loss_doubling X f d, joint_contrast]
  ring

/-- Corollary 192.2 needs only the crossover sum and the measured
contrast at the selected setting. No homogeneity is used. -/
theorem area_from_contrast
    [Nonempty ι]
    (balanced : J P P + J (-P) P = 4*P^2)
    (stable : J q g - J (-q) g = J P P - J (-P) P)
    (X : ι → α) (f : α → β) (d : ∀ i, width (f ∘ X) i = 2*width X i)
    (area : ℝ) (readout : area = meanResponse J q g X (f ∘ X)) :
    area = 4*P^2*log 2 ↔ J (-P) P = 0 := by
  rw [readout, mean_response, log_loss_doubling X f d, stable,
      mul_left_inj' (log_pos (by norm_num : (1:ℝ) < 2)).ne', null_iff_four balanced]

theorem conditional_area [Nonempty ι] (hp : 0 < P) (s : Calibrated J P r)
    (hq : 0 < q) (hg : 0 < g) (prod : q*g = P^2)
    (X : ι → α) (f : α → β) (d : ∀ i, width (f ∘ X) i = 2*width X i)
    (area : ℝ) (readout : area = meanResponse J q g X (f ∘ X)) :
    area = 4*P^2*log 2 ↔ J (-P) P = 0 := by
  rw [readout, four_iff_same hp s hq hg prod X f d, cancellation_iff_same hp s]

end R2D192
