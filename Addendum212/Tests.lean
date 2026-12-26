import R2D212

set_option autoImplicit false

section CountingExamples
open R2D212.Counts

example : fraction 8 4 4 < fraction 12 4 4 := by
  rw [same_visible.1, same_visible.2]
  norm_num

example : occurrences ({0, 1} : Finset ℕ) (fun i => if i = 0 then 1 else 4)
    (fun i => if i = 0 then 6 else 0) = 11 := by
  norm_num [occurrences]

example : marks ({0} : Finset ℕ) (fun _ => 3) (fun _ => 1)
    (fun _ => 2) (fun _ => 3) = 9 := by norm_num [marks]

example (n f k a : ℕ → ℤ) (s : Finset ℕ) :
    marks s (n+k) (f-k) a a = marks s n f a a := by
  rw [← sub_eq_zero, marks_change]
  simp

example : ¬ (0 ≤ (3:ℤ) + 2 ∧ 0 ≤ (1:ℤ) - 2) := by
  rw [admissible]
  norm_num

end CountingExamples

section ShellExamples
open R2D212.Shell R2D212.Clock Real

example (x : ℝ) : gain x 0 = 0 := by simp [gain]

example : gain (1/16) (1/2) = 5/192 := by norm_num [gain]

example : P (1/2) + P (-(1/2)) = 0 := by norm_num [P]

example (a : ℝ) : angle (1/16) (1/2) a (2*π) = angle (1/16) (1/2) 0 (2*π) :=
  (four_marks (by constructor <;> norm_num) a).2.1

example : weight (1/16) 1 (1/2) < weight (1/16) 1 (-(1/2)) := by
  norm_num [weight]

example : 295 < R2D212.Nominal.p * gain R2D212.Nominal.x R2D212.Nominal.e :=
  lt_trans (by norm_num) R2D212.Nominal.shell_metres.1

example (a t : ℝ) (h : Band (1/16) (1/2)) :
    let v := time (1/16) (1/2) 1 a
    let f := fraction (1/16) (1/2) 1
    let w := weight (1/16) 1
    contrast f (v (2*π)) (t+v (π/2)) (t+v (3*π/2)) /
      (2 * (f * periodCoefficient (1/16) (1/2) w - outwardCoefficient (1/16) (1/2) w)) = a :=
  recover_from_times h (by norm_num) a t

end ShellExamples

section ClockExamples
open R2D212.Turns R2D212.Clock Real

example : B (1 / 16) (1 / 2) = 51 / 64 := by
  norm_num [B]

example : turn (1 / 16) (2 / Real.sqrt 51) (1 + 1 / 2) =
    turn (1 / 16) (2 / Real.sqrt 51) (1 - 1 / 2) := by
  apply sub_eq_zero.mp
  rw [turn_difference, div_pow, Real.sq_sqrt (by norm_num : (0:ℝ) ≤ 51)]
  norm_num [B]

example (e : ℝ) (w : ℝ → ℝ) (t : ℝ) :
    along e w (2 * π - t) = along e w t :=
  reflected_mark _ _ _

example (w : ℝ → ℝ) :
    perturb w (1 / 2) + perturb w (-(1 / 2)) =
      3 / 8 * (w (1 / 2) - w (-(1 / 2))) := by
  rw [perturb_pair]
  ring

example : (20 : ℝ) < 20 + 2 * 3 ∧ (100 : ℝ) + 2 * (-4) < 100 :=
  opposite_changes 20 100 (by norm_num) (by norm_num) (by norm_num)

example : contrast (1 / 4) 96 27 (96 - 27) = -6 := by
  norm_num [contrast]

example : (1 : ℝ) / (2 * (1 / 4 * (-2) - 1 / 2)) = -(1 / 2) :=
  recover_parameter (by norm_num) (by norm_num) (by norm_num) (by norm_num)

example : 0 < (5 : ℝ) - 3 / 2 ∧ (5 : ℝ) - 3 / 2 < 5 :=
  reduced_angle (by norm_num) (by norm_num) (by norm_num)

example (p e : ℝ) : HasDerivAt (radius p e) (p * e) (π / 2) :=
  radius_at_crossing _ _

end ClockExamples

section FitTests
open R2D212.Fit

-- Both sets have the identity design, so the retained response is 5 − 2.
example : retained (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun _ _ h => h)
    LinearMap.id 2 5 = 3 := by
  have h := solve_design (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun _ _ h => h) 2
  simp only [LinearMap.id_apply] at h
  norm_num [retained, h]

-- The training response can be nonzero and still be absorbed exactly.
example : retained (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun _ _ h => h)
    LinearMap.id 7 7 = 0 :=
  absorbed (LinearMap.id : ℝ →ₗ[ℝ] ℝ) (fun _ _ h => h) LinearMap.id 7

example (y : ℝ) : dist (y - (1 : ℝ) • (3 : ℝ)) (y - (-1 : ℝ) • (3 : ℝ)) = 6 := by
  rw [separation]
  norm_num [Real.norm_eq_abs]

-- At exact contact the closed balls have a common point.
example (y : ℝ) :
    ¬ Disjoint (Metric.closedBall (y - (1 : ℝ) • (3 : ℝ)) 3)
        (Metric.closedBall (y - (-1 : ℝ) • (3 : ℝ)) 3) := by
  rw [closed_balls_iff _ _ _ _ (by norm_num)]
  norm_num [Real.norm_eq_abs]

example (y : ℝ) :
    Disjoint (Metric.closedBall (y - (1 : ℝ) • (3 : ℝ)) 2)
        (Metric.closedBall (y - (-1 : ℝ) • (3 : ℝ)) 2) := by
  rw [closed_balls_iff _ _ _ _ (by norm_num)]
  norm_num [Real.norm_eq_abs]

-- One response of six in four rows gives RMS three.
example : rms (EuclideanSpace.single (0 : Fin 4) (6 : ℝ)) = 3 := by
  rw [rms, EuclideanSpace.norm_single]
  have h : Real.sqrt 4 = 2 := by
    rw [Real.sqrt_eq_iff_eq_sq (by norm_num) (by norm_num)]
    norm_num
  norm_num [Real.norm_eq_abs, h]

end FitTests

section PassageTests
open R2D212.Passage
open scoped Classical

-- An unresponsive row changes neither the gain nor the comparison.
example : (rows ({0} : Finset ℕ) (fun _ => 5) (fun _ => 0)).gain = 0 := by
  rw [Scores.gain_zero_iff]
  simp [rows]

example (x a : ℝ) :
    (rows ({0} : Finset ℕ) (fun _ => 5) (fun _ => 0)).rms x =
    (rows ({0} : Finset ℕ) (fun _ => 5) (fun _ => 0)).rms a := by
  apply Scores.inactive
  simp [rows]

-- Row responses of five and ten produce weights 25 and 100.
example : (rows ({0, 1} : Finset ℕ) (fun _ => 2)
    (fun i => if i = 0 then 5 else 10)).center = 6 / 25 := by
  norm_num [Scores.center, rows]

example : (twoRows 0).center = 1 / 5 := by
  norm_num [twoRows, Scores.center, rows]

example : (twoRows 1).center = -(1 / 10) := by
  norm_num [twoRows, Scores.center, rows]

example : (pool {0, 1} twoRows).center = 1 / 20 := example_center

example : eachCount four id {0, 1} twoRows 0 = 1 := example_counts.2.2.1

example : pooledCount four id {0, 1} twoRows 0 = 2 := example_counts.2.2.2

-- Equal parameter values still count as two distinct labels.
example : eachCount ({0, 1, 2} : Finset ℕ) (fun i => if i = 2 then 1 else 0)
    {0, 1} twoRows 0 = 2 := by
  rw [bracket_count _ _ _ _ _
    ⟨1, by simp, by norm_num [twoRows, rows], by norm_num [Scores.center, twoRows, rows]⟩
    ⟨0, by simp, by norm_num [twoRows, rows], by norm_num [Scores.center, twoRows, rows]⟩]
  norm_num [Finset.filter_insert, Finset.filter_singleton]

-- Test both endpoints and a strict failure at a positive center.
example : window (1 / 100) 0 (1 / 50) := by rw [zero_window _ _ (by norm_num)]; norm_num
example : window (1 / 100) 0 0 := by rw [zero_window _ _ (by norm_num)]; norm_num
example : ¬window (1 / 100) 0 (1 / 49) := by rw [zero_window _ _ (by norm_num)]; norm_num

end PassageTests
