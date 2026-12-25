import R2D206.Reversal
import Mathlib.Tactic.NormNum

/-!
# A reciprocal integer comparison with incompatible mixed settings

The two input marks are signed integer pairs. The output count is an integer
in a finite interval. Its restriction to every ray has exact square scaling.
-/

namespace R2D206.Counter
set_option autoImplicit false

abbrev Mark := ℤ × ℤ

def dot (x y : Mark) : ℤ := x.1 * y.1 + x.2 * y.2

def wedge (x y : Mark) : ℤ := x.1 * y.2 - x.2 * y.1

def size (x : Mark) : ℤ := x.1^2 + x.2^2

def J (x : Mark) : Mark := (-x.2, x.1)

def clip (a b : ℤ) : ℤ := min (2 * (a + b)) (max 0 (3 * a - b))

def K (x y : Mark) : ℤ := clip (dot x y ^ 2) (wedge x y ^ 2)

theorem total (x y : Mark) :
    dot x y ^ 2 + wedge x y ^ 2 = size x * size y := by
  unfold dot wedge size
  ring

theorem range_K (x y : Mark) : 0 ≤ K x y ∧ K x y ≤ 2 * (size x * size y) := by
  rw [← total, K, clip]
  exact ⟨le_min (mul_nonneg (by decide) (add_nonneg (sq_nonneg _) (sq_nonneg _)))
    (le_max_left _ _), min_le_left _ _⟩

/-- Classify the first K labels of the finite comparison as positive. -/
def positive (x y : Mark) : Finset ℕ :=
  (Finset.range (2 * (size x * size y)).toNat).filter (fun i => i < (K x y).toNat)

theorem card_positive (x y : Mark) : ((positive x y).card : ℤ) = K x y := by
  obtain ⟨h1,h2⟩ := range_K x y
  have h : positive x y = Finset.range (K x y).toNat := by
    ext i
    simp only [positive, Finset.mem_filter, Finset.mem_range]
    exact ⟨And.right, fun hi => ⟨lt_of_lt_of_le hi (Int.toNat_le_toNat h2), hi⟩⟩
  rw [h, Finset.card_range, Int.toNat_of_nonneg h1]

theorem reciprocal (x y : Mark) : K x y = K y x := by
  have h₁ : dot x y = dot y x := by unfold dot; ring
  have h₂ : wedge x y = -wedge y x := by unfold wedge; ring
  rw [K, K, h₁, h₂, neg_sq]

theorem even_left (x y : Mark) : K (-x) y = K x y := by
  have h₁ : dot (-x) y = -dot x y := by simp only [dot, Prod.fst_neg, Prod.snd_neg]; ring
  have h₂ : wedge (-x) y = -wedge x y := by simp only [wedge, Prod.fst_neg, Prod.snd_neg]; ring
  rw [K, K, h₁, h₂, neg_sq, neg_sq]

theorem even_right (x y : Mark) : K x (-y) = K x y := by
  rw [reciprocal, even_left, reciprocal]

theorem axis_swap (x y : Mark) : K x.swap y.swap = K x y := by
  have h₁ : dot x.swap y.swap = dot x y := by simp [dot, add_comm]
  have h₂ : wedge x.swap y.swap = -wedge x y := by simp [wedge]
  rw [K, K, h₁, h₂, neg_sq]

theorem axis_reversal (x y : Mark) : K (-x.1, x.2) (-y.1, y.2) = K x y := by
  have h₁ : dot (-x.1, x.2) (-y.1, y.2) = dot x y := by simp [dot]
  have h₂ : wedge (-x.1, x.2) (-y.1, y.2) = -wedge x y := by simp [wedge]; ring
  rw [K, K, h₁, h₂, neg_sq]

theorem clip_complement (a b : ℤ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    clip a b + clip b a = 2 * (a + b) := by
  unfold clip
  omega

theorem complementary (x y : Mark) :
    K x y + K (J x) y = 2 * (size x * size y) := by
  have h₁ : dot (J x) y = wedge x y := by simp [dot, J, wedge]; ring
  have h₂ : wedge (J x) y = -dot x y := by simp [dot, J, wedge]; ring
  rw [← total, K, K, h₁, h₂, neg_sq]
  exact clip_complement _ _ (sq_nonneg _) (sq_nonneg _)

theorem self (x : Mark) : K x x = 2 * (size x * size x) := by
  have h : wedge x x = 0 := by unfold wedge; ring
  rw [K, clip, h, ← total, h]
  have := sq_nonneg (dot x x)
  simp only [sq (0:ℤ), mul_zero]
  omega

theorem opposite (x : Mark) : K (J x) x = 0 := by
  have h := complementary x x
  rw [self] at h
  omega

theorem square_scaling (x y : Mark) (n : ℤ) :
    K (n • x) y = n ^ 2 * K x y := by
  have hd : dot (n • x) y = n * dot x y := by
    simp only [dot, Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, Int.cast_id]
    ring
  have hw : wedge (n • x) y = n * wedge x y := by
    simp only [wedge, Prod.smul_fst, Prod.smul_snd, zsmul_eq_mul, Int.cast_id]
    ring
  rw [K, K, hd, hw, mul_pow, mul_pow, clip, clip,
      mul_min_of_nonneg _ _ (sq_nonneg n), mul_max_of_nonneg _ _ (sq_nonneg n), mul_zero]
  congr 1
  · ring
  congr 1
  ring

/-- A single reference suffices for the failure of mixed replacement. -/
def score (x : Mark) : ℤ := K x (2,1)

theorem four_scores :
    score (1,0) = 10 ∧ score (0,1) = 0 ∧ score (1,1) = 20 ∧ score (-1,1) = 0 := by
  decide

def u : Mark := (1,1)
def v : Mark := (1,0)

theorem mixed_failure :
    score (u+v) + score (u-v) = 50 ∧ 2 * score u + 2 * score v = 60 := by
  decide

theorem not_parallelogram : ¬Reversal.Parallelogram (fun x => (score x : ℝ)) := by
  intro h
  have e : score (u+v) + score (u-v) = 2 * score u + 2 * score v := by
    apply Int.cast_injective (α := ℝ)
    push_cast
    exact h u v
  rw [mixed_failure.1, mixed_failure.2] at e
  norm_num at e

theorem nine_totals :
    (∑ i, ∑ j, score (Reversal.references u v j + Reversal.turns u v i)) = 480 ∧
    (∑ i, ∑ j, score (Reversal.references u v j - Reversal.turns u v i)) = 460 := by
  simp only [Fin.sum_univ_three]
  decide

theorem mixed_difference : Reversal.D (fun x => (score x : ℝ)) u v = 20 := by
  simp only [Reversal.D, Reversal.meeting, Finset.sum_sub_distrib]
  have h₁ := congrArg (Int.cast : ℤ → ℝ) nine_totals.1
  have h₂ := congrArg (Int.cast : ℤ → ℝ) nine_totals.2
  push_cast at h₁ h₂
  rw [h₁, h₂]
  norm_num

end R2D206.Counter
