import R2D187.Continuum
import R2D187.Wakes
import Mathlib.Analysis.Convex.Basic
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.Linarith

/-!
# Planar realizations of one rotation tree

A parent of horizontal width W gives each allowed residue r modulo q a
subinterval [2r w, (2r+1) w] measured from its left edge, where w = W/(2q).
The intervening gaps separate all siblings. The vertical extent is specified
independently by a positive, nonincreasing sequence starting at one.

The metric on ℝ × ℝ is the maximum of the two coordinate distances.
-/

noncomputable section

namespace Resolution.Strips

open R2D187 Filter Topology Set

structure Height where
  value : ℕ → ℝ
  start : value 0 = 1
  pos : ∀ n, 0 < value n
  anti : Antitone value

def width (q : ℕ → ℕ) : ℕ → ℝ
  | 0 => 1
  | n+1 => width q n / (2 * q n)

variable {q : ℕ → ℕ} (hv : ∀ i, 2 ≤ q i) (h : Height)

def left (a : Address q) : ℕ → ℝ
  | 0 => 0
  | n+1 => left a n + 2 * ((a n).val.val : ℝ) * width q (n+1)

def cell (h : Height) (a : Address q) (n : ℕ) : Set (ℝ × ℝ) :=
  Icc (left a n) (left a n + width q n) ×ˢ Icc 0 (h.value n)

include hv in
theorem width_pos (n : ℕ) : 0 < width q n := by
  induction n with
  | zero => exact zero_lt_one
  | succ n ih =>
    have hq : 0 < (q n : ℝ) := by exact_mod_cast (show 0 < q n by have := hv n; omega)
    exact div_pos ih (by positivity)

include hv in
theorem width_scale (n : ℕ) : 2 * (q n : ℝ) * width q (n+1) = width q n := by
  have hq : 0 < (q n : ℝ) := by exact_mod_cast (show 0 < q n by have := hv n; omega)
  rw [width, mul_div_cancel₀ _ (by positivity)]

include hv in
theorem width_bound (n : ℕ) : width q n ≤ (1/2 : ℝ)^n := by
  induction n with
  | zero => simp [width]
  | succ n ih =>
    have hq : 2 ≤ (q n : ℝ) := by exact_mod_cast hv n
    rw [width, pow_succ]
    apply le_trans _ (mul_le_mul_of_nonneg_right ih (by norm_num : (0:ℝ) ≤ 1/2))
    rw [← div_eq_mul_one_div]
    exact div_le_div_of_nonneg_left (width_pos hv n).le (by norm_num) (by linarith)

include hv in
theorem width_tends_zero : Tendsto (width q) atTop (𝓝 0) :=
  tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num))
    (fun n => (width_pos hv n).le) (width_bound hv)

theorem left_agree {a b : Address q} {n : ℕ} (ha : Agree n a b) : left a n = left b n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [left, left, ih (fun i hi => ha i (Nat.lt_succ_of_lt hi)), ha n (Nat.lt_succ_self n)]

theorem cell_agree {a b : Address q} {n : ℕ} (ha : Agree n a b) : cell h a n = cell h b n := by
  unfold cell
  rw [left_agree ha]

include hv in
theorem left_mono (a : Address q) (n : ℕ) : left a n ≤ left a (n+1) := by
  rw [left]
  exact le_add_of_nonneg_right (mul_nonneg (by positivity) (width_pos hv _).le)

include hv in
theorem right_lt (a : Address q) (n : ℕ) :
    left a (n+1) + width q (n+1) < left a n + width q n := by
  have hq : ((a n).val.val : ℝ) + 1 ≤ (q n : ℝ) := by exact_mod_cast (a n).val.isLt
  have hlt : 2 * ((a n).val.val : ℝ) + 1 < 2 * (q n : ℝ) := by linarith
  rw [left]
  linarith only [mul_lt_mul_of_pos_right hlt (width_pos hv (n+1)), width_scale hv n]

include hv in
theorem nested (a : Address q) (n : ℕ) : cell h a (n+1) ⊆ cell h a n := by
  intro x hx
  exact ⟨Icc_subset_Icc (left_mono hv a n) (right_lt hv a n).le hx.1,
    Icc_subset_Icc le_rfl (h.anti (Nat.le_succ n)) hx.2⟩

include hv in
theorem gap {a b : Address q} {n : ℕ} (hab : Agree n a b)
    (hlt : (a n).val.val < (b n).val.val) :
    left a (n+1) + width q (n+1) < left b (n+1) := by
  have hq : ((a n).val.val : ℝ) + 1 ≤ ((b n).val.val : ℝ) := by exact_mod_cast hlt
  have step : 2 * ((a n).val.val : ℝ) + 1 < 2 * ((b n).val.val : ℝ) := by linarith
  rw [left, left, left_agree hab]
  linarith only [mul_lt_mul_of_pos_right step (width_pos hv (n+1))]

include hv in
theorem siblings {a b : Address q} {n : ℕ} (hab : Agree n a b) (hne : a n ≠ b n) :
    Disjoint (cell h a (n+1)) (cell h b (n+1)) := by
  apply Set.disjoint_left.mpr
  intro x hx hy
  rcases lt_trichotomy (a n).val.val (b n).val.val with hlt | he | hgt
  · exact (gap hv hab hlt).not_le (hy.1.1.trans hx.1.2)
  · exact hne (Subtype.ext (Fin.ext he))
  · exact (gap hv (show Agree n b a from fun i hi => (hab i hi).symm) hgt).not_le
      (hx.1.1.trans hy.1.2)

def family (hv : ∀ i, 2 ≤ q i) (h : Height) : Family q (ℝ × ℝ) :=
  Nest.ofSiblings (cell h) (cell_agree h) (nested hv h)
    (fun _ _ => isCompact_Icc.prod isCompact_Icc)
    (fun a n => ⟨(left a n, 0), ⟨le_rfl, le_add_of_nonneg_right (width_pos hv n).le⟩,
      le_rfl, (h.pos n).le⟩)
    (siblings hv h)

theorem root (a : Address q) :
    (family hv h).cell a 0 = Icc 0 1 ×ˢ Icc 0 1 := by
  change cell h a 0 = _
  simp [cell, left, width, h.start]

theorem connected (a : Address q) (n : ℕ) : IsConnected ((family hv h).cell a n) :=
  (isConnected_Icc (le_add_of_nonneg_right (width_pos hv n).le)).prod
    (isConnected_Icc (h.pos n).le)

theorem convex (a : Address q) (n : ℕ) : Convex ℝ ((family hv h).cell a n) :=
  (convex_Icc _ _).prod (convex_Icc _ _)

theorem strict (a : Address q) (n : ℕ) :
    (family hv h).cell a (n+1) ⊂ (family hv h).cell a n := by
  apply (ssubset_iff_of_subset (nested hv h a n)).mpr
  refine ⟨(left a n + width q n, 0), ⟨⟨le_add_of_nonneg_right (width_pos hv n).le,
    le_rfl⟩, le_rfl, (h.pos n).le⟩, ?_⟩
  exact fun hx => (right_lt hv a n).not_le hx.1.2

/-- The width and the height are both attained by a pair of corners. -/
theorem diameter (a : Address q) (n : ℕ) :
    Metric.diam ((family hv h).cell a n) = max (width q n) (h.value n) := by
  have hw := (width_pos hv n).le
  have hh := (h.pos n).le
  apply le_antisymm
  · apply Metric.diam_le_of_forall_dist_le (hw.trans (le_max_left _ _))
    intro x hx y hy
    rw [Prod.dist_eq]
    apply max_le_max
    · have bound := Metric.dist_le_diam_of_mem isCompact_Icc.isBounded hx.1 hy.1
      rwa [Real.diam_Icc (le_add_of_nonneg_right hw), add_sub_cancel_left] at bound
    · have bound := Metric.dist_le_diam_of_mem isCompact_Icc.isBounded hx.2 hy.2
      rwa [Real.diam_Icc hh, sub_zero] at bound
  · have top : (left a n + width q n, h.value n) ∈ (family hv h).cell a n :=
      ⟨⟨le_add_of_nonneg_right hw, le_rfl⟩, hh, le_rfl⟩
    have bottom : (left a n, 0) ∈ (family hv h).cell a n :=
      ⟨⟨le_rfl, le_add_of_nonneg_right hw⟩, le_rfl, hh⟩
    have lower := Metric.dist_le_diam_of_mem ((family hv h).compact a n).isBounded top bottom
    simpa only [Prod.dist_eq, Real.dist_eq, add_sub_cancel_left, sub_zero, abs_of_nonneg hw,
      abs_of_nonneg hh] using lower

/-- This family shrinks precisely when the vertical extent disappears. -/
theorem shrinks_iff :
    (family hv h).Shrinks ↔ Tendsto h.value atTop (𝓝 0) := by
  rw [Nest.shrinks_iff_diam_tendsto]
  constructor
  · intro hdiam
    have bd := hdiam (fun i => unitRotation (hv i))
    simp only [diameter] at bd
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds bd
      (fun n => (h.pos n).le) (fun n => le_max_right _ _)
  · intro ht a
    simpa only [diameter, max_self] using (width_tends_zero hv).max ht

def flat : Height where
  value := fun _ => 1
  start := rfl
  pos := fun _ => zero_lt_one
  anti := fun _ _ _ => le_rfl

def thin : Height where
  value := fun n => (1/2 : ℝ)^n
  start := pow_zero _
  pos := fun _ => by positivity
  anti := fun _ _ hi => pow_le_pow_of_le_one (by norm_num) (by norm_num) hi

def thick : Height where
  value := fun n => (1 + (1/2 : ℝ)^n)/2
  start := by norm_num
  pos := fun _ => by positivity
  anti := fun _ _ hi => div_le_div_of_nonneg_right
    (add_le_add_left (pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) hi) _) (by norm_num)

theorem thin_limit : Tendsto thin.value atTop (𝓝 0) :=
  tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num) (by norm_num)

theorem thick_limit : Tendsto thick.value atTop (𝓝 (1/2)) := by
  rw [show (1/2 : ℝ) = (1 + 0)/2 by norm_num]
  exact (thin_limit.const_add 1).div_const 2

theorem thin_shrinks : (family hv thin).Shrinks :=
  (shrinks_iff hv thin).mpr thin_limit

theorem flat_not_shrinking : ¬ (family hv flat).Shrinks := by
  rw [shrinks_iff]
  exact fun ht => one_ne_zero (tendsto_nhds_unique (show Tendsto flat.value atTop (𝓝 1)
    from tendsto_const_nhds) ht)

theorem thick_not_shrinking : ¬ (family hv thick).Shrinks := by
  rw [shrinks_iff]
  exact fun ht => (by norm_num : (1/2 : ℝ) ≠ 0) (tendsto_nhds_unique thick_limit ht)

/-- A complete record fixes the horizontal coordinate. Its vertical fiber is
exactly the closed segment from zero to the limiting height. -/
theorem intersection (a : Address q) {L : ℝ} (ht : Tendsto h.value atTop (𝓝 L)) :
    (⋂ n, (family hv h).cell a n) = {((family hv thin).point a).1} ×ˢ Icc 0 L := by
  ext p
  rw [Set.mem_iInter]
  constructor
  · intro hp
    have hp0 : ∀ n, (p.1, 0) ∈ (family hv thin).cell a n :=
      fun n => ⟨(hp n).1, le_rfl, (thin.pos n).le⟩
    have e := (family hv thin).unique (thin_shrinks hv) a hp0
    have hx := congrArg Prod.fst e
    exact ⟨hx, (hp 0).2.1, ge_of_tendsto' ht (fun n => (hp n).2.2)⟩
  · intro hp n
    have e : p.1 = ((family hv thin).point a).1 := hp.1
    refine ⟨?_, hp.2.1, hp.2.2.trans (h.anti.le_of_tendsto ht n)⟩
    change p.1 ∈ Icc (left a n) (left a n + width q n)
    rw [e]
    exact ((family hv thin).point_mem a n).1

theorem thick_intersection (a : Address q) :
    (⋂ n, (family hv thick).cell a n) =
      {((family hv thin).point a).1} ×ˢ Icc 0 (1/2 : ℝ) :=
  intersection hv thick a thick_limit

theorem thick_diameter (a : Address q) (n : ℕ) :
    Metric.diam ((family hv thick).cell a n) = (1 + (1/2 : ℝ)^n)/2 := by
  rw [diameter]
  apply max_eq_right
  change width q n ≤ (1 + (1/2 : ℝ)^n)/2
  have hb := pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := n)
  linarith only [hb, width_bound hv n]

/-- Every step reduces diameter strictly, but the diameters tend to one half. -/
theorem thick_diameter_strict (a : Address q) :
    StrictAnti (fun n => Metric.diam ((family hv thick).cell a n)) := by
  apply strictAnti_nat_of_succ_lt
  intro n
  rw [thick_diameter, thick_diameter, pow_succ]
  linarith only [show (0 : ℝ) < (1/2 : ℝ)^n by positivity]

theorem thick_diameter_limit (a : Address q) :
    Tendsto (fun n => Metric.diam ((family hv thick).cell a n)) atTop (𝓝 (1/2)) := by
  simp only [thick_diameter]
  exact thick_limit

abbrev square : Set (ℝ × ℝ) := Icc 0 1 ×ˢ Icc 0 1

/-- Each finite cell is itself the continuous injective image of the
original square, including for the nonshrinking families. -/
theorem tuning (a : Address q) (n : ℕ) :
    ∃ f : square → ℝ × ℝ, Continuous f ∧ Function.Injective f ∧
      (family hv h).cell a n = Set.range f := by
  have hw := width_pos hv n
  have hh := h.pos n
  let f : square → ℝ × ℝ := fun x =>
    (left a n + x.val.1 * width q n, x.val.2 * h.value n)
  refine ⟨f, ?_, ?_, ?_⟩
  · exact (continuous_const.add (continuous_subtype_val.fst.mul continuous_const)).prodMk
      (continuous_subtype_val.snd.mul continuous_const)
  · intro x y he
    have he₁ : left a n + x.val.1 * width q n = left a n + y.val.1 * width q n :=
      congrArg Prod.fst he
    have he₂ : x.val.2 * h.value n = y.val.2 * h.value n := congrArg Prod.snd he
    exact Subtype.ext (Prod.ext (mul_right_cancel₀ hw.ne' (add_left_cancel he₁))
      (mul_right_cancel₀ hh.ne' he₂))
  · ext p
    constructor
    · intro hp
      have hx : p.1 ∈ Icc (left a n) (left a n + width q n) := hp.1
      have hy : p.2 ∈ Icc 0 (h.value n) := hp.2
      have hx' : (p.1 - left a n) / width q n ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg (sub_nonneg.mpr hx.1) hw.le,
          (div_le_one hw).mpr (by linarith only [hx.2])⟩
      have hy' : p.2 / h.value n ∈ Icc (0 : ℝ) 1 :=
        ⟨div_nonneg hy.1 hh.le, (div_le_one hh).mpr hy.2⟩
      refine ⟨⟨(_, _), hx', hy'⟩, ?_⟩
      simp [f, div_mul_cancel₀ _ hw.ne', div_mul_cancel₀ _ hh.ne']
    · rintro ⟨x, rfl⟩
      have hx : x.val.1 ∈ Icc (0 : ℝ) 1 := x.property.1
      have hy : x.val.2 ∈ Icc (0 : ℝ) 1 := x.property.2
      exact ⟨⟨le_add_of_nonneg_right (mul_nonneg hx.1 hw.le),
        add_le_add_left (mul_le_of_le_one_left hw.le hx.2) _⟩,
        mul_nonneg hy.1 hh.le, mul_le_of_le_one_left hh.le hy.2⟩

end Resolution.Strips
