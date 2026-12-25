import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum

/-!
# The change of reference fixing a two-to-one pool

The Euclidean squared norm here is an auxiliary polynomial used to compare
matrix entries. Its invariance is proved, never assumed of the count domain.
-/

namespace R2D206.Exchange

set_option autoImplicit false

open Complex

variable {C : Set ℂ}

theorem extremal_pair (hclosed : IsClosed C)
    (hbound : ∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1)
    (h1 : (1 : ℂ) ∈ C) :
    ∃ z ∈ C, 0 < normSq z ∧ ∀ w ∈ C, normSq w ≤ normSq z := by
  have hsub : C ⊆ Metric.closedBall (0 : ℂ) 2 := by
    intro z hz
    rw [Metric.mem_closedBall, dist_zero_right]
    obtain ⟨hr, hi⟩ := hbound z hz
    exact (norm_le_abs_re_add_abs_im z).trans (by linarith)
  have hc : IsCompact C := (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset hclosed hsub
  obtain ⟨z, hz, hmax⟩ := hc.exists_isMaxOn ⟨1, h1⟩ continuous_normSq.continuousOn
  have hm : normSq 1 ≤ normSq z := hmax h1
  rw [normSq_one] at hm
  exact ⟨z, hz, by linarith, fun _ hx => hmax hx⟩

theorem linear_coords (T : ℂ →ₗ[ℝ] ℂ) (z : ℂ) :
    (T z).re = (T 1).re * z.re + (T I).re * z.im ∧
    (T z).im = (T 1).im * z.re + (T I).im * z.im := by
  have hz : z.re • (1 : ℂ) + z.im • I = z := by
    rw [real_smul, real_smul, mul_one, re_add_im]
  have hT : T z = z.re • T 1 + z.im • T I := by
    calc
      T z = T (z.re • (1 : ℂ) + z.im • I) := congrArg T hz.symm
      _ = _ := by rw [map_add, map_smul, map_smul]
  rw [hT]
  simp [mul_comm]

theorem adj_bounds (T : ℂ →ₗ[ℝ] ℂ)
    (hout : ∀ z ∈ C, ∃ x ∈ C, T x = z)
    (z : ℂ) (hmax : ∀ w ∈ C, normSq w ≤ normSq z)
    (w : ℂ) (hw : w ∈ C) :
    ((T I).im * w.re - (T I).re * w.im)^2 +
      ((T 1).re * w.im - (T 1).im * w.re)^2 ≤
    ((T 1).re * (T I).im - (T I).re * (T 1).im)^2 * normSq z := by
  obtain ⟨x, hx, rfl⟩ := hout w hw
  obtain ⟨hr, hi⟩ := linear_coords T x
  rw [hr, hi]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hmax x hx) (sq_nonneg
    ((T 1).re * (T I).im - (T I).re * (T 1).im)))
  rw [normSq_apply]
  exact le_of_eq (by ring)

/-- The sum of the four squared matrix entries is bounded by two, and
also by twice the squared determinant. Both follow from one maximal pair. -/
theorem entry_bounds (T : ℂ →ₗ[ℝ] ℂ) (hclosed : IsClosed C)
    (hbound : ∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1)
    (h1 : (1 : ℂ) ∈ C) (hJ : ∀ z ∈ C, I * z ∈ C)
    (hin : ∀ z ∈ C, T z ∈ C) (hout : ∀ z ∈ C, ∃ x ∈ C, T x = z) :
    let a := (T 1).re
    let b := (T I).re
    let c := (T 1).im
    let d := (T I).im
    a^2 + b^2 + c^2 + d^2 ≤ 2 ∧
    a^2 + b^2 + c^2 + d^2 ≤ 2 * (a*d - b*c)^2 := by
  obtain ⟨z, hz, hpos, hmax⟩ := extremal_pair hclosed hbound h1
  dsimp only
  constructor
  · have hp := add_le_add (hmax _ (hin _ hz)) (hmax _ (hin _ (hJ _ hz)))
    obtain ⟨hr, hi⟩ := linear_coords T z
    obtain ⟨hr', hi'⟩ := linear_coords T (I * z)
    apply le_of_mul_le_mul_right _ hpos
    simp only [normSq_apply, hr, hi, hr', hi', I_mul_re, I_mul_im] at hp ⊢
    linarith only [hp]
  · have hp := add_le_add (adj_bounds T hout z hmax _ hz)
      (adj_bounds T hout z hmax _ (hJ _ hz))
    apply le_of_mul_le_mul_right _ hpos
    simp only [normSq_apply, I_mul_re, I_mul_im] at hp ⊢
    linarith only [hp]

theorem sharp_bounds {e k : ℝ} (he : 0 < e) (h : e ≤ 2)
    (hk : e ≤ 2*k^2) (h1 : 2*k ≤ e) (h2 : -2*k ≤ e) :
    e = 2 ∧ (e = 2*k ∨ e = -2*k) := by
  have he2 : 4*k^2 ≤ e^2 := by
    nlinarith only [mul_nonneg (sub_nonneg.mpr h1) (sub_nonneg.mpr h2)]
  have heq : e = 2 := by
    by_contra hne
    have hlt : e < 2 := lt_of_le_of_ne h hne
    nlinarith only [hk, he2, mul_pos he (sub_pos.mpr hlt)]
  have heq' : (e - 2*k)*(e - -2*k) = 0 := by
    nlinarith only [heq, he2, hk]
  exact ⟨heq, (mul_eq_zero.mp heq').imp sub_eq_zero.mp sub_eq_zero.mp⟩

theorem matrix_choices {a b c d r s : ℝ}
    (hv : 0 < r^2+s^2) (hx : a*r + b*s = r) (hy : c*r + d*s = s)
    (h : a^2+b^2+c^2+d^2 ≤ 2) (hk : a^2+b^2+c^2+d^2 ≤ 2 * (a*d-b*c)^2) :
    (a = 1 ∧ b = 0 ∧ c = 0 ∧ d = 1) ∨
      ((r^2+s^2)*a = r^2-s^2 ∧ (r^2+s^2)*b = 2*r*s ∧ a+d = 0 ∧ b-c = 0) := by
  have he : 0 < a^2+b^2+c^2+d^2 := by
    by_contra! hle
    have ha : a = 0 := by nlinarith [sq_nonneg b, sq_nonneg c, sq_nonneg d]
    have hb : b = 0 := by nlinarith [sq_nonneg a, sq_nonneg c, sq_nonneg d]
    have hc : c = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg d]
    have hd : d = 0 := by nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg c]
    simp [ha,hb,hc,hd] at hx hy
    nlinarith
  have h1 : 2*(a*d-b*c) ≤ a^2+b^2+c^2+d^2 := by
    nlinarith only [sq_nonneg (a-d),sq_nonneg (b+c)]
  have h2 : -2*(a*d-b*c) ≤ a^2+b^2+c^2+d^2 := by
    nlinarith only [sq_nonneg (a+d),sq_nonneg (b-c)]
  rcases (sharp_bounds he h hk h1 h2).2 with hp | hn
  · have had : a-d = 0 := by nlinarith only [hp, sq_nonneg (b+c), sq_nonneg (a-d)]
    have hbc : b+c = 0 := by nlinarith only [hp, sq_nonneg (b+c), sq_nonneg (a-d)]
    have ha : a = 1 := by
      apply mul_left_cancel₀ hv.ne'
      linear_combination r * hx + s * hy - r*s*hbc + s^2*had
    have hb : b = 0 := by
      apply mul_left_cancel₀ hv.ne'
      linear_combination s * hx - r * hy - r*s*had + r^2*hbc
    exact Or.inl ⟨ha,hb,by linarith only [hb,hbc],by linarith only [ha,had]⟩
  · have had : a+d = 0 := by nlinarith only [hn, sq_nonneg (b-c), sq_nonneg (a+d)]
    have hbc : b-c = 0 := by nlinarith only [hn, sq_nonneg (b-c), sq_nonneg (a+d)]
    right
    refine ⟨?_, ?_, had, hbc⟩
    · linear_combination r * hx - s * hy - r*s*hbc + s^2*had
    · linear_combination s * hx + r * hy - r*s*had + r^2*hbc

/-- Any such nonidentity linear exchange fixing a nonzero reference
with coordinates r,s has a unique matrix, stated with cleared denominators.
The vector may be any representative of the fixed direction. -/
theorem reference_matrix (T : ℂ →ₗ[ℝ] ℂ) (hclosed : IsClosed C)
    (hbound : ∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1)
    (h1 : (1 : ℂ) ∈ C) (hJ : ∀ z ∈ C, I * z ∈ C)
    (hin : ∀ z ∈ C, T z ∈ C) (hout : ∀ z ∈ C, ∃ x ∈ C, T x = z)
    (r s : ℝ) (hv : 0 < r^2+s^2) (hfix : T (↑r + ↑s * I) = ↑r + ↑s * I)
    (hne : ∃ z ∈ C, T z ≠ z) (z : ℂ) :
    (r^2+s^2) * (T z).re = (r^2-s^2) * z.re + (2*r*s) * z.im ∧
    (r^2+s^2) * (T z).im = (2*r*s) * z.re + (s^2-r^2) * z.im := by
  obtain ⟨hr, hi⟩ := linear_coords T (↑r + ↑s * I)
  rw [hfix] at hr hi
  simp only [Complex.add_re, Complex.add_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.mul_I_re, Complex.mul_I_im, neg_zero, add_zero, zero_add] at hr hi
  obtain ⟨hp, hq⟩ := entry_bounds T hclosed hbound h1 hJ hin hout
  rcases matrix_choices hv hr.symm hi.symm hp hq with
    ⟨ha, hb, hc, hd⟩ | ⟨ha, hb, had, hbc⟩
  · obtain ⟨w, _, hw⟩ := hne
    exfalso
    apply hw
    obtain ⟨h₁, h₂⟩ := linear_coords T w
    exact Complex.ext (by rw [h₁, ha, hb]; ring) (by rw [h₂, hc, hd]; ring)
  · obtain ⟨h₁, h₂⟩ := linear_coords T z
    rw [h₁, h₂]
    constructor
    · linear_combination z.re * ha + z.im * hb
    · linear_combination z.re * hb - z.im * ha +
        (r^2+s^2)*(z.im * had - z.re * hbc)

/-- The unique nonidentity reversible reference exchange fixing a two-to-one
pool is the reflection with columns (3/5,4/5), (4/5,-3/5). -/
theorem unique_exchange (T : ℂ →ₗ[ℝ] ℂ) (hclosed : IsClosed C)
    (hbound : ∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1)
    (h1 : (1 : ℂ) ∈ C) (hJ : ∀ z ∈ C, I * z ∈ C)
    (hin : ∀ z ∈ C, T z ∈ C) (hout : ∀ z ∈ C, ∃ x ∈ C, T x = z)
    (hfix : T ((2 + I) / 3) = (2 + I) / 3)
    (hne : ∃ z ∈ C, T z ≠ z) :
    ∀ z, T z = (3 + 4 * I) / 5 * star z := by
  have hdir : T (↑(2 : ℝ) + ↑(1 : ℝ) * I) = ↑(2 : ℝ) + ↑(1 : ℝ) * I := by
    have h : (3 : ℝ) • ((2 + I) / 3) = ↑(2 : ℝ) + ↑(1 : ℝ) * I := by
      rw [real_smul, ofReal_ofNat, ofReal_ofNat, ofReal_one]
      ring
    rw [← h, map_smul, hfix]
  intro z
  obtain ⟨hr, hi⟩ := reference_matrix T hclosed hbound h1 hJ hin hout
    2 1 (by norm_num) hdir hne z
  apply Complex.ext
  · norm_num [star_def, div_re, div_im, normSq_apply]
    linarith only [hr]
  · norm_num [star_def, div_re, div_im, normSq_apply]
    linarith only [hi]

/-- The same pooling operation can be performed before or after the exchange.
All real fractions are allowed in the limit domain. -/
def PreservesPools (C : Set ℂ) (T : ℂ → ℂ) : Prop :=
  ∀ x ∈ C, ∀ y ∈ C, ∀ r s : ℝ, 0 ≤ r → 0 ≤ s → r + s = 1 →
    T (r • x + s • y) = r • T x + s • T y

theorem pool_add {T : ℂ → ℂ} (h0 : T 0 = 0) (hp : PreservesPools C T)
    (hz : (0 : ℂ) ∈ C) {x y : ℂ} (hx : x ∈ C) (hy : y ∈ C) (hs : x + y ∈ C) :
    T (x + y) = T x + T y := by
  have h := hp x hx y hy (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  have h' := hp (x+y) hs 0 hz (1/2) (1/2) (by norm_num) (by norm_num) (by norm_num)
  rw [← smul_add, ← smul_add] at h
  rw [h0, smul_zero, add_zero, add_zero, h] at h'
  exact smul_right_injective ℂ (show (1/2 : ℝ) ≠ 0 by norm_num) h'.symm

theorem pool_segment {T : ℂ → ℂ} (hc : Convex ℝ C)
    (h0 : T 0 = 0) (hp : PreservesPools C T)
    (hz : (0 : ℂ) ∈ C) {x : ℂ} (hx : x ∈ C) (hnx : -x ∈ C)
    {t : ℝ} (ht : |t| ≤ 1) :
    t • x ∈ C ∧ T (t • x) = t • T x := by
  have htx : T (-x) = -T x := by
    apply eq_neg_of_add_eq_zero_left
    rw [← pool_add h0 hp hz hnx hx (by simpa using hz), neg_add_cancel, h0]
  obtain ⟨hl, hu⟩ := abs_le.mp ht
  let r := (1+t)/2
  let s := (1-t)/2
  have hr : 0 ≤ r := by dsimp [r]; linarith
  have hs : 0 ≤ s := by dsimp [s]; linarith
  have h1 : r+s = 1 := by dsimp [r,s]; ring
  have ht' : r-s = t := by dsimp [r,s]; ring
  have hseg := hc hx hnx hr hs h1
  have hpseg := hp x hx (-x) hnx r s hr hs h1
  rw [smul_neg, ← sub_eq_add_neg, ← sub_smul, ht'] at hseg hpseg
  rw [htx, smul_neg, ← sub_eq_add_neg, ← sub_smul, ht'] at hpseg
  exact ⟨hseg, hpseg⟩

/-- A single-valued exchange preserving the neutral reading and all pools
agrees on the whole available domain with one real-linear map. -/
theorem extend_pooled (T : ℂ → ℂ) (hc : Convex ℝ C)
    (hbound : ∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1)
    (h1 : (1 : ℂ) ∈ C) (hJ : ∀ z ∈ C, I * z ∈ C)
    (h0 : T 0 = 0) (hp : PreservesPools C T) :
    ∃ L : ℂ →ₗ[ℝ] ℂ, ∀ z ∈ C, L z = T z := by
  have hi : I ∈ C := by simpa using hJ _ h1
  have hn : (-1 : ℂ) ∈ C := by simpa using hJ _ hi
  have hni : -I ∈ C := by simpa using hJ _ hn
  have hz : (0 : ℂ) ∈ C := by
    have h := hc h1 hn (show (0 : ℝ) ≤ 1/2 by norm_num)
      (show (0 : ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa using h
  refine ⟨reLm.smulRight (T 1) + imLm.smulRight (T I), ?_⟩
  intro z hzc
  obtain ⟨hrb, hib⟩ := hbound _ hzc
  obtain ⟨hr, htr⟩ := pool_segment hc h0 hp hz h1 hn hrb
  obtain ⟨him, hti⟩ := pool_segment hc h0 hp hz hi hni hib
  have hre : z.re • (1 : ℂ) + z.im • I = z := by
    rw [real_smul, real_smul, mul_one, re_add_im]
  change z.re • T 1 + z.im • T I = T z
  rw [← htr, ← hti, ← pool_add h0 hp hz hr him (hre.symm ▸ hzc), hre]

/-- A reversible change of reference with a nontrivial action on a pooled
domain, fixing two copies of the first unit and one of the second. -/
theorem pooled_exchange (T : ℂ → ℂ) (hclosed : IsClosed C) (hc : Convex ℝ C)
    (hbound : ∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1)
    (h1 : (1 : ℂ) ∈ C) (hJ : ∀ z ∈ C, I * z ∈ C)
    (h0 : T 0 = 0) (hp : PreservesPools C T)
    (hin : ∀ z ∈ C, T z ∈ C) (hout : ∀ z ∈ C, ∃ x ∈ C, T x = z)
    (hfix : T ((2 + I) / 3) = (2 + I) / 3)
    (hne : ∃ z ∈ C, T z ≠ z) :
    ∀ z ∈ C, T z = (3 + 4 * I) / 5 * star z := by
  obtain ⟨L, hL⟩ := extend_pooled T hc hbound h1 hJ h0 hp
  have lin : ∀ z ∈ C, L z ∈ C := fun z hz => by rw [hL z hz]; exact hin z hz
  have lout : ∀ z ∈ C, ∃ x ∈ C, L x = z := by
    intro z hz
    obtain ⟨x, hx, heq⟩ := hout z hz
    exact ⟨x, hx, (hL x hx).trans heq⟩
  have hmem : (2 + I) / 3 ∈ C := by
    have hi : I ∈ C := by simpa using hJ _ h1
    have hm := hc h1 hi (show (0 : ℝ) ≤ 2/3 by norm_num)
      (show (0 : ℝ) ≤ 1/3 by norm_num) (by norm_num)
    convert hm using 1
    simp only [real_smul, ofReal_div, ofReal_ofNat, ofReal_one]
    ring
  have hne' : ∃ z ∈ C, L z ≠ z := by
    obtain ⟨z, hz, hn⟩ := hne
    exact ⟨z,hz,by rw [hL z hz]; exact hn⟩
  intro z hz
  rw [← hL z hz]
  exact unique_exchange L hclosed hbound h1 hJ lin lout ((hL _ hmem).trans hfix) hne' z

end R2D206.Exchange
