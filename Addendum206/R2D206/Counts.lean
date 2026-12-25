import Mathlib.Data.Real.Basic
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Prod
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-!
# Integer response counts and the contrast disk
The coefficient d below is the full mixed coefficient of r*s.
-/
namespace R2D206.Counts
set_option autoImplicit false

def score (a d b r s : ℤ) : ℤ := a*r^2 + d*r*s + b*s^2

/-- The setting (-(b+1),d) handles a zero axial count. -/
theorem positive_iff (a d b : ℤ) :
    (∀ r s, 0 ≤ score a d b r s) ↔ 0 ≤ a ∧ 0 ≤ b ∧ d^2 ≤ 4*a*b := by
  have hsq (r s : ℤ) : 4*a*score a d b r s =
      (2*a*r+d*s)^2 + (4*a*b-d^2)*s^2 := by unfold score; ring
  constructor
  · intro h
    have ha := h 1 0
    have hb := h 0 1
    simp [score] at ha hb
    refine ⟨ha,hb,?_⟩
    rcases ha.eq_or_lt with h0 | hpos
    · subst a
      have hx := h (-(b+1)) d
      unfold score at hx
      nlinarith
    · have hx := h (-d) (2*a)
      have hy : 0 ≤ a * (4*a*b-d^2) := by
        unfold score at hx
        convert hx using 1
        ring
      exact sub_nonneg.mp (nonneg_of_mul_nonneg_right hy hpos)
  · rintro ⟨ha,hb,hd⟩ r s
    rcases ha.eq_or_lt with h0 | hpos
    · subst a
      have h0 : d = 0 := by nlinarith [sq_nonneg d]
      subst d
      simp only [score, zero_mul, add_zero, zero_add]
      positivity
    · have hl : 0 ≤ 4*a*score a d b r s := by
        rw [hsq]
        exact add_nonneg (sq_nonneg _) (mul_nonneg (sub_nonneg.mpr hd) (sq_nonneg _))
      exact nonneg_of_mul_nonneg_right hl (by positivity)

theorem contrast_iff (a d b : ℤ) (h : 0 < a+b) :
    (∀ r s, 0 ≤ score a d b r s) ↔
    (((a:ℝ)-b)/(a+b))^2 + ((d:ℝ)/(a+b))^2 ≤ 1 := by
  have ht : 0 < (a:ℝ)+b := by exact_mod_cast h
  rw [positive_iff, div_pow, div_pow, ← add_div, div_le_iff₀ (by positivity)]
  have eq : ((a:ℝ)-b)^2 + (d:ℝ)^2 ≤ 1*((a:ℝ)+b)^2 ↔ d^2 ≤ 4*a*b := by
    rw [show (d^2 ≤ 4*a*b) = ((d:ℝ)^2 ≤ 4*a*b) from propext (by norm_cast)]
    constructor <;> intro h' <;> nlinarith
  rw [eq]
  refine ⟨fun H => H.2.2, fun hd => ⟨?_, ?_, hd⟩⟩
  · by_contra! hneg
    have hb : 0 < b := by omega
    nlinarith [mul_neg_of_neg_of_pos hneg hb, sq_nonneg d]
  · by_contra! hneg
    have ha : 0 < a := by omega
    nlinarith [mul_neg_of_pos_of_neg ha hneg, sq_nonneg d]

theorem rational_realization (m j k : ℤ) (hm : 0 < m) (hj : j^2+k^2 ≤ m^2) :
    (∀ r s, 0 ≤ score (m+j) (2*k) (m-j) r s) ∧
    (m+j)-(m-j) = 2*j ∧ (m+j)+(m-j) = 2*m := by
  rw [positive_iff]
  have hl : -m ≤ j := by nlinarith [sq_nonneg k]
  have hr : j ≤ m := by nlinarith [sq_nonneg k]
  exact ⟨⟨by omega, by omega, by nlinarith⟩, by omega, by omega⟩

/-- Rational points in the calibrated disk, with both readings recovered. -/
theorem rational_readings (m j k : ℤ) (hm : 0 < m) (hj : j^2+k^2 ≤ m^2) :
    ∃ a d b : ℤ, 0 < a + b ∧ (∀ r s, 0 ≤ score a d b r s) ∧
      ((a:ℝ)-b)/(a+b) = (j:ℝ)/m ∧ (d:ℝ)/(a+b) = (k:ℝ)/m := by
  refine ⟨m+j,2*k,m-j,by omega,(rational_realization m j k hm hj).1,?_⟩
  have hz : (m:ℝ) ≠ 0 := by exact_mod_cast hm.ne'
  push_cast
  rw [show (m:ℝ)+j+(m-j) = 2*m by ring]
  constructor <;> field_simp <;> ring

/-- Distinguishable pairs of matching class and a choice of one of T records. -/
theorem matching_count (r s T : ℕ) :
    Fintype.card (((Fin r × Fin r) ⊕ (Fin s × Fin s)) × Fin T) =
      T*(r^2+s^2) := by
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fin]
  ring

/-- The first contrast of the reflection fixing the ratio r:s. -/
noncomputable def contrast (r s t f : ℝ) : ℝ :=
  ((r^2-s^2)*t + 2*r*s*f)/(r^2+s^2)

noncomputable def out (T t f r s : ℝ) : ℝ :=
  T*(r^2+s^2)/2 * (1+contrast r s t f)

theorem recover_count (T t f r s : ℝ) :
    out T t f r s = T*(1+t)/2*r^2 + T*f*r*s + T*(1-t)/2*s^2 := by
  by_cases h : r^2+s^2 = 0
  · have hr : r = 0 := by nlinarith [sq_nonneg s]
    have hs : s = 0 := by nlinarith [sq_nonneg r]
    simp [out,hr,hs]
  unfold out contrast
  field_simp
  ring

theorem out_parallelogram (T t f r s p q : ℝ) :
    out T t f (r+p) (s+q) + out T t f (r-p) (s-q) =
      2*out T t f r s + 2*out T t f p q := by
  simp only [recover_count]
  ring

end R2D206.Counts
