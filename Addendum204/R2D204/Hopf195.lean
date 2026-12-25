import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Addendum 195, namespaced for reuse in 204. Complex coordinates for the forgetful map

The normalized pairs form the unit sphere in ℂ × ℂ. The common circle
action preserves the projection, and equality of projected coordinates
forces a common rotation, including when one role is absent.
-/

namespace R2D204.Hopf195

open Complex ComplexConjugate

/-- Normalization of the two shares. -/
def UnitPair (z : ℂ × ℂ) : Prop := normSq z.1 + normSq z.2 = 1

/-- Unit sphere in the horizontal complex plane and the height coordinate. -/
def UnitTarget (p : ℂ × ℝ) : Prop := normSq p.1 + p.2 ^ 2 = 1

/-- Hopf projection with the delay from the first role to the second. -/
noncomputable def hopf (z : ℂ × ℂ) : ℂ × ℝ :=
  (2 * conj z.1 * z.2, normSq z.1 - normSq z.2)

/-- The coordinate formula is continuous even when a role disappears. -/
theorem hopf_continuous : Continuous hopf :=
  ((continuous_const.mul (Complex.continuous_conj.comp continuous_fst)).mul
    continuous_snd).prodMk ((continuous_normSq.comp continuous_fst).sub
    (continuous_normSq.comp continuous_snd))

/-- The squared length of the image is the square of the sum of the shares. -/
theorem hopf_norm (z : ℂ × ℂ) :
    normSq (hopf z).1 + (hopf z).2 ^ 2 = (normSq z.1 + normSq z.2) ^ 2 := by
  simp only [hopf, normSq_mul, normSq_ofNat, normSq_conj]
  ring

theorem hopf_unit {z : ℂ × ℂ} (hz : UnitPair z) : UnitTarget (hopf z) := by
  unfold UnitTarget
  rw [hopf_norm, show normSq z.1 + normSq z.2 = 1 from hz, one_pow]

/-- Common rotation leaves both coordinates unchanged. -/
theorem hopf_invariant (a b u : ℂ) (hu : normSq u = 1) :
    hopf (u * a, u * b) = hopf (a, b) := by
  apply Prod.ext
  · change 2 * conj (u * a) * (u * b) = 2 * conj a * b
    rw [map_mul]
    calc
      _ = (conj u * u) * (2 * conj a * b) := by ring
      _ = _ := by rw [← normSq_eq_conj_mul_self, hu, ofReal_one, one_mul]
  · simp only [hopf, normSq_mul, hu, one_mul]

/-- On the unit sphere, two readings agree precisely up to one common phase. -/
theorem hopf_fiber {z w : ℂ × ℂ} (hz : UnitPair z) (hw : UnitPair w) :
    hopf z = hopf w ↔ ∃ u : ℂ, normSq u = 1 ∧ w.1 = u * z.1 ∧ w.2 = u * z.2 := by
  rcases z with ⟨a,b⟩
  rcases w with ⟨c,d⟩
  change normSq a + normSq b = 1 at hz
  change normSq c + normSq d = 1 at hw
  change hopf (a,b) = hopf (c,d) ↔ ∃ u : ℂ, normSq u = 1 ∧ c = u * a ∧ d = u * b
  constructor
  · intro h
    have heights : normSq a - normSq b = normSq c - normSq d := congrArg Prod.snd h
    have ha : normSq c = normSq a := by linarith
    have hb : normSq d = normSq b := by linarith
    by_cases az : a = 0
    · have cz := normSq_eq_zero.mp (ha.trans (normSq_eq_zero.mpr az))
      have bn : normSq b = 1 := by rw [az, normSq_zero, zero_add] at hz; exact hz
      have bz : b ≠ 0 := normSq_pos.mp (by rw [bn]; exact zero_lt_one)
      exact ⟨d/b, by rw [normSq_div, hb, bn, div_one], by rw [az, cz, mul_zero],
        (div_mul_cancel₀ d bz).symm⟩
    · let u := c/a
      have hu : normSq u = 1 := by
        unfold u
        rw [normSq_div, ha, div_self (mt normSq_eq_zero.mp az)]
      have ca : u * a = c := div_mul_cancel₀ c az
      have cn : 2 * conj c ≠ 0 := by
        have cz : c ≠ 0 := fun h0 => az (normSq_eq_zero.mp (ha.symm.trans (normSq_eq_zero.mpr h0)))
        exact mul_ne_zero two_ne_zero (by simpa using cz)
      refine ⟨u, hu, ca.symm, mul_left_cancel₀ cn ?_⟩
      have hx := h.symm.trans (hopf_invariant a b u hu).symm
      rw [ca] at hx
      exact congrArg Prod.fst hx
  · rintro ⟨u, hu, rfl, rfl⟩
    exact (hopf_invariant a b u hu).symm

/-- Every point of the two-sphere occurs. The lower pole has its own branch. -/
theorem hopf_surjective {p : ℂ × ℝ} (hp : UnitTarget p) :
    ∃ z : ℂ × ℂ, UnitPair z ∧ hopf z = p := by
  rcases p with ⟨w,h⟩
  change normSq w + h ^ 2 = 1 at hp
  by_cases south : h = -1
  · have wz : w = 0 := normSq_eq_zero.mp (by rw [south] at hp; linarith)
    refine ⟨(0,1), ?_, ?_⟩ <;> simp [UnitPair, hopf, south, wz]
  have pos : 0 < (1+h)/2 := by
    have bound : -1 ≤ h := by nlinarith [normSq_nonneg w]
    linarith [lt_of_le_of_ne bound (Ne.symm south)]
  let a : ℂ := ↑(Real.sqrt ((1+h)/2))
  have ha : normSq a = (1+h)/2 := (normSq_ofReal _).trans (Real.mul_self_sqrt pos.le)
  have denom : normSq (2 * conj a) = 4 * ((1+h)/2) := by
    rw [normSq_mul, normSq_conj, ha, normSq_ofNat]
    ring
  have denPos : 0 < normSq (2 * conj a) := by rw [denom]; exact mul_pos (by norm_num) pos
  let b := w / (2 * conj a)
  have hb : normSq b = (1-h)/2 := by
    unfold b
    rw [normSq_div, div_eq_iff denPos.ne', denom]
    nlinarith
  refine ⟨(a,b), ?_, ?_⟩
  · change normSq a + normSq b = 1
    rw [ha,hb]
    ring
  · refine Prod.ext (mul_div_cancel₀ w (normSq_pos.mp denPos)) ?_
    change normSq a - normSq b = h
    rw [ha,hb]
    ring

end R2D204.Hopf195
