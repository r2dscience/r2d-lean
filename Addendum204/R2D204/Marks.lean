import R2D204.Hopf195

/-!
# Three comparisons of one pair

The inputs are signed planar marks in complex notation. No normalization
is used for the count identities. Only the fiber theorem needs unit count.
-/
noncomputable section
namespace R2D204.Marks
open Complex ComplexConjugate R2D204.Hopf195

def total (z : ℂ × ℂ) : ℝ := normSq z.1 + normSq z.2

def split (a b : ℂ) : ℝ × ℝ := (normSq (a+b) / 2, normSq (a-b) / 2)

def difference (p : ℝ × ℝ) := p.1 - p.2

def readings (z : ℂ × ℂ) : ℝ × ℝ × ℝ :=
  (difference (split z.1 z.2), difference (split z.1 (-I*z.2)), normSq z.1 - normSq z.2)

theorem conserved (a b : ℂ) :
    (split a b).1 + (split a b).2 = total (a,b) := by
  simp [split, total, normSq_apply]
  ring

theorem quarter_conserved (a b : ℂ) :
    (split a (-I*b)).1 + (split a (-I*b)).2 = total (a,b) := by
  rw [conserved]
  simp [total]

theorem as_hopf (z : ℂ × ℂ) :
    readings z = ((hopf z).1.re, (hopf z).1.im, (hopf z).2) := by
  simp [readings, difference, split, normSq_apply, hopf, Complex.mul_re, Complex.mul_im]
  constructor <;> ring

theorem complete_shell (z : ℂ × ℂ) :
    (readings z).1 ^ 2 + (readings z).2.1 ^ 2 + (readings z).2.2 ^ 2 = (total z) ^ 2 := by
  rw [as_hopf]
  simpa only [normSq_apply, sq, total] using hopf_norm z

theorem common_reversal (a b : ℂ) : readings (-a,-b) = readings (a,b) := by
  have h : hopf (-a,-b) = hopf (a,b) := by
    simpa using hopf_invariant a b (-1) (by simp)
  rw [as_hopf, as_hopf, h]

theorem relative_reversal (a b : ℂ) : split a (-b) = ((split a b).2,(split a b).1) := by
  simp [split, sub_eq_add_neg]

theorem six :
    normSq (2:ℂ) = 4 ∧ normSq (1+I) = 2 ∧
    split 2 (1+I) = (5,1) ∧ split 2 (-(1+I)) = (1,5) ∧
    readings (2,1+I) = (4,4,2) ∧ readings (2,-(1+I)) = (-4,-4,2) := by
  norm_num [readings, difference, split, normSq_apply]

theorem same_readings {z w : ℂ × ℂ} :
    readings z = readings w ↔ hopf z = hopf w := by
  rw [as_hopf, as_hopf]
  simp only [Prod.mk.injEq]
  constructor
  · exact fun h => Prod.ext (Complex.ext h.1 h.2.1) h.2.2
  · intro h
    simp only [h, and_self]

theorem one_common_rotation {z w : ℂ × ℂ} (hz : UnitPair z) (hw : UnitPair w) :
    readings z = readings w ↔ ∃ u : ℂ, normSq u = 1 ∧ w.1 = u * z.1 ∧ w.2 = u * z.2 :=
  same_readings.trans (hopf_fiber hz hw)

end R2D204.Marks
