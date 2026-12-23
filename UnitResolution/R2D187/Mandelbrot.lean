import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Real.Cardinality
import Mathlib.Tactic.Linarith

/-!
# The quadratic connectedness locus

The definition uses boundedness of the critical orbit in the complex plane.
The escape criterion, compactness and cardinality are proved below. Satellite
geometry and shrinking of satellite copies are separate questions.
-/

namespace R2D187.Mandelbrot

open Cardinal Metric

/-- Critical orbit of the quadratic polynomial with parameter `c`. -/
def orbit (c : ℂ) : ℕ → ℂ
  | 0 => 0
  | n+1 => orbit c n ^ 2 + c

@[simp] theorem orbit_zero (c : ℂ) : orbit c 0 = 0 := rfl

theorem orbit_succ (c : ℂ) (n : ℕ) : orbit c (n+1) = orbit c n ^ 2 + c := rfl

@[simp] theorem orbit_one (c : ℂ) : orbit c 1 = c := by
  simp [orbit]

/-- The Mandelbrot set defined by bounded critical orbit. -/
def locus : Set ℂ := {c | ∃ R : ℝ, ∀ n : ℕ, ‖orbit c n‖ ≤ R}

/-- Outside radius two, if the orbit has also reached the size of the
parameter, its norm increases at least linearly from this step onwards. -/
theorem escape_growth {c : ℂ} {n : ℕ} (hc : ‖c‖ ≤ ‖orbit c n‖)
    (hn : 2 < ‖orbit c n‖) (k : ℕ) :
    ‖orbit c n‖ + k * (‖orbit c n‖ - 2) ≤ ‖orbit c (n+k)‖ := by
  induction k with
  | zero => simp
  | succ k ih =>
    have start : ‖orbit c n‖ ≤ ‖orbit c (n+k)‖ :=
      le_trans (le_add_of_nonneg_right
        (mul_nonneg (Nat.cast_nonneg k) (sub_nonneg.mpr hn.le))) ih
    rw [← Nat.add_assoc, orbit_succ, Nat.cast_succ]
    refine le_trans ?_ (norm_sub_le_norm_add _ _)
    rw [norm_pow]
    nlinarith [sq_nonneg (‖orbit c (n+k)‖ - 2)]

/-- The lower bound on growth eventually exceeds any proposed bound. -/
theorem escape {c : ℂ} {n : ℕ} (hc : ‖c‖ ≤ ‖orbit c n‖)
    (hn : 2 < ‖orbit c n‖) : c ∉ locus := by
  rintro ⟨R, hR⟩
  obtain ⟨k, hk⟩ := exists_nat_gt (R / (‖orbit c n‖ - 2))
  have over := (div_lt_iff₀ (sub_pos.mpr hn)).mp hk
  exact not_lt_of_ge ((escape_growth hc hn k).trans (hR (n+k)))
    (over.trans_le (le_add_of_nonneg_left (norm_nonneg _)))

/-- Every parameter in the locus has norm at most two. -/
theorem norm_le_two {c : ℂ} (h : c ∈ locus) : ‖c‖ ≤ 2 := by
  by_contra! he
  exact escape (n := 1) (by rw [orbit_one]) (by simpa using he) h

/-- Membership is equivalent to staying in the fixed closed disk of radius two. -/
theorem mem_iff {c : ℂ} : c ∈ locus ↔ ∀ n, ‖orbit c n‖ ≤ 2 := by
  refine ⟨fun h n => ?_, fun h => ⟨2, h⟩⟩
  by_contra! hn
  exact escape ((norm_le_two h).trans hn.le) hn h

/-- Each finite critical iterate is continuous in the parameter. -/
theorem orbit_continuous (n : ℕ) : Continuous (fun c => orbit c n) := by
  induction n with
  | zero => exact continuous_const
  | succ n ih => exact (ih.pow 2).add continuous_id

theorem locus_closed : IsClosed locus := by
  have eq : locus = ⋂ n, {c | ‖orbit c n‖ ≤ 2} := by
    ext c
    rw [mem_iff, Set.mem_iInter]
    rfl
  rw [eq]
  exact isClosed_iInter fun n => isClosed_le (orbit_continuous n).norm continuous_const

theorem locus_compact : IsCompact locus := by
  apply (isCompact_closedBall (0 : ℂ) 2).of_isClosed_subset locus_closed
  intro c hc
  rw [mem_closedBall, dist_zero_right]
  exact norm_le_two hc

/-- The radius-one-half disk is forward invariant for these parameters. -/
theorem mem_of_norm_le_quarter {c : ℂ} (h : ‖c‖ ≤ 1 / 4) : c ∈ locus := by
  refine ⟨1 / 2, fun n => ?_⟩
  induction n with
  | zero => norm_num
  | succ n ih =>
    rw [orbit_succ]
    refine le_trans (norm_add_le _ _) ?_
    rw [norm_pow]
    nlinarith [norm_nonneg (orbit c n)]

theorem locus_nonempty : locus.Nonempty :=
  ⟨0, mem_of_norm_le_quarter (by norm_num)⟩

/-- The real interval from zero to one quarter supplies the lower bound.
The plane supplies the upper bound. -/
theorem locus_card : #locus = #ℝ := by
  rw [mk_real]
  apply le_antisymm
  · let f : locus → ℝ × ℝ := fun x => (x.val.re, x.val.im)
    have inj : Function.Injective f := by
      intro x y h
      exact Subtype.ext (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
    simpa only [mk_prod, lift_id, mk_real, continuum_mul_self] using mk_le_of_injective inj
  · let f : Set.Icc (0 : ℝ) (1/4) → locus := fun x =>
      ⟨x.val, mem_of_norm_le_quarter (by
        rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg x.property.1]
        exact x.property.2)⟩
    have inj : Function.Injective f := by
      intro x y h
      exact Subtype.ext (Complex.ofReal_injective (congrArg Subtype.val h))
    have lower := mk_le_of_injective inj
    rwa [mk_Icc_real (by norm_num : (0 : ℝ) < 1/4)] at lower

end R2D187.Mandelbrot
