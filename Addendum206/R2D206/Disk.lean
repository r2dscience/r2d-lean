import Mathlib.MeasureTheory.Measure.Lebesgue.VolumeOfBalls
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Topology.Algebra.Order.Archimedean
import Mathlib.Analysis.Convex.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith

/-!
# Exact comparison steps and the limiting disk

The coordinates of a pair of contrasts are written as the real and imaginary
parts of a complex number.  The step is specified by rational counts.  Its
infinite order is proved before passing to angles for the density argument.
-/
noncomputable section
namespace R2D206.Disk
set_option autoImplicit false

/-- First reverse the second contrast, then use the 2:1 exchange. -/
def step : ℂ := (3 + 4 * Complex.I) / 5

theorem step_re : step.re = 3 / 5 := by
  norm_num [step, Complex.div_re, Complex.normSq_apply]

theorem step_im : step.im = 4 / 5 := by
  norm_num [step, Complex.div_im, Complex.normSq_apply]

theorem step_normSq : Complex.normSq step = 1 := by
  norm_num [Complex.normSq_apply, step_re, step_im]

theorem step_norm : ‖step‖ = 1 := by
  have h := step_normSq
  rw [Complex.normSq_eq_norm_sq] at h
  nlinarith [norm_nonneg step]

/-- After each positive number of steps, the integer numerators are
congruent to 3 and 4 modulo 5. -/
theorem numerator_residues (n : ℕ) :
    ∃ a b : ℤ, 5 ^ (n+1) * (step ^ (n+1)).re = 3 + 5 * (a : ℝ) ∧
               5 ^ (n+1) * (step ^ (n+1)).im = 4 + 5 * (b : ℝ) := by
  induction n with
  | zero => exact ⟨0, 0, by norm_num [step_re], by norm_num [step_im]⟩
  | succ n ih =>
    obtain ⟨a, b, ha, hb⟩ := ih
    refine ⟨3*a - 4*b - 2, 4*a + 3*b + 4, ?_, ?_⟩
    · rw [pow_succ (5:ℝ) (n+1), pow_succ step (n+1), Complex.mul_re, step_re, step_im]
      push_cast
      linear_combination 3 * ha - 4 * hb
    · rw [pow_succ (5:ℝ) (n+1), pow_succ step (n+1), Complex.mul_im, step_re, step_im]
      push_cast
      linear_combination 4 * ha + 3 * hb

/-- Every integer denominator for the first contrast after n steps
is a multiple of the exact denominator 5^n. -/
theorem denominator_dvd (n : ℕ) (d k : ℤ)
    (h : (d : ℝ) * (step ^ n).re = (k : ℝ)) : (5 : ℤ)^n ∣ d := by
  cases n with
  | zero => simp
  | succ n =>
    obtain ⟨a, _, ha, _⟩ := numerator_residues n
    have hcop : IsCoprime (5 : ℤ) (3 + 5 * a) :=
      ⟨-1 - 2*a, 2, by ring⟩
    apply hcop.pow_left.dvd_of_dvd_mul_left
    refine ⟨k, ?_⟩
    apply Int.cast_injective (α := ℝ)
    push_cast
    rw [← ha, ← h]
    ring

/-- The orbit of the unit reading has no positive return. -/
theorem no_return (n : ℕ) (h : 0 < n) : step ^ n ≠ 1 := by
  intro hp
  have hd := denominator_dvd n 1 1 (by simp [hp])
  have : (5:ℤ) ∣ 1 := (dvd_pow_self (5:ℤ) h.ne').trans hd
  norm_num at this


/-- No two iterates of the unit reading coincide. -/
theorem distinct_steps : Function.Injective (fun n : ℕ => step ^ n) := by
  have hn : step ≠ 0 := by
    intro h
    have hh := step_norm
    rw [h, norm_zero] at hh
    norm_num at hh
  have aux (m n : ℕ) (h : m < n) (he : step ^ m = step ^ n) : False := by
    apply no_return (n - m) (Nat.sub_pos_of_lt h)
    apply mul_left_cancel₀ (pow_ne_zero m hn)
    rw [← pow_add, Nat.add_sub_of_le h.le, mul_one, he]
  intro m n h
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · exact (aux m n hmn h).elim
  · rfl
  · exact (aux n m hnm h.symm).elim

/-- A single finite set of readings containing the unit cannot support
arbitrarily many exact repetitions. -/
theorem infinite_of_step (C : Set ℂ) (h1 : (1 : ℂ) ∈ C)
    (hs : ∀ z ∈ C, step * z ∈ C) : C.Infinite := by
  apply (Set.infinite_range_of_injective distinct_steps).mono
  rintro _ ⟨n, rfl⟩
  change step ^ n ∈ C
  induction n with
  | zero => simpa using h1
  | succ n ih =>
    rw [pow_succ']
    exact hs _ ih

/-- Angles whose rotations preserve an entire domain, in both directions. -/
def turns (C : Set ℂ) : AddSubgroup ℝ where
  carrier := {a | ∀ z : ℂ, z ∈ C ↔ (Circle.exp a : ℂ) * z ∈ C}
  zero_mem' := by
    intro z
    rw [Circle.exp_zero, Circle.coe_one, one_mul]
  add_mem' := by
    intro a b ha hb z
    rw [Circle.exp_add, Circle.coe_mul, mul_assoc]
    exact (hb z).trans (ha _)
  neg_mem' := by
    intro a ha z
    have h := (ha ((Circle.exp (-a) : ℂ) * z)).symm
    rw [← mul_assoc, ← Circle.coe_mul, ← Circle.exp_add, add_neg_cancel,
      Circle.exp_zero, Circle.coe_one, one_mul] at h
    exact h

theorem step_arg : (Circle.exp step.arg : ℂ) = step := by
  have h := Complex.norm_mul_exp_arg_mul_I step
  rw [step_norm, Complex.ofReal_one, one_mul] at h
  exact h

theorem step_mem_turns (C : Set ℂ)
    (hj : ∀ z ∈ C, star z ∈ C) (hx : ∀ z ∈ C, step * star z ∈ C) :
    step.arg ∈ turns C := by
  intro z
  rw [step_arg]
  constructor
  · intro hz
    simpa only [star_star] using hx _ (hj _ hz)
  · intro hz
    have h : star step * step = 1 := by
      rw [mul_comm, Complex.star_def, Complex.mul_conj, step_normSq, Complex.ofReal_one]
    have k := hj _ (hx _ hz)
    rwa [star_mul, star_star, mul_comm _ (star step), ← mul_assoc, h, one_mul] at k

/-- The set of admissible angles cannot be cyclic. A cyclic generator
would write both the full turn and the step as its integer multiples,
giving a forbidden finite return. -/
theorem dense_turns (C : Set ℂ) (hs : step.arg ∈ turns C) :
    Dense (turns C : Set ℝ) := by
  have ht : 2 * Real.pi ∈ turns C := by
    intro z
    rw [Circle.exp_two_pi, Circle.coe_one, one_mul]
  rcases (turns C).dense_or_cyclic with hd | ⟨a, ha⟩
  · exact hd
  rw [ha, ← AddSubgroup.zmultiples_eq_closure, AddSubgroup.mem_zmultiples_iff] at hs ht
  obtain ⟨m, hm⟩ := ht
  obtain ⟨n, hn⟩ := hs
  have hm0 : m ≠ 0 := by
    rintro rfl
    rw [zero_smul] at hm
    exact Real.two_pi_pos.ne hm
  have ht' : (m : ℝ) * step.arg = n * (2 * Real.pi) := by
    rw [zsmul_eq_mul] at hm hn
    rw [← hn, ← hm, mul_left_comm]
  have hpow : step ^ m = 1 := by
    calc
      step ^ m = Complex.exp ((m:ℂ) * ((step.arg:ℂ) * Complex.I)) := by
        rw [Complex.exp_int_mul, ← Circle.coe_exp, step_arg]
      _ = (Circle.exp ((m:ℝ)*step.arg) : ℂ) := by
        rw [Circle.coe_exp, Complex.ofReal_mul, Complex.ofReal_intCast, mul_assoc]
      _ = 1 := by rw [ht', Circle.exp_int_mul_two_pi, Circle.coe_one]
  exfalso
  apply no_return m.natAbs (Int.natAbs_pos.mpr hm0)
  rw [← zpow_natCast, Int.natCast_natAbs]
  rcases le_total m 0 with h | h
  · rw [abs_of_nonpos h, zpow_neg, hpow, inv_one]
  · rw [abs_of_nonneg h, hpow]

/-- Closedness extends the reversible steps to every angle. -/
theorem rotate_mem (C : Set ℂ) (hc : IsClosed C) (hd : Dense (turns C : Set ℝ))
    (z : ℂ) (hz : z ∈ C) (a : ℝ) : (Circle.exp a : ℂ) * z ∈ C := by
  let f : ℝ → ℂ := fun t => (Circle.exp t : ℂ) * z
  have hf : Continuous f :=
    (continuous_subtype_val.comp Circle.exp.continuous).mul continuous_const
  have sub : (turns C : Set ℝ) ⊆ f ⁻¹' C := fun _ ht => (ht z).mp hz
  exact closure_minimal sub (hc.preimage hf) (hd a)


/-- The signed-axis reflection and the forced 2:1 reflection select
the entire disk. Only the upper bound for the first contrast is needed. -/
theorem selected_disk (C : Set ℂ) (hc : IsClosed C) (hp : Convex ℝ C)
    (h1 : (1 : ℂ) ∈ C) (hb : ∀ z ∈ C, z.re ≤ 1)
    (hj : ∀ z ∈ C, star z ∈ C)
    (hx : ∀ z ∈ C, ((3 + 4 * Complex.I) / 5) * star z ∈ C) :
    C = {z : ℂ | ‖z‖ ≤ 1} := by
  have hd := dense_turns C (step_mem_turns C hj hx)
  have hr (a : ℝ) : (Circle.exp a : ℂ) ∈ C := by
    simpa only [mul_one] using rotate_mem C hc hd 1 h1 a
  have hneg : (-1 : ℂ) ∈ C := by
    simpa only [Circle.coe_exp, Complex.exp_pi_mul_I] using hr Real.pi
  have h0 : (0 : ℂ) ∈ C := by
    have h := hp h1 hneg (show (0:ℝ) ≤ 1/2 by norm_num)
      (show (0:ℝ) ≤ 1/2 by norm_num) (by norm_num)
    simpa only [smul_neg, add_neg_cancel] using h
  ext z
  have hz' : (‖z‖ : ℂ) * (Circle.exp z.arg : ℂ) = z :=
    Complex.norm_mul_exp_arg_mul_I z
  constructor
  · intro hz
    have h := rotate_mem C hc hd z hz (-z.arg)
    have e : (Circle.exp (-z.arg) : ℂ) * z = (‖z‖ : ℂ) := by
      calc
        _ = (Circle.exp (-z.arg) : ℂ) * ((‖z‖ : ℂ) * (Circle.exp z.arg : ℂ)) := by rw [hz']
        _ = (‖z‖ : ℂ) := by
          rw [mul_left_comm, ← Circle.coe_mul, ← Circle.exp_add, neg_add_cancel,
            Circle.exp_zero, Circle.coe_one, mul_one]
    rw [e] at h
    exact hb _ h
  · intro hz
    have h := hp.smul_mem_of_zero_mem h0 (hr z.arg)
      (show ‖z‖ ∈ Set.Icc (0:ℝ) 1 from ⟨norm_nonneg z, hz⟩)
    rwa [Complex.real_smul, hz'] at h

/-- The ordinary area in the two calibrated coordinates agrees with
the binary count limit. The real area formula is from mathlib. -/
theorem selected_area (C : Set ℂ) (hc : IsClosed C) (hp : Convex ℝ C)
    (h1 : (1 : ℂ) ∈ C) (hb : ∀ z ∈ C, z.re ≤ 1)
    (hj : ∀ z ∈ C, star z ∈ C)
    (hx : ∀ z ∈ C, ((3 + 4 * Complex.I) / 5) * star z ∈ C) :
    (MeasureTheory.volume C).toReal = Real.pi := by
  have ex : {z : ℂ | ‖z‖ ≤ 1} = Metric.closedBall (0:ℂ) 1 := by
    ext z
    exact mem_closedBall_zero_iff.symm
  rw [selected_disk C hc hp h1 hb hj hx, ex, Complex.volume_closedBall]
  simp

end R2D206.Disk
