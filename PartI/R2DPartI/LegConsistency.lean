import R2DPartI.Returns

/-!
# A test of the identification between a directional ratio and a sum of increments

The extra equation tested here is ∑ Δτ = log η. It would identify a
single comparison of opposed legs with the sum of local increments
on a native return. The six postulates do not require this equation.

For the converse, local occurrence and asymmetry increments may be
chosen freely as real coordinates subject to the displayed constraints.
No existence of integer counts for arbitrary real logarithms is asserted.
The two-leg example uses positive integer ratios throughout.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.LegConsistency
open Realization

variable {m i k N a : ℕ} {S T G A ε : Fin m → ℝ} {η out bg scale : ℝ}

/-- The increments of one reading of the local states sum to zero on a return. -/
theorem state_sum {M : Type} (r : Returns.Return M) (value : M → ℝ) :
    (∑ j : Fin r.val.length,
      (value (r.val.state j.succ) - value (r.val.state j.castSucc))) = 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ (value ∘ r.val.state)).symm.trans
    (Fin.sum_univ_castSucc (value ∘ r.val.state))
  simp only [Function.comp_apply, r.property] at h
  linarith

/-- In particular, fixed local occurrence coordinates cannot supply P3's
strict leg loss via this sum. No bound on the P1 errors is needed. -/
theorem fixed_occurrence_excludes_sum {M : Type} (r : Returns.Return M)
    (value : M → ℝ) (hi : 0 < i) (hk : 0 < k) (p₃ : FiniteEfficiency η i k) :
    (∑ j : Fin r.val.length,
      (value (r.val.state j.succ) - value (r.val.state j.castSucc))) ≠ Real.log η := by
  rw [state_sum]
  exact (neg_pos.mp (efficiency_and_loss hi hk p₃).2.2.1).ne'

/-- A native return and P1 give a bound even for occurrence increments
read in different enclosing contexts. -/
theorem return_bound (native : (∑ j, S j) = 0)
    (p₁ : ∀ j, Proportional (T j) (S j) (ε j)) :
    |∑ j, T j| ≤ ∑ j, ε j := by
  have h := Finset.abs_sum_le_sum_abs (fun j => T j - S j) Finset.univ
  rw [Finset.sum_sub_distrib, native, sub_zero] at h
  exact h.trans (Finset.sum_le_sum fun j _ => p₁ j)

/-- Exact P2 and P4 link the two context-dependent sums. -/
theorem closure_sum (p₂ : ∀ j, BiasedOccupancy (G j) (T j) (A j))
    (p₄ : RecurrenceLaw (∑ j, A j) out bg scale N a) :
    (∑ j, G j) = (∑ j, T j) + (out + bg) * scale * ((N : ℝ) / a) := by
  rw [← (show (∑ j, A j) = _ from p₄), ← Finset.sum_add_distrib]
  exact Finset.sum_congr rfl (fun j _ => p₂ j)

/-- A necessary test using only the occupancy increments, upper reading,
and occurrence tolerances. This test does not assume the leg identification. -/
theorem occupancy_bound (native : (∑ j, S j) = 0)
    (p₁ : ∀ j, Proportional (T j) (S j) (ε j))
    (p₂ : ∀ j, BiasedOccupancy (G j) (T j) (A j))
    (p₄ : RecurrenceLaw (∑ j, A j) out bg scale N a) :
    |(∑ j, G j) - (out + bg) * scale * ((N : ℝ) / a)| ≤ ∑ j, ε j := by
  rw [closure_sum p₂ p₄, add_sub_cancel_right]
  exact return_bound native p₁

/-- With a fixed state reading of occupancy the left side is just the
absolute enclosing term. Varying the enclosing context can evade this test. -/
theorem fixed_occupancy_bound (native : (∑ j, S j) = 0)
    (same : (∑ j, G j) = 0) (p₁ : ∀ j, Proportional (T j) (S j) (ε j))
    (p₂ : ∀ j, BiasedOccupancy (G j) (T j) (A j))
    (p₄ : RecurrenceLaw (∑ j, A j) out bg scale N a) :
    |(out + bg) * scale * ((N : ℝ) / a)| ≤ ∑ j, ε j := by
  simpa only [same, zero_sub, abs_neg] using occupancy_bound native p₁ p₂ p₄

/-- Testing the extra identification on m local increments with a common
log tolerance. A loss above this threshold excludes the identification. -/
theorem uniform_budget {δ : ℝ} (native : (∑ j, S j) = 0)
    (p₁ : ∀ j, Proportional (T j) (S j) δ)
    (identify : (∑ j, T j) = Real.log η) :
    -Real.log η ≤ (m : ℝ) * δ := by
  have h := return_bound (ε := fun _ => δ) native p₁
  rw [identify] at h
  simpa using (neg_le_abs (Real.log η)).trans h

/-- A nonzero strict loss is impossible under exact P1 and the extra equation. -/
theorem exact_excludes_sum (hi : 0 < i) (hk : 0 < k) (p₃ : FiniteEfficiency η i k)
    (native : (∑ j, S j) = 0) (p₁ : ∀ j, Proportional (T j) (S j) 0) :
    (∑ j, T j) ≠ Real.log η := by
  intro h
  have q := uniform_budget native p₁ h
  rw [mul_zero] at q
  exact (not_le_of_gt (efficiency_and_loss hi hk p₃).2.2.1) q

/-- The P3 loss is fixed. This equivalence asks for a fit in free real
coordinates with given occupancy increments, upper comparison, native
increments and error bounds. The sufficiency proof allocates loss in
proportion to the available tolerances. It is a consistency test, not
an independent physical selection rule. -/
theorem fit_iff (hi : 0 < i) (hk : 0 < k) (p₃ : FiniteEfficiency η i k)
    (native : (∑ j, S j) = 0) (nonneg : ∀ j, 0 ≤ ε j) :
    (∃ T A : Fin m → ℝ,
      (∀ j, Proportional (T j) (S j) (ε j)) ∧
      (∀ j, BiasedOccupancy (G j) (T j) (A j)) ∧
      RecurrenceLaw (∑ j, A j) out bg scale N a ∧
      (∑ j, T j) = Real.log η) ↔
    -Real.log η ≤ (∑ j, ε j) ∧
      (∑ j, G j) = Real.log η + (out + bg) * scale * ((N : ℝ) / a) := by
  constructor
  · rintro ⟨T,A,p₁,p₂,p₄,identify⟩
    have h := return_bound native p₁
    rw [identify] at h
    exact ⟨(neg_le_abs _).trans h, (closure_sum p₂ p₄).trans (by rw [identify])⟩
  · rintro ⟨budget,eq⟩
    have loss := (efficiency_and_loss hi hk p₃).2.2.1
    have pos : 0 < (∑ j, ε j) := loss.trans_le budget
    let c := -Real.log η / ∑ j, ε j
    have cp : 0 < c := div_pos loss pos
    have cb : c ≤ 1 := (div_le_one pos).mpr budget
    let T := fun j => S j - c * ε j
    have idt : (∑ j, T j) = Real.log η := by
      simp only [T, Finset.sum_sub_distrib, native, ← Finset.mul_sum, c,
        div_mul_cancel₀ _ pos.ne', zero_sub, neg_neg]
    refine ⟨T, fun j => G j - T j, ?_, ?_, ?_, idt⟩
    · intro j
      have hj : T j - S j = -(c * ε j) := by unfold T; ring
      rw [Proportional, hj, abs_neg, abs_of_nonneg (mul_nonneg cp.le (nonneg j))]
      exact mul_le_of_le_one_left (nonneg j) cb
    · intro j
      unfold BiasedOccupancy
      ring
    · rw [RecurrenceLaw, Finset.sum_sub_distrib, eq, idt]
      ring

/-- With the extra leg equation and P5, the sum of occupied log increments
is the difference of the P4 reading and the separately measured P5 increment.
An occupancy return forces equality only in this particular joint model. -/
theorem two_background_readings {dΦ : ℝ}
    (p₂ : ∀ j, BiasedOccupancy (G j) (T j) (A j))
    (p₄ : RecurrenceLaw (∑ j, A j) out bg scale N a)
    (p₅ : SecondLaw dΦ η) (identify : (∑ j, T j) = Real.log η) :
    (∑ j, G j) = (out + bg) * scale * ((N : ℝ) / a) - dΦ := by
  rw [closure_sum p₂ p₄, identify, show dΦ = _ from p₅]
  ring

/-- A sharp two-leg example. Both opposed contexts have a local occurrence
ratio one half and occupancy ratio one. The leg ratio is one quarter.
The P4 background part is log 2, while the full P5 increment is log 4. -/
theorem two_legs :
    let T := fun _ : Fin 2 => Real.log (1/2)
    let A := fun _ : Fin 2 => Real.log 2
    (∀ j, Proportional (T j) 0 (Real.log 2)) ∧
    (∀ j, BiasedOccupancy 0 (T j) (A j)) ∧
    FiniteEfficiency (1/4) 1 1 ∧
    RecurrenceLaw (∑ j, A j) (Real.log 2) (Real.log 2) 1 1 1 ∧
    SecondLaw (Real.log (12/3)) (1/4) ∧
    (∑ j, T j) = Real.log (1/4) ∧
    -Real.log (1/4) = 2 * Real.log 2 ∧
    Real.log 2 < Real.log (12/3) := by
  have h : 0 < Real.log 2 := Real.log_pos (by norm_num)
  have z : Real.log 4 = Real.log 2 + Real.log 2 := by
    rw [← Real.log_mul (by norm_num : (2 : ℝ) ≠ 0) (by norm_num)]
    norm_num
  have v : Real.log (12/3) = Real.log 4 := by norm_num
  dsimp only
  simp only [v, one_div, Real.log_inv, z]
  constructor
  · intro j
    rw [Proportional, sub_zero, abs_neg, abs_of_pos h]
  constructor
  · intro j
    rw [BiasedOccupancy, neg_add_cancel]
  refine ⟨by norm_num [FiniteEfficiency, factor], ?_, ?_, ?_, ?_, ?_⟩
  · simp [RecurrenceLaw, two_mul]
  · rw [SecondLaw, Real.log_inv, z, neg_neg]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    push_cast
    ring
  · rw [neg_neg, two_mul]
  · linarith

/-- For a fixed return length and fixed finite P3 counts, improving the
accuracy of every local occurrence increment without limit precludes
the leg identification, even if the contexts vary with the tolerance. -/
theorem fixed_loss_obstruction (hi : 0 < i) (hk : 0 < k) (p₃ : FiniteEfficiency η i k)
    (native : (∑ j, S j) = 0) :
    ¬ (∀ δ : ℝ, 0 < δ → ∃ U : Fin m → ℝ,
        (∀ j, Proportional (U j) (S j) δ) ∧ (∑ j, U j) = Real.log η) := by
  intro all
  have pos : 0 < (m : ℝ) + 1 := by positivity
  have loss := (efficiency_and_loss hi hk p₃).2.2.1
  let δ := -Real.log η / ((m : ℝ) + 1)
  have hd : 0 < δ := div_pos loss pos
  obtain ⟨U,h,e⟩ := all δ hd
  have bound := uniform_budget native h e
  have cancel : δ * ((m : ℝ) + 1) = -Real.log η := div_mul_cancel₀ _ pos.ne'
  linarith

/-- Varying the finite counts instead gives examples with arbitrarily
small P1 errors. Each context uses the ratio n/(n+1), on opposed
transitions with equal native counts. The leg counts are (n+1)² and n².
The tolerance δ is attained at each edge. -/
theorem varying_counts (n : ℕ) (hn : 0 < n) :
    let r := (n : ℝ) / ((n : ℝ) + 1)
    let δ := Real.log (((n : ℝ) + 1) / n)
    let η' := (n : ℝ)^2 / ((n : ℝ) + 1)^2
    let Φ := Real.log (((n : ℝ) + 1)^2 / (n : ℝ)^2)
    let U := fun _ : Fin 2 => Real.log r
    let B := fun _ : Fin 2 => δ
    0 < δ ∧ δ ≤ 1 / (n : ℝ) ∧
    (∀ j, Proportional (U j) 0 δ) ∧
    (∀ j, BiasedOccupancy 0 (U j) (B j)) ∧
    FiniteEfficiency η' n n ∧
    RecurrenceLaw (∑ j, B j) δ δ 1 1 1 ∧
    SecondLaw Φ η' ∧
    (∑ j, U j) = Real.log η' ∧
    -Real.log η' = 2 * δ ∧ δ < Φ := by
  have x : 0 < (n : ℝ) := Nat.cast_pos.mpr hn
  have y : 0 < (n : ℝ) + 1 := by positivity
  have h : 0 < Real.log (((n : ℝ) + 1) / n) :=
    Real.log_pos ((one_lt_div x).mpr (by linarith))
  have a : Real.log ((n : ℝ) / ((n : ℝ) + 1)) =
      -Real.log (((n : ℝ) + 1) / n) := by rw [← Real.log_inv, inv_div]
  have b : Real.log (((n : ℝ) + 1)^2 / (n : ℝ)^2) =
      2 * Real.log (((n : ℝ) + 1) / n) := by
    rw [← div_pow, Real.log_pow]
    norm_num
  have c : Real.log ((n : ℝ)^2 / ((n : ℝ) + 1)^2) =
      -(2 * Real.log (((n : ℝ) + 1) / n)) := by
    rw [← b, ← Real.log_inv, inv_div]
  dsimp only
  refine ⟨h, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · apply (Real.log_le_sub_one_of_pos (div_pos y x)).trans
    rw [add_div, div_self x.ne']
    linarith
  · intro j
    rw [Proportional, sub_zero, a, abs_neg, abs_of_pos h]
  · intro j
    rw [BiasedOccupancy, a, neg_add_cancel]
  · rw [FiniteEfficiency, factor_product, sq, sq]
  · simp [RecurrenceLaw, two_mul]
  · rw [SecondLaw, b, c, neg_neg]
  · simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, a, c]
    push_cast
    ring
  · rw [c, neg_neg]
  · rw [b]
    linarith

/-- One extra alternative in the denominator gives a completely specified
local log error relative to the native ratio i/k. -/
def increment (k : ℕ) := Real.log (((k : ℝ) + 1) / k)

theorem increment_bounds (hk : 0 < k) : 0 < increment k ∧ increment k ≤ 1 / (k : ℝ) := by
  have x : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have y : 0 < (k : ℝ) + 1 := by positivity
  refine ⟨Real.log_pos ((one_lt_div x).mpr (by linarith)), ?_⟩
  apply (Real.log_le_sub_one_of_pos (div_pos y x)).trans
  rw [add_div, div_self x.ne']
  linarith

theorem single_leg (hi : 0 < i) (hk : 0 < k) :
    let native := Real.log ((i : ℝ) / k)
    let realized := Real.log (factor i k)
    |realized - native| = increment k ∧
    Proportional realized native (increment k) ∧
    BiasedOccupancy native realized (increment k) := by
  have x : 0 < (i : ℝ) := Nat.cast_pos.mpr hi
  have y : 0 < (k : ℝ) := Nat.cast_pos.mpr hk
  have z : 0 < (k : ℝ) + 1 := by positivity
  have eq : Real.log ((i : ℝ) / k) = Real.log (factor i k) + increment k := by
    rw [factor, increment, Real.log_div x.ne' y.ne', Real.log_div x.ne' z.ne',
      Real.log_div z.ne' y.ne']
    ring
  have error : |Real.log (factor i k) - Real.log ((i : ℝ) / k)| = increment k := by
    rw [eq, ← sub_sub, sub_self, zero_sub, abs_neg, abs_of_pos (increment_bounds hk).1]
  exact ⟨error, error.le, eq⟩

/-- Two different contexts can realize the opposed factors themselves.
Here the native and occupied readings agree on each leg. The local
asymmetries are the two exact positive P1 errors, whose sum is the
P3 loss. One P4 calibration is exhibited, and the separate P5 increment
comes from the ratio of the integer products. This tests consistency
of the log readings. The assignment of contexts is a hypothesis. -/
theorem opposed_contexts (hi : 0 < i) (hk : 0 < k) :
    let s := Real.log ((i : ℝ) / k)
    let t := Real.log ((k : ℝ) / i)
    let u := Real.log (factor i k)
    let v := Real.log (factor k i)
    let e := factor i k * factor k i
    let Φ := Real.log ((((i : ℝ) + 1) * ((k : ℝ) + 1)) / ((i : ℝ) * k))
    s + t = 0 ∧
    Proportional u s (increment k) ∧ Proportional v t (increment i) ∧
    BiasedOccupancy s u (increment k) ∧ BiasedOccupancy t v (increment i) ∧
    FiniteEfficiency e i k ∧ u + v = Real.log e ∧
    -Real.log e = increment k + increment i ∧
    RecurrenceLaw (increment k + increment i) (increment k) (increment i) 1 1 1 ∧
    SecondLaw Φ e ∧ increment i < Φ := by
  have h := single_leg hi hk
  have l := single_leg hk hi
  have hp : 0 < factor i k := by unfold factor; positivity
  have lp : 0 < factor k i := by unfold factor; positivity
  have zero : Real.log ((i : ℝ) / k) + Real.log ((k : ℝ) / i) = 0 := by
    rw [← inv_div (k : ℝ) (i : ℝ), Real.log_inv, neg_add_cancel]
  have add := Real.log_mul hp.ne' lp.ne'
  have loss : -Real.log (factor i k * factor k i) = increment k + increment i := by
    rw [add]
    have a := h.2.2
    have b := l.2.2
    unfold BiasedOccupancy at a b
    linarith
  have eq := (efficiency_and_loss hi hk (η := factor i k * factor k i) rfl).2.2.2
  refine ⟨zero, h.2.1, l.2.1, h.2.2, l.2.2, rfl, add.symm, loss, ?_, eq.symm, ?_⟩
  · simp [RecurrenceLaw]
  · rw [← eq, loss]
    exact lt_add_of_pos_left _ (increment_bounds hk).1

end R2D.PartI.LegConsistency
end
