import R2DPartI.ReturnCriterion

/-!
# Uniform proportional occurrence over all long admitted records

Length here means the combined count in the two classes under comparison.
It is neither elapsed time nor the number of replacement blocks. The
criterion is deterministic and uniform over admissible records. A weaker
claim about a selected realization need not have the same converse.

The large-count condition is vacuous when the two classes cannot accrue
arbitrarily many occurrences. A single repeatable return with positive
combined count suffices for nonvacuity, as proved below.
-/

set_option autoImplicit false

namespace R2D.PartI.Convergence
open ReplacementBalance ReturnCriterion

variable {B Q : Type} {step : Q → B → Q → Prop} {x : Q} {xs : List B}
  (Wi Wk : ℕ) (di dk : B → ℕ)

/-- At every positive log tolerance the whole admissible family has
a common resolution threshold. Both counts must be positive beyond it. -/
def UniformP1 (s : Q → B → Q → Prop) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ a bs c, Admitted s a bs c →
    N ≤ total di bs + total dk bs →
      0 < total di bs ∧ 0 < total dk bs ∧
      Realization.Proportional (Real.log ((total dk bs : ℝ) / total di bs))
        (Real.log ((Wk : ℝ) / Wi)) ε

theorem total_repeat (d : B → ℕ) (bs : List B) (n : ℕ) :
    total d (List.replicate n bs).flatten = n * total d bs := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, Nat.succ_mul, add_comm]
    simp only [total, List.map_append, List.sum_append] at ih ⊢
    rw [ih]

private theorem large_repeat (n : ℕ) (pos : 0 < total di xs + total dk xs) :
    n ≤ total di (List.replicate (n+1) xs).flatten +
      total dk (List.replicate (n+1) xs).flatten := by
  rw [total_repeat, total_repeat, ← Nat.mul_add]
  exact (Nat.le_succ n).trans (Nat.le_mul_of_pos_right _ pos)

/-- A productive return rules out a vacuous assertion about long records. -/
theorem nonvacuous (p : Admitted step x xs x) (pos : 0 < total di xs + total dk xs)
    (n : ℕ) : ∃ bs, Admitted step x bs x ∧ n ≤ total di bs + total dk bs :=
  ⟨_, repeat_return p (n+1), large_repeat di dk n pos⟩

/-- If the absolute gap is at most M, a combined count strictly above
M + 2M/ε guarantees positivity and the specified log tolerance. -/
theorem resolution {i k : ℕ} (hWi : 0 < Wi) (hWk : 0 < Wk)
    {M ε : ℝ} (he : 0 < ε) (bound : |(gap Wi Wk i k : ℝ)| ≤ M)
    (size : M + 2 * (M / ε) < (i : ℝ) + k) :
    0 < i ∧ 0 < k ∧ Realization.Proportional (Real.log ((k : ℝ) / i))
      (Real.log ((Wk : ℝ) / Wi)) ε := by
  have hM := (abs_nonneg _).trans bound
  have hd := div_nonneg hM he.le
  have li : (i : ℝ) ≤ (Wk : ℝ) * i := by
    exact_mod_cast Nat.le_mul_of_pos_left i hWk
  have lk : (k : ℝ) ≤ (Wi : ℝ) * k := by
    exact_mod_cast Nat.le_mul_of_pos_left k hWi
  have pair := abs_le.mp bound
  simp only [gap, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at pair
  have lo : M / ε < (Wi : ℝ) * k := by linarith
  have hi : M / ε < (Wk : ℝ) * i := by linarith
  have ip : 0 < i := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at hi
    exact (not_lt_of_ge hd) hi
  have kp : 0 < k := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h, Nat.cast_zero, mul_zero] at lo
    exact (not_lt_of_ge hd) lo
  refine ⟨ip, kp, proportional_of_gap Wi Wk ip kp hWi hWk (bound.trans ?_) he.le⟩
  rw [mul_comm]
  exact (div_le_iff₀ he).mp (le_min lo.le hi.le)

/-- Sufficiency uses no condition on which pairs of cuts are connected. -/
theorem uniform_of_bounded (hWi : 0 < Wi) (hWk : 0 < Wk)
    (M : ℤ) (bound : ∀ a bs c, Admitted step a bs c →
      |discrepancy Wi Wk di dk bs| ≤ M) :
    UniformP1 Wi Wk di dk step := by
  intro ε he
  obtain ⟨N, hN⟩ := exists_nat_gt ((M : ℝ) + 2 * (M / ε))
  refine ⟨N, ?_⟩
  intro a bs c p large
  have gapBound := (Int.cast_le (R := ℝ)).mpr (bound a bs c p)
  rw [Int.cast_abs] at gapBound
  apply resolution Wi Wk hWi hWk he gapBound
  exact hN.trans_le (by exact_mod_cast large)

/-- Every nonempty repeatable count must achieve the limiting ratio
already. Repetition cannot change its ratio. Zero-count returns balance
automatically. No finiteness or connectivity of cuts is needed here. -/
theorem balanced_of_uniform (hWi : 0 < Wi) (hWk : 0 < Wk)
    (u : UniformP1 Wi Wk di dk step) : Balanced Wi Wk di dk step := by
  intro a bs p
  by_cases pos : 0 < total di bs + total dk bs
  · have fixed : ∀ ε : ℝ, 0 < ε → 0 < total di bs ∧ 0 < total dk bs ∧
        Realization.Proportional (Real.log ((total dk bs : ℝ) / total di bs))
          (Real.log ((Wk : ℝ) / Wi)) ε := by
      intro ε he
      obtain ⟨N, hN⟩ := u ε he
      have h := hN a _ a (repeat_return p (N+1)) (large_repeat di dk N pos)
      simp only [total_repeat, Nat.cast_mul] at h
      rw [mul_div_mul_left _ _ (Nat.cast_pos.mpr (Nat.succ_pos N) :
        (0 : ℝ) < (N+1 : ℕ)).ne'] at h
      refine ⟨?_, ?_, h.2.2⟩
      · by_contra! hi
        have lt := h.1
        simp [Nat.eq_zero_of_le_zero hi] at lt
      · by_contra! hk
        have lt := h.2.1
        simp [Nat.eq_zero_of_le_zero hk] at lt
    obtain ⟨hi, hk, _⟩ := fixed 1 one_pos
    have eq : Real.log ((total dk bs : ℝ) / total di bs) =
        Real.log ((Wk : ℝ) / Wi) := by
      apply sub_eq_zero.mp
      apply abs_nonpos_iff.mp
      apply le_of_forall_pos_le_add
      intro ε he
      rw [zero_add]
      exact (fixed ε he).2.2
    have hi' : (0 : ℝ) < total di bs := Nat.cast_pos.mpr hi
    have hWi' : (0 : ℝ) < Wi := Nat.cast_pos.mpr hWi
    have ratios := Real.log_injOn_pos (div_pos (Nat.cast_pos.mpr hk) hi')
      (div_pos (Nat.cast_pos.mpr hWk) hWi') eq
    have cross := (div_eq_div_iff hi'.ne' hWi'.ne').mp ratios
    rw [mul_comm _ (Wi : ℝ)] at cross
    unfold discrepancy gap
    apply sub_eq_zero.mpr
    have hn : Wi * total dk bs = Wk * total di bs := by exact_mod_cast cross
    exact_mod_cast hn
  · have hi : total di bs = 0 := by omega
    have hk : total dk bs = 0 := by omega
    simp [discrepancy, gap, hi, hk]

/-- Uniform approximate occurrence is equivalent to exact balance
on all admitted returns in this finite strongly connected setting. -/
theorem uniform_iff_balanced [Fintype Q] (conn : Connected step)
    (hWi : 0 < Wi) (hWk : 0 < Wk) :
    UniformP1 Wi Wk di dk step ↔ Balanced Wi Wk di dk step := by
  refine ⟨balanced_of_uniform Wi Wk di dk hWi hWk, fun bal => ?_⟩
  obtain ⟨M, bound⟩ := (balanced_iff_bounded Wi Wk di dk conn).mp bal
  exact uniform_of_bounded Wi Wk di dk hWi hWk M bound

end R2D.PartI.Convergence
