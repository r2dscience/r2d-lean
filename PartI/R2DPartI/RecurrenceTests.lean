import R2DPartI.Realization
import R2DPartI.Returns

/-!
# Two tests for the recurrence law

P2 on successive edges determines the total by endpoint data. Returning to
a local label forces cancellation if both readings are fixed functions of
that label. The same label under a different enclosing condition can have
different readings. Separately, integer recurrence counts constrain the
relative sizes of two logarithmic readings.
-/

set_option autoImplicit false

noncomputable section
namespace R2D.PartI.RecurrenceTests

open Realization

private theorem telescope {n : ℕ} (f : Fin (n + 1) → ℝ) :
    ∑ j : Fin n, (f j.succ - f j.castSucc) = f (Fin.last n) - f 0 := by
  rw [Finset.sum_sub_distrib]
  have h := (Fin.sum_univ_succ f).symm.trans (Fin.sum_univ_castSucc f)
  linarith

/-- This identity allows the readings at repeated labels to differ. -/
theorem endpoint_difference {n : ℕ} (G τ : Fin (n + 1) → ℝ) (A : Fin n → ℝ)
    (p₂ : ∀ j : Fin n, BiasedOccupancy (G j.succ - G j.castSucc)
      (τ j.succ - τ j.castSucc) (A j)) :
    (∑ j, A j) = (G (Fin.last n) - τ (Fin.last n)) - (G 0 - τ 0) := by
  rw [← telescope (fun j => G j - τ j)]
  apply Finset.sum_congr rfl
  intro j _
  have h := p₂ j
  unfold BiasedOccupancy at h
  linarith

variable {M : Type} (r : Returns.Return M) (G τ : M → ℝ) (A : Fin r.val.length → ℝ)
  (p₂ : ∀ j : Fin r.val.length, BiasedOccupancy
    (G (r.val.state j.succ) - G (r.val.state j.castSucc))
    (τ (r.val.state j.succ) - τ (r.val.state j.castSucc)) (A j))

include p₂ in
/-- With both readings fixed by the local state, the sum vanishes on any return. -/
theorem fixed_return :
    (∑ j, A j) = 0 := by
  rw [endpoint_difference (G ∘ r.val.state) (τ ∘ r.val.state) A p₂]
  simp only [Function.comp_apply, r.property, sub_self]

include p₂ in
/-- Identifying P4's local reading with this sum rules out a nonzero
enclosing contribution for positive recurrence counts. -/
theorem fixed_return_excludes_nonzero (out bg scale : ℝ) {N a : ℕ}
    (hN : 0 < N) (ha : 0 < a) (hne : (out + bg) * scale ≠ 0) :
    ¬ RecurrenceLaw (∑ j, A j) out bg scale N a := by
  rw [fixed_return r G τ A p₂, RecurrenceLaw]
  exact Ne.symm (mul_ne_zero hne (div_pos (Nat.cast_pos.mpr hN) (Nat.cast_pos.mpr ha)).ne')

/-- For logarithms of positive integer counts, P4 amounts to equality
of powers. Calibrating the enclosing term is a separate hypothesis. -/
theorem log_counts_iff (out bg scale : ℝ) {x y N a : ℕ}
    (hx : 0 < x) (hy : 0 < y) (ha : 0 < a)
    (hscale : (out + bg) * scale = Real.log y) :
    RecurrenceLaw (Real.log x) out bg scale N a ↔ x ^ a = y ^ N := by
  rw [weighted_iff ha, hscale, mul_comm _ (a : ℝ), mul_comm _ (N : ℝ),
    ← Real.log_pow, ← Real.log_pow]
  constructor
  · intro h
    have px : (0 : ℝ) < (x : ℝ) ^ a := pow_pos (Nat.cast_pos.mpr hx) a
    have py : (0 : ℝ) < (y : ℝ) ^ N := pow_pos (Nat.cast_pos.mpr hy) N
    have eq := Real.log_injOn_pos px py h
    exact_mod_cast eq
  · intro h
    apply congrArg Real.log
    exact_mod_cast h

/-- A positive power of two cannot equal a power of three, even if the
enclosing count is allowed to be zero. -/
theorem log_two_three_impossible (out bg scale : ℝ) {N a : ℕ} (ha : 0 < a)
    (hscale : (out + bg) * scale = Real.log 3) :
    ¬ RecurrenceLaw (Real.log 2) out bg scale N a := by
  have h := log_counts_iff out bg scale (x := 2) (y := 3) (N := N)
    (by decide) (by decide) ha (by norm_num; exact hscale)
  norm_num at h
  rw [h]
  intro heq
  have he : Even ((2 : ℕ) ^ a) := Nat.even_pow.mpr ⟨Nat.even_iff.mpr rfl, ha.ne'⟩
  rw [heq] at he
  exact Nat.not_even_iff_odd.mpr ((show Odd (3 : ℕ) from Nat.odd_iff.mpr rfl).pow) he

end R2D.PartI.RecurrenceTests
end
