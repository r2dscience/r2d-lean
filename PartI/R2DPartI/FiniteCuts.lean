import R2DPartI.Convergence

/-!
# Uniform convergence without a connectivity hypothesis

For finitely many cuts, bounded single-block gaps suffice. Delete the
prefix through the last return to the initial cut. Its discrepancy is
zero by balance. After one more block, every remaining departure uses
a smaller set of cuts. This argument also covers irreversible steps.
-/

set_option autoImplicit false
namespace R2D.PartI.FiniteCuts
open ReplacementBalance ReturnCriterion Convergence
open scoped Classical

variable {B Q : Type} {step : Q → B → Q → Prop} {x z : Q} {xs : List B}
  (Wi Wk : ℕ) (di dk : B → ℕ)

private def onSet (s : Q → B → Q → Prop) (S : Finset Q) (a : Q) (b : B) (c : Q) :=
  s a b c ∧ a ∈ S

private theorem last_exit {S : Finset Q} (u : Q) (p : Admitted (onSet step S) x xs z) :
    Admitted (onSet step (S.erase u)) x xs z ∨
    ∃ pre b v rest, xs = pre ++ b :: rest ∧ Admitted step x pre u ∧
      step u b v ∧ Admitted (onSet step (S.erase u)) v rest z := by
  induction p with
  | nil => exact .inl (.nil _)
  | @cons a c d b bs e _ ih =>
    rcases ih with avoid | ⟨pre, f, v, rest, rfl, start, edge, finish⟩
    · by_cases h : a = u
      · subst a
        exact .inr ⟨[], b, c, bs, rfl, .nil _, e.1, avoid⟩
      · exact .inl (.cons ⟨e.1, Finset.mem_erase.mpr ⟨h,e.2⟩⟩ avoid)
    · exact .inr ⟨b :: pre, f, v, rest, rfl, .cons e.1 start, edge, finish⟩

private theorem restrict_bound (bal : Balanced Wi Wk di dk step)
    {M : ℤ} (hm : 0 ≤ M) (bound : ∀ a b c, step a b c → |gap Wi Wk (di b) (dk b)| ≤ M)
    (n : ℕ) (S : Finset Q) (size : S.card ≤ n)
    (p : Admitted (onSet step S) x xs z) :
    |discrepancy Wi Wk di dk xs| ≤ (n : ℤ) * M := by
  induction n generalizing S x xs z with
  | zero =>
    cases p with
    | nil => simp [discrepancy, total, gap]
    | cons e _ => have hp := Finset.card_pos.mpr ⟨_, e.2⟩; omega
  | succ n ih =>
    cases p with
    | nil => simp only [discrepancy, total, List.map_nil, List.sum_nil, gap,
        Nat.cast_zero, mul_zero, sub_zero, abs_zero]; positivity
    | @cons a c d b bs e tail =>
      have smaller : (S.erase x).card ≤ n := by rw [Finset.card_erase_of_mem e.2]; omega
      have peel : ∀ f v rest, step x f v → Admitted (onSet step (S.erase x)) v rest z →
          |discrepancy Wi Wk di dk (f :: rest)| ≤ ((n + 1 : ℕ) : ℤ) * M := by
        intro f v rest edge finish
        have hh := ih _ smaller finish
        have h := bound _ _ _ edge
        have first : discrepancy Wi Wk di dk [f] = gap Wi Wk (di f) (dk f) := by
          simp [discrepancy, total]
        rw [show f :: rest = [f] ++ rest from rfl, discrepancy_append, first]
        exact (abs_add_le _ _).trans ((add_le_add h hh).trans (by push_cast; rw [add_mul, one_mul, add_comm]))
      rcases last_exit x tail with avoid | ⟨pre, f, v, rest, rfl, start, edge, finish⟩
      · exact peel b c bs e.1 avoid
      · have zero := bal x _ (.cons e.1 start)
        rw [show b :: (pre ++ f :: rest) = (b :: pre) ++ f :: rest from rfl,
          discrepancy_append, zero, zero_add]
        exact peel f v rest edge finish

/-- A record's absolute gap is at most the number of cuts times the
largest allowed absolute single-block gap. -/
theorem gap_bound [Fintype Q] (bal : Balanced Wi Wk di dk step)
    {M : ℤ} (hm : 0 ≤ M) (bound : ∀ a b c, step a b c → |gap Wi Wk (di b) (dk b)| ≤ M)
    (p : Admitted step x xs z) :
    |discrepancy Wi Wk di dk xs| ≤ (Fintype.card Q : ℤ) * M := by
  apply restrict_bound Wi Wk di dk bal hm bound _ Finset.univ (by simp) (x := x) (z := z)
  induction p with
  | nil => exact .nil _
  | cons e _ ih => exact .cons ⟨e, Finset.mem_univ _⟩ ih

theorem uniform_iff_returns [Fintype Q] (hWi : 0 < Wi) (hWk : 0 < Wk)
    {M : ℤ} (hm : 0 ≤ M) (bound : ∀ a b c, step a b c → |gap Wi Wk (di b) (dk b)| ≤ M) :
    UniformP1 Wi Wk di dk step ↔ Balanced Wi Wk di dk step := by
  refine ⟨balanced_of_uniform Wi Wk di dk hWi hWk, fun bal => ?_⟩
  exact uniform_of_bounded Wi Wk di dk hWi hWk _ (fun _ _ _ p =>
    gap_bound Wi Wk di dk bal hm bound p)

/-- Finiteness of the block set supplies the required bound automatically. -/
theorem finite_iff [Fintype Q] [Fintype B] (hWi : 0 < Wi) (hWk : 0 < Wk) :
    UniformP1 Wi Wk di dk step ↔ Balanced Wi Wk di dk step := by
  let f := fun b => |gap Wi Wk (di b) (dk b)|
  apply uniform_iff_returns Wi Wk di dk hWi hWk (M := ∑ b, f b)
  · exact Finset.sum_nonneg (fun _ _ => abs_nonneg _)
  · exact fun _ b _ _ => Finset.single_le_sum (f := f) (fun _ _ => abs_nonneg _)
      (Finset.mem_univ b)

end R2D.PartI.FiniteCuts
