import R2DPartI.Realization

/-!
# When complete replacements enforce proportional occurrence

Let B be the admitted complete replacements. Each block contributes two
finite counts at the chosen comparison. The free-list criterion applies
only when any list of blocks is admitted. The second criterion allows
the enclosing relation to restrict which blocks can follow one another.
Neither argument tracks a subordinate microstate through replacements.
-/

set_option autoImplicit false

namespace R2D.PartI.ReplacementBalance

variable {B Q : Type} (Wi Wk : ℕ) (di dk : B → ℕ)

/-- Count all instances, including repeated completions of the same kind. -/
def total (d : B → ℕ) (xs : List B) : ℕ := (xs.map d).sum

/-- Signed cross product. This remains defined at zero counts. -/
def gap (i k : ℕ) : ℤ := (Wi : ℤ) * k - (Wk : ℤ) * i

theorem gap_sum (xs : List B) :
    gap Wi Wk (total di xs) (total dk xs) =
      (xs.map (fun b => gap Wi Wk (di b) (dk b))).sum := by
  induction xs with
  | nil => simp [gap, total]
  | cons b xs ih =>
    rw [List.map_cons, List.sum_cons, ← ih]
    simp only [total, List.map_cons, List.sum_cons, gap, Nat.cast_add]
    ring

/-- With free composition, exact balance of every record is equivalent
to balance of every single admitted block. -/
theorem free_iff :
    (∀ xs : List B, gap Wi Wk (total di xs) (total dk xs) = 0) ↔
      ∀ b, gap Wi Wk (di b) (dk b) = 0 := by
  constructor
  · intro h b
    simpa [total] using h [b]
  · intro h xs
    rw [gap_sum]
    induction xs with
    | nil => rfl
    | cons b xs ih => rw [List.map_cons, List.sum_cons, h, ih, zero_add]

theorem repeat_gap (b : B) (n : ℕ) :
    gap Wi Wk (total di (List.replicate n b)) (total dk (List.replicate n b)) =
      (n : ℤ) * gap Wi Wk (di b) (dk b) := by
  rw [gap_sum]
  simp [List.map_replicate, List.sum_replicate]

/-- Positive repetition cannot attenuate a biased ratio. -/
theorem repeat_ratio (b : B) {n : ℕ} (hn : 0 < n) :
    (total dk (List.replicate n b) : ℝ) / total di (List.replicate n b) =
      (dk b : ℝ) / di b := by
  simp only [total, List.map_replicate, List.sum_replicate, smul_eq_mul, Nat.cast_mul]
  exact mul_div_mul_left _ _ (Nat.cast_pos.mpr hn : (0 : ℝ) < n).ne'

/-- Admitted records between two readable cuts. Multiple blocks may
connect the same cuts. No assumption of free composition is made. -/
inductive Admitted (step : Q → B → Q → Prop) : Q → List B → Q → Prop
  | nil (x) : Admitted step x [] x
  | cons {x y z b xs} : step x b y → Admitted step y xs z → Admitted step x (b :: xs) z

variable {step : Q → B → Q → Prop} {x z : Q} {xs : List B}
    (φ : Q → ℤ) (localGap : ∀ a b c, step a b c →
      gap Wi Wk (di b) (dk b) = φ c - φ a)

include localGap in
/-- If the enclosing rule makes block discrepancy a difference of cut
values, all internal contributions cancel. -/
theorem telescope (h : Admitted step x xs z) :
    gap Wi Wk (total di xs) (total dk xs) = φ z - φ x := by
  rw [gap_sum]
  induction h with
  | nil => rw [List.map_nil, List.sum_nil, sub_self]
  | cons edge _ ih =>
    rw [List.map_cons, List.sum_cons, localGap _ _ _ edge, ih]
    ring

include localGap in
theorem balance_on_return (h : Admitted step x xs x) :
    gap Wi Wk (total di xs) (total dk xs) = 0 := by
  rw [telescope Wi Wk di dk φ localGap h, sub_self]

include localGap in
theorem bounded_gap (h : Admitted step x xs z)
    {L U : ℤ} (bounds : ∀ q, L ≤ φ q ∧ φ q ≤ U) :
    |gap Wi Wk (total di xs) (total dk xs)| ≤ U - L := by
  rw [telescope Wi Wk di dk φ localGap h]
  obtain ⟨hx, hx'⟩ := bounds x
  obtain ⟨hz, hz'⟩ := bounds z
  exact abs_le.mpr ⟨by omega, by omega⟩

private theorem log_estimate {a b ε : ℝ} (ha : 0 < a) (hb : 0 < b)
    (h : a - b ≤ ε * b) : Real.log a - Real.log b ≤ ε := by
  rw [← Real.log_div ha.ne' hb.ne']
  apply (Real.log_le_sub_one_of_pos (div_pos ha hb)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ hb]
  linarith

/-- P1 at tolerance ε follows when the absolute discrepancy is at most
ε times each cross product. A fixed bound on the gap therefore suffices
once both products are large enough. -/
theorem proportional_of_gap {i k : ℕ} (hi : 0 < i) (hk : 0 < k)
    (hWi : 0 < Wi) (hWk : 0 < Wk) {ε : ℝ}
    (h : |(gap Wi Wk i k : ℝ)| ≤ ε * min ((Wi : ℝ) * k) ((Wk : ℝ) * i))
    (he : 0 ≤ ε) :
    Realization.Proportional (Real.log ((k : ℝ) / i)) (Real.log ((Wk : ℝ) / Wi)) ε := by
  have hx : (0 : ℝ) < Wi := by positivity
  have hy : (0 : ℝ) < Wk := by positivity
  have hu : (0 : ℝ) < i := by positivity
  have hv : (0 : ℝ) < k := by positivity
  have e₁ := h.trans (mul_le_mul_of_nonneg_left (min_le_left _ _) he)
  have e₂ := h.trans (mul_le_mul_of_nonneg_left (min_le_right _ _) he)
  simp only [gap, Int.cast_sub, Int.cast_mul, Int.cast_natCast] at e₁ e₂
  rw [abs_sub_comm] at e₁
  have l := log_estimate (mul_pos hy hu) (mul_pos hx hv) ((le_abs_self _).trans e₁)
  have u := log_estimate (mul_pos hx hv) (mul_pos hy hu) ((le_abs_self _).trans e₂)
  rw [Real.log_mul hy.ne' hu.ne', Real.log_mul hx.ne' hv.ne'] at l u
  unfold Realization.Proportional
  rw [Real.log_div hv.ne' hu.ne', Real.log_div hy.ne' hx.ne']
  exact abs_le.mpr ⟨by linarith, by linarith⟩

end R2D.PartI.ReplacementBalance
