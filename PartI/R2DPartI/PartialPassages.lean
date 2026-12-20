import R2DPartI.SharedEnclosure

/-!
# P1 with incomplete end passages

Each complete passage enumerates a required family once in some
order. The observed domain can contain part of a passage on either
side. We bound the log error for arbitrary nonempty classes of marks.
The native numbers of possibilities have a common positive multiplier
per mark. There is no choice of sampling distribution or clock.
-/

set_option autoImplicit false
namespace R2D.PartI.PartialPassages
open Realization

variable {M : Type} {required left right : List M} {rows : List (List M)}

/-- Two end fragments. Subpermutation allows still more freedom than
a suffix on the left and a prefix on the right. -/
def observed (u : List M) (ds : List (List M)) (v : List M) := u ++ ds.flatten ++ v

theorem bounds (h : ∀ row ∈ rows, row.Perm required)
    (hl : left.Subperm required) (hr : right.Subperm required)
    (p : M → Bool) :
    rows.length * required.countP p ≤ (observed left rows right).countP p ∧
    (observed left rows right).countP p ≤ (rows.length + 2) * required.countP p := by
  have full : rows.flatten.countP p = rows.length * required.countP p := by
    simpa using NetMarks.class_count id required rows h p
  have side (xs : List M) (hxs : xs.Subperm required) :
      xs.countP p ≤ required.countP p := by
    obtain ⟨ys,perm,sub⟩ := hxs
    rw [← perm.countP_eq p, List.countP_eq_length_filter, List.countP_eq_length_filter]
    exact (sub.filter p).length_le
  have a := side left hl
  have b := side right hr
  simp only [observed, List.countP_append, full, Nat.add_mul]
  omega

private theorem interval {n a w : ℕ} (hn : 0 < n) (hw : 0 < w)
    (h : n * w ≤ a ∧ a ≤ (n+2) * w) :
    Real.log n ≤ Real.log a - Real.log w ∧
    Real.log a - Real.log w ≤ Real.log ((n : ℝ) + 2) := by
  have ha := (Nat.mul_pos hn hw).trans_le h.1
  have w0 : (0 : ℝ) < w := by exact_mod_cast hw
  have a0 : (0 : ℝ) < a := by exact_mod_cast ha
  have n0 : (0 : ℝ) < n := by exact_mod_cast hn
  rw [← Real.log_div a0.ne' w0.ne']
  exact ⟨Real.log_le_log n0 ((le_div_iff₀ w0).mpr (by exact_mod_cast h.1)),
    Real.log_le_log (div_pos a0 w0) ((div_le_iff₀ w0).mpr (by exact_mod_cast h.2))⟩

theorem ratio {n a b u v t : ℕ} (hn : 0 < n) (hu : 0 < u) (hv : 0 < v) (ht : 0 < t)
    (ha : n * u ≤ a ∧ a ≤ (n+2) * u) (hb : n * v ≤ b ∧ b ≤ (n+2) * v) :
    Proportional (Real.log ((b : ℝ) / a)) (Real.log (((t*v : ℕ) : ℝ) / (t*u : ℕ)))
      (Real.log (((n : ℝ)+2) / n)) := by
  have ia := interval hn hu ha
  have ib := interval hn hv hb
  have ap : (0 : ℝ) < a := Nat.cast_pos.mpr ((Nat.mul_pos hn hu).trans_le ha.1)
  have bp : (0 : ℝ) < b := Nat.cast_pos.mpr ((Nat.mul_pos hn hv).trans_le hb.1)
  have np : (0 : ℝ) < n := by exact_mod_cast hn
  rw [Proportional, Nat.cast_mul, Nat.cast_mul,
    mul_div_mul_left _ _ (Nat.cast_pos.mpr ht : (0 : ℝ) < t).ne',
    Real.log_div bp.ne' ap.ne',
    Real.log_div (Nat.cast_pos.mpr hv : (0 : ℝ) < v).ne'
      (Nat.cast_pos.mpr hu : (0 : ℝ) < u).ne',
    Real.log_div (by positivity) np.ne', abs_le]
  constructor <;> linarith

/-- Count classes may have unequal sizes. They must be nonempty.
n is the number of whole passages actually included in the window. -/
theorem approximate (h : ∀ row ∈ rows, row.Perm required)
    (hl : left.Subperm required) (hr : right.Subperm required)
    (hn : 0 < rows.length) {p q : M → Bool}
    (hp : 0 < required.countP p) (hq : 0 < required.countP q)
    {t : ℕ} (ht : 0 < t) :
    Proportional
      (Real.log (((observed left rows right).countP q : ℝ) / (observed left rows right).countP p))
      (Real.log (((t * required.countP q : ℕ) : ℝ) / (t * required.countP p : ℕ)))
      (Real.log (((rows.length : ℝ)+2) / rows.length)) :=
  ratio hn hp hq ht (bounds h hl hr p) (bounds h hl hr q)

theorem tolerance {n : ℕ} (hn : 0 < n) {ε : ℝ} (size : 2 ≤ ε * n) :
    Real.log (((n : ℝ)+2) / n) ≤ ε := by
  have p : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  apply (Real.log_le_sub_one_of_pos (by positivity : 0 < ((n : ℝ)+2) / n)).trans
  rw [sub_le_iff_le_add, div_le_iff₀ p]
  linarith

end R2D.PartI.PartialPassages
