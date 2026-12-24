import R2D195.Charts
import R2D195.Lifting
import R2D195.Roots
import R2D195.Comparison

/-!
# Multiplicity of continuous extensions

We do not assume an ordering, equivariance, a winding for the rule or a choice
of a single branch. The output transition l is independent of the input k.
-/
namespace R2D195

/-- The change of the *total* mark on the equator comes from the entire
unordered collection. Periods of the two charts force the degree equation. -/
theorem degree_from_collection {k l : ℤ} {r : ℕ} (rule : Carries k l r) :
    ∃ m : ℤ, k*m = (r:ℤ)*l := by
  obtain ⟨A, B, gl⟩ := rule
  obtain ⟨a, ca, ha⟩ := lift_total _ (total_continuous A)
  obtain ⟨b, cb, hb⟩ := lift_total _ (total_continuous B)
  obtain ⟨pa, _, za⟩ := chart_periods A a ha
  obtain ⟨pb, qb, zb⟩ := chart_periods B b hb
  apply degree_obstruction k ((r:ℤ)*l) a b ca cb pa pb qb za zb
  intro d
  have h := gl d 0
  rw [zero_add] at h
  have hs : (((((r:ℤ)*l : ℤ) : ℝ)*d : ℝ) : Phase) =
      r • (((l:ℝ)*d : ℝ) : Phase) := by
    rw [← AddCircle.coe_nsmul, nsmul_eq_mul, Int.cast_mul, Int.cast_natCast, mul_assoc]
  rw [equal_turns, AddCircle.coe_sub, hb, ha, h, sum_translate, A.size, hs, add_sub_cancel_left]

/-- Both directions for any two signed transition integers, including zero. -/
theorem carries_iff (k l : ℤ) (r : ℕ) (hr : 0 < r) :
    Carries k l r ↔ k ∣ (r:ℤ)*l := by
  constructor
  · intro h
    obtain ⟨m, e⟩ := degree_from_collection h
    exact ⟨m, e.symm⟩
  · rintro ⟨m, e⟩
    obtain ⟨f, cf, p, g⟩ := regular_collection k l m r hr e.symm
    exact ⟨fromTuple f cf p, fromTuple f cf p, g⟩

/-- At equal transitions even a single mark can be carried for any k. -/
theorem same_target (k : ℤ) (r : ℕ) (hr : 0 < r) : Carries k k r :=
  (carries_iff k k r hr).mpr (dvd_mul_left k _)

/-- In the exact-reference comparison the target has a single turn. -/
theorem exact_iff (k : ℤ) (r : ℕ) (hr : 0 < r) :
    Carries k 1 r ↔ k.natAbs ∣ r := by
  rw [carries_iff k 1 r hr, mul_one, ← Int.natAbs_dvd_natAbs, Int.natAbs_natCast]

theorem no_fixed_finite_choice (r : ℕ) (hr : 0 < r) : ¬ Carries 0 1 r := by
  rw [exact_iff 0 r hr]
  simpa using hr.ne'

/-- The least positive size is the absolute winding. -/
theorem least_extension (k : ℤ) (hk : k ≠ 0) :
    IsLeast {r : ℕ | 0 < r ∧ Carries k 1 r} k.natAbs := by
  have pos := Int.natAbs_pos.mpr hk
  refine ⟨⟨pos, (exact_iff k _ pos).mpr (dvd_refl _)⟩, ?_⟩
  intro r hr
  exact Nat.le_of_dvd hr.1 ((exact_iff k r hr.1).mp hr.2)

theorem two_sizes (k : ℤ) (r s : ℕ) (hr : 0 < r) (hs : 0 < s) :
    (Carries k 1 r ∧ Carries k 1 s) ↔ k.natAbs ∣ Nat.gcd r s := by
  rw [exact_iff k r hr, exact_iff k s hs]
  exact ⟨fun h => Nat.dvd_gcd h.1 h.2, fun h =>
    ⟨dvd_trans h (Nat.gcd_dvd_left _ _), dvd_trans h (Nat.gcd_dvd_right _ _)⟩⟩

theorem coprime_sizes (k : ℤ) (r s : ℕ) (hr : 0 < r) (hs : 0 < s)
    (h : Nat.Coprime r s) :
    (Carries k 1 r ∧ Carries k 1 s) ↔ k = 1 ∨ k = -1 := by
  rw [two_sizes k r s hr hs, h.gcd_eq_one, Nat.dvd_one, Int.natAbs_eq_iff, Nat.cast_one]

theorem consecutive_sizes {k : ℤ} {r : ℕ} (h : Carries k 1 r) (h' : Carries k 1 (r+1)) :
    k = 1 ∨ k = -1 := by
  obtain ⟨m, hm⟩ := degree_from_collection h
  obtain ⟨n, hn⟩ := degree_from_collection h'
  rw [mul_one] at hm
  rw [mul_one, Nat.cast_add, Nat.cast_one] at hn
  exact consecutive_windings hm hn

/-- No number of further doublings removes a two-turn ambiguity. -/
theorem two_turn_doublings (n : ℕ) : Carries 2 1 (2^(n+1)) := by
  rw [exact_iff 2 _ (by positivity), pow_succ]
  exact dvd_mul_left 2 _

end R2D195
