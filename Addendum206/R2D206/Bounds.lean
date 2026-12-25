import R2D206.Multiplicity

/-! # Nested certificates using the count recurrence.
Only the final step uses the identification with pi. -/
namespace R2D206.Bounds
set_option autoImplicit false
noncomputable section
open Filter
open scoped Topology Real

def lower (P : ℕ → ℝ) (m : ℕ) := P m * (1 - 1 / (4 * (m:ℝ)))

def CountRule (P : ℕ → ℝ) : Prop :=
  P 1 = 4 ∧ ∀ m : ℕ, 0 < m →
    P (m+1) = P m * (1 - 1 / (2*(m : ℝ)+1)^2)

variable {P : ℕ → ℝ}

theorem binary_rule : CountRule Multiplicity.coefficient := by
  exact ⟨by norm_num [Multiplicity.coefficient, Multiplicity.peak], Multiplicity.ratio_step⟩

theorem lower_step (h : CountRule P) (m : ℕ) (hm : 0 < m) :
    lower P (m+1) - lower P m = P m / (4*(m:ℝ)*(2*m+1)^2) := by
  rw [lower, lower, h.2 m hm]
  push_cast
  field_simp
  ring

theorem nested (h : CountRule P) (m : ℕ) (hm : 0 < m) :
    3 ≤ lower P m ∧ lower P m ≤ P m ∧ P m ≤ 4 := by
  induction m, hm using Nat.le_induction with
  | base => norm_num [lower,h.1]
  | succ n hn ih =>
    have hn' : 0 < n := hn
    have hp : 0 < P n := by linarith [ih.1, ih.2.1]
    have hl : 3 ≤ lower P (n+1) := by
      have hh : 0 < lower P (n+1) - lower P n := by
        rw [lower_step h n hn']
        positivity
      linarith [ih.1]
    have hpn : 0 < P (n+1) := by
      rw [h.2 n hn']
      apply mul_pos hp
      have : 1 < (2*(n:ℝ)+1)^2 := by
        have hx : 0 < (n:ℝ) := by exact_mod_cast hn'
        nlinarith
      exact sub_pos.mpr ((div_lt_one (by positivity)).mpr this)
    refine ⟨hl, ?_, ?_⟩
    · unfold lower
      exact mul_le_of_le_one_right hpn.le (sub_le_self _ (by positivity))
    · rw [h.2 n hn']
      exact (mul_le_of_le_one_right hp.le (sub_le_self _ (by positivity))).trans ih.2.2

theorem steps (h : CountRule P) (m : ℕ) (hm : 0 < m) :
    lower P m < lower P (m+1) ∧ P (m+1) < P m := by
  obtain ⟨h1,h2,_⟩ := nested h m hm
  have hp : 0 < P m := by linarith
  constructor
  · apply sub_pos.mp
    rw [lower_step h m hm]
    positivity
  · rw [h.2 m hm]
    exact mul_lt_of_lt_one_right hp (sub_lt_self _ (by positivity))

theorem width (h : CountRule P) (m : ℕ) (hm : 0 < m) :
    P m - lower P m = P m / (4*m) ∧ P m - lower P m ≤ 1 / (m : ℝ) := by
  have hw : P m - lower P m = P m / (4*m) := by unfold lower; ring
  refine ⟨hw, ?_⟩
  rw [hw,div_le_div_iff₀ (by positivity) (by positivity), one_mul]
  exact mul_le_mul_of_nonneg_right (nested h m hm).2.2 (by positivity)

/-- Existence from nested comparisons, independent of geometric identification. -/
theorem count_limit (h : CountRule P) :
    ∃ L : ℝ, Tendsto P atTop (𝓝 L) ∧ ∀ m : ℕ, 0 < m → lower P m ≤ L ∧ L ≤ P m := by
  let S := P '' Set.Ici 1
  have hb : BddBelow S := by
    refine ⟨3, ?_⟩
    rintro y ⟨m, hm, rfl⟩
    have hh := nested h m hm
    exact hh.1.trans hh.2.1
  have inc {m n : ℕ} (hm : 0 < m) (hmn : m ≤ n) :
      lower P m ≤ lower P n ∧ P n ≤ P m := by
    induction n, hmn using Nat.le_induction with
    | base => exact ⟨le_rfl,le_rfl⟩
    | succ n hn ih =>
      obtain ⟨a,b⟩ := steps h n (hm.trans_le hn)
      exact ⟨ih.1.trans a.le, b.le.trans ih.2⟩
  have bounds (m : ℕ) (hm : 0 < m) : lower P m ≤ sInf S ∧ sInf S ≤ P m := by
    refine ⟨le_csInf ⟨P 1, 1, Set.mem_Ici.mpr le_rfl, rfl⟩ ?_, csInf_le hb ⟨m, hm, rfl⟩⟩
    rintro _ ⟨n, hn, rfl⟩
    rcases le_total m n with a|a
    · exact (inc hm a).1.trans (nested h n hn).2.1
    · exact (nested h m hm).2.1.trans (inc hn a).2
  refine ⟨sInf S, ?_, bounds⟩
  have top := tendsto_one_div_atTop_nhds_zero_nat.const_add (sInf S)
  rw [add_zero] at top
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds top ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun m hm => (bounds m hm).2
  · filter_upwards [eventually_gt_atTop 0] with m hm
    change P m ≤ sInf S + 1 / (m:ℝ)
    linarith [(bounds m hm).1,(width h m hm).2]

/-- The widths shrink to zero using the recurrence alone. -/
theorem shrinking (h : CountRule P) :
    Tendsto (fun m => P m - lower P m) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds
    tendsto_one_div_atTop_nhds_zero_nat ?_ ?_
  · exact (eventually_gt_atTop 0).mono fun m hm => sub_nonneg.mpr (nested h m hm).2.1
  · exact (eventually_gt_atTop 0).mono fun m hm => (width h m hm).2

/-- Both count sequences converge, and every common enclosed value
equals their limit. No named constant is required for uniqueness. -/
theorem common_number (h : CountRule P) :
    ∃ L : ℝ, Tendsto P atTop (𝓝 L) ∧ Tendsto (lower P) atTop (𝓝 L) ∧
      ∀ x : ℝ, (∀ m : ℕ, 0 < m → lower P m ≤ x ∧ x ≤ P m) ↔ x = L := by
  obtain ⟨L,hL,he⟩ := count_limit h
  have hl : Tendsto (lower P) atTop (𝓝 L) := by
    simpa using hL.sub (shrinking h)
  refine ⟨L,hL,hl,fun x => ⟨fun hx => ?_,fun hx => hx.symm ▸ he⟩⟩
  have htx : Tendsto (fun _ : ℕ => x) atTop (𝓝 L) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le' hl hL
      ((eventually_gt_atTop 0).mono fun m hm => (hx m hm).1)
      ((eventually_gt_atTop 0).mono fun m hm => (hx m hm).2)
  exact tendsto_nhds_unique tendsto_const_nhds htx

theorem pi_bounds (m : ℕ) (hm : 0 < m) :
    lower Multiplicity.coefficient m ≤ π ∧ π ≤ Multiplicity.coefficient m := by
  obtain ⟨L, hL, hb⟩ := count_limit binary_rule
  rw [← tendsto_nhds_unique hL Multiplicity.coefficient_limit]
  exact hb m hm

end
end R2D206.Bounds
