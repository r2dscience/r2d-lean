import Profile
import R2D.Grid

/-!
Connect the finite grid certificates to the exact real cutoff in Figure 3A.
The predicate clears the positive rising-factor denominators. Because
exp 1 is positive, this is the relative-weight threshold 1 / exp 1.
-/
namespace R2D.Geometry.Bridge

open R2D.Geometry.Grid
open R2D.Geometry.Analytic

def RealSite (m : ℕ) (x y : ℤ) : Prop :=
  ((rising m x.natAbs * rising m y.natAbs : ℕ) : ℝ) ≤
    ((falling m x.natAbs * falling m y.natAbs : ℕ) : ℝ) * Real.exp 1

/-- The two rational endpoint tests agree on every signed pair, not just inside the box. -/
theorem exact_e_membership {m b count : ℕ} (cert : Certified m b count) (x y : ℤ) :
    (x,y) ∈ grid m b 271 ↔ RealSite m x y := by
  have lo := exact_grid (p := 271) (q := 100) cert (by decide) (by decide) (by decide) x y
  have hi := exact_grid (p := 272) (q := 100) cert (by decide) (by decide) (by decide) x y
  exact lo.trans (threshold_of_agreement _ _ (lo.symm.trans hi)).symm

/-- An explicit, duplicate-free enumeration of precisely the admitted pairs. -/
def SiteCount (m n : ℕ) : Prop :=
  ∃ L : List Site, L.Nodup ∧ L.length = n ∧ ∀ x y, (x,y) ∈ L ↔ RealSite m x y

theorem certified_count {m b n : ℕ} (cert : Certified m b n) : SiteCount m n :=
  ⟨grid m b 271, grid_nodup m b 271, cert.2.2, exact_e_membership cert⟩

theorem figure_three_a :
    SiteCount 2 9 ∧ SiteCount 32 101 ∧ SiteCount 128 405 :=
  ⟨certified_count four_places, certified_count sixty_four_places,
    certified_count two_hundred_fifty_six_places⟩

/-- Clear the denominator in the quotient of the k-th column by the central column.
Outside the finite support the falling product and the binomial numerator both vanish. -/
theorem choose_factors (m k : ℕ) :
    (2*m).choose (m+k) * rising m k = (2*m).choose m * falling m k := by
  induction k with
  | zero => simp [rising, falling]
  | succ k ih =>
    have step := Nat.choose_succ_right_eq (2*m) (m+k)
    rw [show 2*m-(m+k)=m-k by omega] at step
    rw [rising, falling, ← Nat.add_assoc, ← Nat.mul_assoc, ← Nat.mul_assoc,
        ← ih, Nat.mul_right_comm _ (rising m k), step]
    ac_rfl

theorem rising_pos (m k : ℕ) : 0 < rising m k := by
  induction k with
  | zero => exact Nat.zero_lt_one
  | succ k ih =>
    rw [rising]
    exact Nat.mul_pos ih (by omega)

noncomputable def relative (m k : ℕ) : ℝ :=
  ((2*m).choose (m+k) : ℝ) / ((2*m).choose m : ℝ)

theorem relative_eq (m k : ℕ) :
    relative m k = (falling m k : ℝ) / (rising m k : ℝ) := by
  have a : 0 < (2*m).choose m := Nat.choose_pos (by omega)
  have b := rising_pos m k
  unfold relative
  apply (div_eq_div_iff (by positivity) (by positivity)).mpr
  rw [mul_comm (falling m k : ℝ)]
  exact_mod_cast choose_factors m k

theorem weight_test (m : ℕ) (x y : ℤ) :
    RealSite m x y ↔ 1 / Real.exp 1 ≤ relative m x.natAbs * relative m y.natAbs := by
  have hx := rising_pos m x.natAbs
  have hy := rising_pos m y.natAbs
  rw [RealSite, relative_eq, relative_eq, div_mul_div_comm,
      div_le_div_iff₀ (Real.exp_pos _) (by positivity), one_mul]
  push_cast
  rfl

theorem exact_figure_rule {m b count : ℕ} (cert : Certified m b count) (x y : ℤ) :
    (x,y) ∈ grid m b 271 ↔ 1 / Real.exp 1 ≤ relative m x.natAbs * relative m y.natAbs :=
  (exact_e_membership cert x y).trans (weight_test m x y)

open Filter
open scoped Topology

/-- For any scaled signed sites approaching a point off the unit circle, the
very test used by the finite grid eventually gives the disk verdict. -/
theorem limiting_verdict (k l : ℕ → ℤ) (x y : ℝ)
    (hx : Tendsto (fun m => (k m : ℝ) / Real.sqrt m) atTop (𝓝 x))
    (hy : Tendsto (fun m => (l m : ℝ) / Real.sqrt m) atTop (𝓝 y))
    (off : x^2 + y^2 ≠ 1) :
    ∀ᶠ m in atTop, (RealSite m (k m) (l m) ↔ x^2 + y^2 ≤ 1) := by
  filter_upwards [R2D.Geometry.Profile.signed_eventually_disk k l x y hx hy off] with m hm
  exact (weight_test m (k m) (l m)).trans hm

end R2D.Geometry.Bridge
