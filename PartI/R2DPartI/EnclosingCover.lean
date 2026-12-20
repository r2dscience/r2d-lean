import R2DPartI.Realization
import R2DPartI.Readings

/-!
# Occupancy from a balanced cover of admitted extensions

R indexes alternative configurations of simultaneous occupied positions.
X and Y are independently specified finite sets of admitted extensions at
two classes. Each configuration expresses a subset in each class. Positions
that may repeat a type must be distinguished in the extension sets first.

T is the cardinality of the admitted set. An extension can belong to many
configurations. Its incidence count therefore need not be one. No frequency
of choosing configurations occurs in this argument. The enclosure supplies
the possible sets, the expression relation and the productive restriction.
Row invariance and incidence balance are distinct hypotheses.
-/

set_option autoImplicit false
noncomputable section
namespace R2D.PartI.EnclosingCover
open Realization Finset

variable {R X Y : Type} [Fintype R] [Fintype X] [Fintype Y]

/-- Occupied count in one configuration. -/
def occupied (f : R → X → Bool) (r : R) : ℕ := ∑ x, if f r x then 1 else 0

/-- Number of configurations expressing an individual extension. -/
def incidence (f : R → X → Bool) (x : X) : ℕ := ∑ r, if f r x then 1 else 0

def mean (f : R → X → Bool) : ℝ :=
  ((∑ x, incidence f x : ℕ) : ℝ) / Fintype.card X

def Stable (f : R → X → Bool) : Prop := ∀ r s, occupied f r = occupied f s

def Regular (f : R → X → Bool) (n : ℕ) : Prop := ∀ x, incidence f x = n

variable {f : R → X → Bool} {g : R → Y → Bool} {n : ℕ}

theorem double_count (hf : Stable f) (r : R) :
    ∑ x, incidence f x = Fintype.card R * occupied f r := by
  unfold incidence
  rw [sum_comm]
  change ∑ s, occupied f s = _
  simp [fun s => hf s r]

theorem regular_total (h : Regular f n) :
    ∑ x, incidence f x = Fintype.card X * n := by
  simp [show ∀ x, incidence f x = n from h]

variable [Nonempty X] [Nonempty Y]

theorem regular_mean (h : Regular f n) : mean f = n := by
  have x : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  rw [mean, regular_total h, Nat.cast_mul, mul_comm, mul_div_cancel_right₀ _ x.ne']

theorem positive (hf : Stable f) (h : Regular f n) (hn : 0 < n) (r : R) :
    0 < occupied f r := by
  have pos := Nat.mul_pos (Fintype.card_pos (α := X)) hn
  rw [← regular_total h, double_count hf r] at pos
  exact Nat.pos_of_mul_pos_left pos

/-- Equal mean incidence is the exact condition for the ratio, even if
extensions of one class have different incidence counts. -/
theorem ratio_iff (hf : Stable f) (hg : Stable g) (r : R) (pos : 0 < occupied f r) :
    (occupied g r : ℝ) / occupied f r = (Fintype.card Y : ℝ) / Fintype.card X ↔
    mean g = mean f := by
  have a : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have b : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have z : (0 : ℝ) < Fintype.card R := Nat.cast_pos.mpr
    (Fintype.card_pos_iff.mpr ⟨r⟩)
  rw [div_eq_div_iff (Nat.cast_pos.mpr pos).ne' a.ne', mean, mean,
    double_count hf r, double_count hg r, Nat.cast_mul, Nat.cast_mul,
    div_eq_div_iff b.ne' a.ne', mul_assoc, mul_assoc,
    mul_comm (Fintype.card Y : ℝ)]
  exact ⟨congrArg (fun t => (Fintype.card R : ℝ) * t), mul_left_cancel₀ z.ne'⟩

theorem ratio (hf : Stable f) (hg : Stable g) (fi : Regular f n) (gi : Regular g n)
    (hn : 0 < n) (r : R) :
    (occupied g r : ℝ) / occupied f r = (Fintype.card Y : ℝ) / Fintype.card X :=
  (ratio_iff hf hg r (positive hf fi hn r)).mpr ((regular_mean gi).trans (regular_mean fi).symm)

/-- W counts native alternatives, Θ unrestricted extensions, ν realized
occurrences. q is the fraction admitted by an independently specified
restriction. Its calibration must be supplied without using occupancy. -/
structure Data (X : Type) [Fintype X] where
  W : ℕ
  Θ : ℕ
  ν : ℕ
  q : ℝ
  native : 0 < W
  possible : 0 < Θ
  actual : 0 < ν
  live : 0 < q
  bounded : q ≤ 1
  calibration : (Fintype.card X : ℝ) = Θ * q

variable (i : Data X) (k : Data Y)

def bias := asymmetry (Readings.deltaP (Readings.K i.W i.Θ) (Readings.K k.W k.Θ))
  (Real.log i.q - Real.log k.q)

omit [Nonempty X] [Nonempty Y] in
theorem calibrated (p1 : (k.ν : ℝ) / i.ν = (k.W : ℝ) / i.W) :
    Real.log ((Fintype.card Y : ℝ) / Fintype.card X) =
      Real.log ((k.ν : ℝ) / i.ν) + bias i k := by
  have wi : (0 : ℝ) < i.W := Nat.cast_pos.mpr i.native
  have wk : (0 : ℝ) < k.W := Nat.cast_pos.mpr k.native
  have ti : (0 : ℝ) < i.Θ := Nat.cast_pos.mpr i.possible
  have tk : (0 : ℝ) < k.Θ := Nat.cast_pos.mpr k.possible
  have h := Readings.directional_identity wi wk ti tk
  rw [Readings.entropy, Readings.entropy, Real.log_div tk.ne' ti.ne'] at h
  rw [k.calibration, i.calibration, Real.log_div (mul_pos tk k.live).ne' (mul_pos ti i.live).ne',
    Real.log_mul tk.ne' k.live.ne', Real.log_mul ti.ne' i.live.ne',
    p1, Real.log_div wk.ne' wi.ne', bias, asymmetry]
  linarith

theorem p2_iff (hf : Stable f) (hg : Stable g) (r : R)
    (pf : 0 < occupied f r) (pg : 0 < occupied g r)
    (p1 : (k.ν : ℝ) / i.ν = (k.W : ℝ) / i.W) :
    BiasedOccupancy (Real.log ((occupied g r : ℝ) / occupied f r))
      (Real.log ((k.ν : ℝ) / i.ν)) (bias i k) ↔ mean g = mean f := by
  rw [BiasedOccupancy, ← calibrated i k p1, ← ratio_iff hf hg r pf]
  have ti : (0 : ℝ) < Fintype.card X := Nat.cast_pos.mpr Fintype.card_pos
  have tk : (0 : ℝ) < Fintype.card Y := Nat.cast_pos.mpr Fintype.card_pos
  have x : (0 : ℝ) < occupied f r := Nat.cast_pos.mpr pf
  have y : (0 : ℝ) < occupied g r := Nat.cast_pos.mpr pg
  exact Real.log_injOn_pos.eq_iff (div_pos y x) (div_pos tk ti)

/-- P2 for whichever simultaneous configuration is chosen. -/
theorem from_regular (hf : Stable f) (hg : Stable g) (fi : Regular f n) (gi : Regular g n)
    (hn : 0 < n) (p1 : (k.ν : ℝ) / i.ν = (k.W : ℝ) / i.W) (r : R) :
    BiasedOccupancy (Real.log ((occupied g r : ℝ) / occupied f r))
      (Real.log ((k.ν : ℝ) / i.ν)) (bias i k) := by
  rw [BiasedOccupancy, ratio hf hg fi gi hn r, calibrated i k p1]

/-- Two configurations, each selecting one of the two X extensions
and both Y extensions. Every extension occurs somewhere. -/
theorem mere_coverage :
    let a := fun r x : Bool => r == x
    let b := fun _ _ : Bool => true
    Stable a ∧ Stable b ∧ (∀ x, 0 < incidence a x) ∧ (∀ y, 0 < incidence b y) ∧
      (∀ r, occupied a r = 1 ∧ occupied b r = 2) ∧ mean a ≠ mean b := by
  dsimp only
  have h : Regular (fun r x : Bool => r == x) 1 := by unfold Regular; decide +kernel
  have j : Regular (fun _ _ : Bool => true) 2 := by unfold Regular; decide +kernel
  rw [regular_mean h, regular_mean j]
  norm_num [Stable, occupied, incidence, Fintype.sum_bool, Bool.forall_bool]

/-- Every extension has degree one here, but the two occupied counts
exchange values across configurations. The family has three sites in
each row and each class is always present. -/
theorem incidence_alone :
    let a := fun r : Bool => fun x : Fin 3 => r == decide (x = 0)
    let b := fun r : Bool => fun x : Fin 3 => !r == decide (x = 0)
    Regular a 1 ∧ Regular b 1 ∧
      occupied a true = 1 ∧ occupied b true = 2 ∧
      occupied a false = 2 ∧ occupied b false = 1 := by
  unfold Regular
  decide +kernel

/-- Equal means can hold with positive unequal individual incidences.
Two configurations express the first extension, one expresses the second. -/
theorem unequal_degrees :
    let a := fun r : Fin 3 => fun x : Bool => x == decide (r = 0)
    let b := fun r : Fin 3 => fun x : Bool => !x == decide (r = 1)
    Stable a ∧ Stable b ∧ incidence a false = 2 ∧ incidence a true = 1 ∧
      incidence b false = 1 ∧ incidence b true = 2 ∧ mean a = mean b := by
  dsimp only
  have sums : ∀ (a b : Fin 3 → Bool → Bool), Stable a → Stable b →
      occupied a 0 = occupied b 0 → mean a = mean b := by
    intro a b ha hb same
    rw [mean, mean, double_count ha 0, double_count hb 0, same]
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, sums _ _ ?_ ?_ ?_⟩
  all_goals first | (unfold Stable; decide +kernel) | decide +kernel

end R2D.PartI.EnclosingCover
