import R2D189.Probes
import Mathlib.Analysis.Normed.Lp.lpSpace

/-!
# A common sequence space for all finite readings of a fixed boundary

The level index is shifted by one. With N equally counted atoms there are N^(n+2)
coordinates at level n + 1, each with weight 1 / ((n+1) N^(n+2)).
Passing from a weighted sequence space to the ordinary ℓᵖ space puts the p-th
root of the weight into each coordinate. No individual entropy is used to
construct a coordinate.
-/

noncomputable section
namespace R2D189.Probes

open scoped ENNReal
open Finset

abbrev Coord (Ω : Type) := Σ n : ℕ, Ω × (Fin (n+1) → Ω)

variable {Ω A B : Type} [Fintype Ω]

def weight (Ω : Type) [Fintype Ω] (n : ℕ) : ℝ :=
  ((Fintype.card Ω : ℝ) ^ (n+1))⁻¹ * (n + 1 : ℝ)⁻¹ * (Fintype.card Ω : ℝ)⁻¹

theorem weight_nonneg (Ω : Type) [Fintype Ω] (n : ℕ) : 0 ≤ weight Ω n := by
  unfold weight
  positivity

def raw (X : Ω → A) (i : Coord Ω) := probe X i.2.1 i.2.2

def scaled (q : ℝ) (f : Coord Ω → ℝ) (i : Coord Ω) :=
  f i * (weight Ω i.1) ^ q⁻¹

theorem scaled_power (f : Coord Ω → ℝ) {q : ℝ} (hq : 1 ≤ q) (i : Coord Ω) :
    ‖scaled q f i‖ ^ q = |f i| ^ q * weight Ω i.1 := by
  have h := weight_nonneg Ω i.1
  rw [scaled, Real.norm_eq_abs, abs_mul, abs_of_nonneg (Real.rpow_nonneg h _),
    Real.mul_rpow (abs_nonneg _) (Real.rpow_nonneg h _),
    Real.rpow_inv_rpow h (lt_of_lt_of_le zero_lt_one hq).ne']

/-- Regroup the countable set of coordinates by their finite levels. -/
theorem scaled_sum (f : Coord Ω → ℝ) {q H : ℝ} (hq : 1 ≤ q)
    (h : HasSum (fun n : ℕ => (∑ a, ((∑ v : Fin (n+1) → Ω, |f ⟨n,a,v⟩| ^ q) /
      (Fintype.card Ω : ℝ) ^ (n+1)) / (n + 1 : ℝ)) / Fintype.card Ω) H) :
    HasSum (fun i => ‖scaled q f i‖ ^ q) H := by
  let g n := (∑ a, ((∑ v : Fin (n+1) → Ω, |f ⟨n,a,v⟩| ^ q) /
      (Fintype.card Ω : ℝ) ^ (n+1)) / (n + 1 : ℝ)) / Fintype.card Ω
  have e (n : ℕ) :
      HasSum (fun av : Ω × (Fin (n+1) → Ω) => ‖scaled q f ⟨n,av⟩‖ ^ q) (g n) := by
    have k := hasSum_fintype (fun av : Ω × (Fin (n+1) → Ω) => ‖scaled q f ⟨n,av⟩‖ ^ q)
    rw [Fintype.sum_prod_type] at k
    simp only [scaled_power f hq, weight, ← Finset.sum_mul, ← mul_assoc] at k
    simpa only [g, scaled_power f hq, weight, div_eq_mul_inv, ← Finset.sum_mul, ← mul_assoc]
      using k
  refine HasSum.sigma_of_hasSum h e ?_
  refine (summable_sigma_of_nonneg (fun i => Real.rpow_nonneg (norm_nonneg _) q)).mpr
    ⟨fun n => (e n).summable, ?_⟩
  simpa only [fun n => (e n).tsum_eq] using (show Summable g from h.summable)

/-- Each partition gives an actual element of a common ℓᵖ space. The hypothesis excludes infinity. -/
def point (X : Ω → A) (p : ℝ≥0∞) (hp : 1 ≤ p.toReal) :
    lp (fun _ : Coord Ω => ℝ) p :=
  ⟨scaled p.toReal (raw X), memℓp_gen (scaled_sum (raw X) hp (radial_power X hp)).summable⟩

variable [Nonempty Ω]

theorem point_radius (X : Ω → A) (p : ℝ≥0∞) (hp : 1 ≤ p.toReal) :
    ‖point X p hp‖ ^ p.toReal = R2D189.entropy X := by
  rw [lp.norm_rpow_eq_tsum (lt_of_lt_of_le zero_lt_one hp), ← entropy_eq_count]
  exact (scaled_sum (raw X) hp (radial_power X hp)).tsum_eq

theorem point_gap {X : Ω → A} {Y : Ω → B} (h : Refines X Y)
    (p : ℝ≥0∞) (hp : 1 ≤ p.toReal) :
    ‖point X p hp - point Y p hp‖ ^ p.toReal = R2D189.entropy X - R2D189.entropy Y := by
  have e : ⇑(point X p hp - point Y p hp) = scaled p.toReal (raw X - raw Y) := by
    funext i
    change raw X i * (weight Ω i.1) ^ p.toReal⁻¹ - raw Y i * (weight Ω i.1) ^ p.toReal⁻¹ =
      (raw X i - raw Y i) * (weight Ω i.1) ^ p.toReal⁻¹
    rw [sub_mul]
  rw [lp.norm_rpow_eq_tsum (lt_of_lt_of_le zero_lt_one hp), e, ← entropy_eq_count,
    ← entropy_eq_count Y]
  exact (scaled_sum (raw X - raw Y) hp (nested_power h hp)).tsum_eq

theorem squared_radius (X : Ω → A) :
    ‖point X 2 (by norm_num)‖ ^ 2 = R2D189.entropy X := by
  simpa using point_radius X 2 (by norm_num)

theorem squared_gap {X : Ω → A} {Y : Ω → B} (h : Refines X Y) :
    dist (point X 2 (by norm_num)) (point Y 2 (by norm_num)) ^ 2 =
      R2D189.entropy X - R2D189.entropy Y := by
  rw [dist_eq_norm]
  simpa using point_gap h 2 (by norm_num)

end R2D189.Probes
