import R2D207.Regions
import Mathlib.Data.Int.Interval
import Mathlib.Data.Nat.Sqrt
import Mathlib.Algebra.BigOperators.Ring.Finset

/-! # Exact grid counts of the attainable means -/
namespace R2D207.Grid
open Finset R2D207.Regions
set_option autoImplicit false

def axis (r : ℕ) : Finset ℤ := Icc (-(r : ℤ)) r
def square (r : ℕ) := axis r ×ˢ axis r
def disk (r : ℕ) := (square r).filter fun p => p.1.natAbs^2 + p.2.natAbs^2 ≤ r^2

theorem mem_axis {r : ℕ} {j : ℤ} : j ∈ axis r ↔ j.natAbs ≤ r := by
  rw [axis,mem_Icc]
  omega

theorem axis_count (r : ℕ) : (axis r).card = 2*r+1 := by
  rw [axis,Int.card_Icc]
  omega

theorem square_count (r : ℕ) : (square r).card = (2*r+1)^2 := by
  rw [square,card_product,axis_count,sq]

theorem row {r : ℕ} {j : ℤ} (hj : j ∈ axis r) :
    ((axis r).filter fun k => j.natAbs^2 + k.natAbs^2 ≤ r^2) =
      axis (Nat.sqrt (r^2 - j.natAbs^2)) := by
  have h := Nat.pow_le_pow_left (mem_axis.mp hj) 2
  have hs : Nat.sqrt (r^2 - j.natAbs^2) ≤ r := by
    have ht := Nat.sqrt_le_sqrt (Nat.sub_le (r^2) (j.natAbs^2))
    simpa only [sq, Nat.sqrt_eq] using ht
  ext k
  rw [mem_filter,mem_axis,mem_axis]
  constructor
  · exact fun ⟨_,h'⟩ => Nat.le_sqrt'.mpr (by omega)
  · intro hk
    have ht := Nat.le_sqrt'.mp hk
    exact ⟨hk.trans hs,by omega⟩

theorem disk_count (r : ℕ) :
    (disk r).card = ∑ j ∈ axis r, (2 * Nat.sqrt (r^2 - j.natAbs^2) + 1) := by
  rw [disk, square, card_filter, sum_product]
  apply sum_congr rfl
  intro j hj
  rw [← axis_count, ← row hj, card_filter]

noncomputable def attainedGrid (n r : ℕ) : Finset (ℤ × ℤ) := by
  classical
  exact (square r).filter fun p => Attained n ((p.1 : ℝ)/r) ((p.2 : ℝ)/r)

theorem scaled {r : ℕ} (hr : 0 < r) (j k : ℤ) :
    ((j:ℝ)/r)^2 + ((k:ℝ)/r)^2 ≤ 1 ↔ j.natAbs^2 + k.natAbs^2 ≤ r^2 := by
  rw [div_pow,div_pow,← add_div,div_le_iff₀ (by positivity),one_mul]
  have e : (j:ℤ)^2 + k^2 ≤ (r:ℤ)^2 ↔ j.natAbs^2 + k.natAbs^2 ≤ r^2 := by
    rw [← Int.natAbs_sq j,← Int.natAbs_sq k]
    norm_cast
  exact_mod_cast e

theorem odd_grid {n r : ℕ} (h0 : 0 < n) (hn : (-1:ℝ)^n = -1) (hr : 0 < r) :
    attainedGrid n r = disk r := by
  classical
  ext p
  simp only [attainedGrid,disk,mem_filter,odd_iff h0 hn,scaled hr]

theorem even_grid {n r : ℕ} (h0 : 0 < n) (hn : (-1:ℝ)^n = 1) (hr : 0 < r) :
    attainedGrid n r = square r := by
  classical
  have one (j : ℤ) (hj : j ∈ axis r) : ((j:ℝ)/r)^2 ≤ 1 := by
    have h := (scaled hr j 0).mpr (by simpa using Nat.pow_le_pow_left (mem_axis.mp hj) 2)
    simpa using h
  ext p
  rw [attainedGrid,mem_filter, even_iff h0 hn]
  exact and_iff_left_of_imp fun h =>
    ⟨one _ (mem_product.mp h).1, one _ (mem_product.mp h).2⟩

end R2D207.Grid
