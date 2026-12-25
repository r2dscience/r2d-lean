import R2D207.Triangles
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Data.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-!
# The three-ray reading of a complete triple

Area is the absolute determinant of two edge vectors divided by two.
The calculation first applies to arbitrary nonnegative radii. Its value on
the binary triples is the score used in the moment and recovery theorems.
-/

namespace R2D207.Rays

set_option autoImplicit false
noncomputable section
open scoped Real InnerProductSpace

abbrev Point := EuclideanSpace ℝ (Fin 2)

def first (x : ℝ) : Point := !₂[x, 0]
def second (y : ℝ) : Point := !₂[-y/2, Real.sqrt 3*y/2]
def third (z : ℝ) : Point := !₂[-z/2, -Real.sqrt 3*z/2]

def columns (u v : Point) : Matrix (Fin 2) (Fin 2) ℝ :=
  !![u 0, v 0; u 1, v 1]

def triangle (a b c : Point) : ℝ := |(columns (b-a) (c-a)).det| / 2

theorem inner_coordinates (u v : Point) :
    ⟪u,v⟫_ℝ = u 0*v 0 + u 1*v 1 := by
  simp [PiLp.inner_apply, Fin.sum_univ_two, mul_comm]

theorem radii_squared (x y z : ℝ) :
    ‖first x‖^2 = x^2 ∧ ‖second y‖^2 = y^2 ∧ ‖third z‖^2 = z^2 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp only [← real_inner_self_eq_norm_sq, inner_coordinates]
  simp [first, second, third, sq]
  constructor
  · linear_combination y^2/4 * h
  · linear_combination z^2/4 * h

theorem radii {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    ‖first x‖ = x ∧ ‖second y‖ = y ∧ ‖third z‖ = z := by
  obtain ⟨h1,h2,h3⟩ := radii_squared x y z
  exact ⟨(sq_eq_sq₀ (norm_nonneg _) hx).mp h1, (sq_eq_sq₀ (norm_nonneg _) hy).mp h2,
    (sq_eq_sq₀ (norm_nonneg _) hz).mp h3⟩

theorem scalar_products (x y z : ℝ) :
    ⟪first x,second y⟫_ℝ = -(x*y)/2 ∧
    ⟪second y,third z⟫_ℝ = -(y*z)/2 ∧
    ⟪third z,first x⟫_ℝ = -(z*x)/2 := by
  have h : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  simp [inner_coordinates, first, second, third]
  refine ⟨?_,?_,?_⟩
  · ring
  · linear_combination -(y*z)/4 * h
  · ring

theorem third_turn (x y z : ℝ) :
    ⟪first x,second y⟫_ℝ = x*y*Real.cos (2*π/3) ∧
    ⟪second y,third z⟫_ℝ = y*z*Real.cos (2*π/3) ∧
    ⟪third z,first x⟫_ℝ = z*x*Real.cos (2*π/3) := by
  obtain ⟨h1,h2,h3⟩ := scalar_products x y z
  rw [show 2*π/3 = π - π/3 by ring, Real.cos_pi_sub, Real.cos_pi_div_three, h1, h2, h3]
  exact ⟨by ring, by ring, by ring⟩

theorem oriented_determinant (x y z : ℝ) :
    (columns (second y-first x) (third z-first x)).det =
      Real.sqrt 3 / 2 * (x*y+y*z+z*x) := by
  simp [Matrix.det_fin_two, columns, first, second, third]
  ring

theorem triangle_formula {x y z : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) (hz : 0 ≤ z) :
    triangle (first x) (second y) (third z) = Real.sqrt 3 / 4 * (x*y+y*z+z*x) := by
  rw [triangle, oriented_determinant, abs_of_nonneg (by positivity)]
  ring

open R2D207.Triangles

theorem binary_triangle (u : Triple) :
    triangle (first (radius u.1)) (second (radius u.2.1)) (third (radius u.2.2)) =
      area u := by
  rw [triangle_formula (by positivity) (by positivity) (by positivity), area, C]
  push_cast
  rfl

theorem rescaled_triangle (u : Triple) {L : ℝ} (hL : 0 ≤ L) :
    triangle (first (L*radius u.1)) (second (L*radius u.2.1)) (third (L*radius u.2.2)) =
      L^2 * area u := by
  rw [triangle_formula (by positivity) (by positivity) (by positivity), area, C]
  push_cast
  ring

end
end R2D207.Rays
