/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-! Pointwise algebra of the two angular readings after clearing
    denominators. Derivatives enter as supplied values. -/
namespace R2D.Addendum237.Routes

/-- Inputs are the value, slope and second derivative of a flux y.
    Q is the logarithmic derivative of the weight and t stands for 2/r². -/
def angular (h dh Q t y dy ddy : Int) :=
  -(h*ddy) - (dh+h*Q)*dy + h*t*y

/-- B applied after the radial response y' + Q y, with Q' = 2c - t. -/
def radial (h Q t c y dy ddy : Int) :=
  -(h*(ddy+Q*dy+(2*c-t)*y))

theorem difference (h dh Q t c y dy ddy : Int) :
    angular h dh Q t y dy ddy - radial h Q t c y dy ddy =
    -(dh*dy) + 2*h*c*y := by
  simp only [angular,radial,Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,
             Int.mul_assoc,Int.mul_left_comm,Int.mul_comm]
  omega

def agrees (u v y dy : Int) : Prop := u*dy = v*y

theorem all_tests (u v : Int) :
    (∀ y dy, agrees u v y dy) ↔ u = 0 ∧ v = 0 := by
  constructor
  · intro h
    simpa [agrees] using And.intro (h 0 1) (h 1 0).symm
  · rintro ⟨rfl,rfl⟩
    simp [agrees]

theorem two_tests (u v y dy z dz : Int) (hy : agrees u v y dy)
    (hz : agrees u v z dz) (independent : dy*z ≠ dz*y) :
    u = 0 ∧ v = 0 := by
  unfold agrees at *
  have hu : u*(dy*z-dz*y) = 0 := by
    rw [Int.mul_sub, ← Int.mul_assoc, ← Int.mul_assoc u, hy, hz]
    have he : v*y*z = v*z*y := by ac_rfl
    omega
  have hv : v*(dy*z-dz*y) = 0 := by
    rw [Int.mul_sub, Int.mul_comm dy z, Int.mul_comm dz y, ← Int.mul_assoc,
        ← Int.mul_assoc v, ← hy, ← hz]
    have he : u*dz*dy = u*dy*dz := by ac_rfl
    omega
  exact ⟨(Int.mul_eq_zero.mp hu).resolve_right (by omega),
         (Int.mul_eq_zero.mp hv).resolve_right (by omega)⟩

theorem forced (h dh Q t c y dy ddy z dz ddz : Int)
    (hpos : 0 < h) (independent : dy*z ≠ dz*y)
    (first : angular h dh Q t y dy ddy = radial h Q t c y dy ddy)
    (second : angular h dh Q t z dz ddz = radial h Q t c z dz ddz) :
    dh = 0 ∧ c = 0 := by
  have f := difference h dh Q t c y dy ddy
  have g := difference h dh Q t c z dz ddz
  have H := two_tests dh (2*h*c) y dy z dz (by unfold agrees; omega)
    (by unfold agrees; omega) independent
  exact ⟨H.1,(Int.mul_eq_zero.mp H.2).resolve_left (by omega)⟩

theorem sufficient (h Q t y dy ddy : Int) :
    angular h 0 Q t y dy ddy = radial h Q t 0 y dy ddy := by
  have H := difference h 0 Q t 0 y dy ddy
  simp at H
  omega

theorem one_test_insufficient (y dy : Int) (h : y ≠ 0 ∨ dy ≠ 0) :
    ∃ u v, agrees u v y dy ∧ (u ≠ 0 ∨ v ≠ 0) :=
  ⟨y, dy, Int.mul_comm y dy, h⟩

/-- The coefficient of the first angular polynomial is the derivative
    of the relative second-shell factor, after removing the exponential. -/
theorem second_pair (x : Int) :
    2*(-1) + (2-x) = -x ∧ ((2-x = 0) ↔ x = 2) := by omega

end R2D.Addendum237.Routes
