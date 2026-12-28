/-
R²D · Addendum 219 · What Does the Magic Angle Count?
Copyright (c) 2026 Josh E. Baker. All rights reserved.
-/
import R2D219.Cyclic

namespace R2D219.Contrast

open R2D219.Cyclic

/-- For a nonzero total K, this is K times the axial contrast 1 − 3p,
    where p is the fraction k/K. Integer differences retain either sign. -/
def scaled (v : Profile) (k : Nat) : Int := (K v : Int) - 3 * k

def sumSquares (v : Profile) : Int :=
  (scaled v v.a)^2 + (scaled v v.b)^2 + (scaled v v.c)^2

/-- Cancellation across the three readings holds for every assignment. -/
theorem sum_zero (v : Profile) :
    scaled v v.a + scaled v v.b + scaled v v.c = 0 := by
  unfold scaled K
  omega

private theorem sq (z : Int) : z ^ 2 = z * z := by
  rw [Int.pow_succ, Int.pow_succ, Int.pow_zero, Int.one_mul]

private theorem expand_square (x y : Int) :
    (x - 3*y)^2 = x^2 - 6*(x*y) + 9*y^2 := by
  simp only [sq, Int.sub_mul, Int.mul_sub]
  rw [Int.mul_left_comm x 3 y, Int.mul_assoc 3 y x, Int.mul_comm y x,
    Int.mul_assoc 3 y (3*y), Int.mul_left_comm y 3 y]
  omega

private theorem square_rule (k x y z : Int) (h : k = x+y+z) :
    (k - 3*x)^2 + (k - 3*y)^2 + (k - 3*z)^2 =
      3 * (3 * (x^2 + y^2 + z^2) - k^2) := by
  have hk : k*x + k*y + k*z = k^2 := by
    rw [← Int.mul_add, ← Int.mul_add, ← h, sq]
  rw [expand_square, expand_square, expand_square]
  omega

/-- For K > 0, divide by 3K² to get the mean-square identity
    (D₁²+D₂²+D₃²)/3 = 3∑pᵢ² − 1. -/
theorem squared_sum (v : Profile) :
    sumSquares v = 3 * (3 * (Q v : Int) - ((K v ^ 2 : Nat) : Int)) := by
  simp only [sumSquares, scaled, Q, Int.natCast_add, Int.natCast_pow]
  apply square_rule
  simp only [K, Int.natCast_add]

theorem squared_sum_zero_iff (v : Profile) :
    sumSquares v = 0 ↔ v.a = v.b ∧ v.b = v.c := by
  rw [squared_sum, ← upper_equality]
  omega

theorem all_zero_iff (v : Profile) :
    (scaled v v.a = 0 ∧ scaled v v.b = 0 ∧ scaled v v.c = 0) ↔
      v.a = v.b ∧ v.b = v.c := by
  unfold scaled K
  omega

theorem third_axis_zero_iff (v : Profile) :
    scaled v v.c = 0 ↔ v.a + v.b = 2 * v.c := by
  unfold scaled K
  omega

/-- Both readings have K = 3 and the third-axis contrast zero.
    Their respective mean squares are 0 and 18/(3·3²) = 2/3. -/
theorem same_axis_different_squares :
    let u : Profile := ⟨1,1,1⟩
    let v : Profile := ⟨2,0,1⟩
    K u = 3 ∧ K v = 3 ∧ scaled u u.c = 0 ∧ scaled v v.c = 0 ∧
    sumSquares u = 0 ∧ sumSquares v = 18 := by decide

/-- Unordered pairs of distinct entries in a single class. -/
def pairs (n : Nat) : Nat := n * (n-1) / 2

/-- Addendum 106, §5. Five positive and one negative peer give ten like
    and five unlike pairs. The centered count vanishes after scaling by 4. -/
theorem six_peers :
    let pos : Nat := 5
    let neg : Nat := 1
    let L := pos + neg
    let like := pairs pos + pairs neg
    let unlike := pos * neg
    L = 6 ∧ like = 10 ∧ unlike = 5 ∧
    6 * ((like : Int) - (unlike : Int)) = (L : Int) * ((L : Int) - 1) ∧
    3 * (pos - neg)^2 = L * (L + 2) := by decide

end R2D219.Contrast
