/-
R²D • Registered projections and the resolution of depth
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
The domain is the support in half-contrasts of a balanced four-answer
comparison. All statements are exact integer facts. A tilted view keeps x
and the numerator a y + b z. Its second entry has to be divided by the
calibrated length of (a,b) to use orthonormal units. No interpretation of a
count as a physical position follows from these algebraic tests alone.
-/
namespace R2D.Views

def Fits (m x y z : Int) : Prop :=
  (x+y+z)%2 = 0 ∧
    (x.natAbs : Int) + y.natAbs + z.natAbs ≤ 2*m

def tilt (a b y z : Int) := a*y + b*z

/-- The same x and y in both records require registration of the occurrence. -/
def Recovers (m a b : Int) : Prop :=
  ∀ x y z w : Int, Fits m x y z → Fits m x y w →
    tilt a b y z = tilt a b y w → z = w

/-- This stronger test permits only one view, with x shared along the tilt axis. -/
def OneView (m a b : Int) : Prop :=
  ∀ x y z v w : Int, Fits m x y z → Fits m x v w →
    tilt a b y z = tilt a b v w → y = v ∧ z = w

theorem residual (a b y z : Int) :
    tilt a b y z - a*y = b*z := by unfold tilt; omega

theorem registered {a b y z w : Int} (hb : b ≠ 0) :
    tilt a b y z = tilt a b y w ↔ z = w := by
  constructor
  · intro h
    exact Int.eq_of_mul_eq_mul_left hb (Int.add_left_cancel h)
  · rintro rfl
    rfl

theorem recovers_iff {m : Int} (hm : 1 ≤ m) (a b : Int) :
    Recovers m a b ↔ b ≠ 0 := by
  constructor
  · intro h he
    have h1 : Fits m 1 0 1 := by unfold Fits; omega
    have h2 : Fits m 1 0 (-1) := by unfold Fits; omega
    have h3 := h 1 0 1 (-1) h1 h2 (by simp [tilt, he])
    omega
  · intro hb _ _ _ _ _ _ ht
    exact (registered hb).mp ht

theorem mirror_fits (m x y z : Int) : Fits m x y (-z) ↔ Fits m x y z := by
  unfold Fits
  rw [Int.natAbs_neg]
  omega

/-- Opposite conventions for both tilt and depth yield identical data. -/
theorem mirror (a b y z : Int) : tilt a (-b) y (-z) = tilt a b y z := by
  simp [tilt, Int.neg_mul_neg]

theorem opposed_views (a b y z : Int) :
    tilt a b y z - tilt a (-b) y z = 2*(b*z) ∧
    tilt a b y z + tilt a (-b) y z = 2*(a*y) := by
  simp only [tilt, Int.neg_mul]
  omega

/-- The two rows (3,4) and (-4,3) are orthogonal with length five. -/
theorem calibrated (y z : Int) :
    let s := tilt 3 4 y z
    let t := tilt (-4) 3 y z
    s*s+t*t = 25*(y*y+z*z) := by
  simp only [tilt, Int.neg_mul, Int.mul_add, Int.add_mul, Int.mul_neg, Int.mul_assoc]
  simp only [Int.mul_left_comm y (3:Int), Int.mul_left_comm z (3:Int),
    Int.mul_left_comm y (4:Int), Int.mul_left_comm z (4:Int)]
  omega

/-- The sum of any two different coordinate projection squares counts
    the common coordinate twice. -/
theorem two_squares (x y z : Int) :
    (x*x+y*y)+(x*x+z*z)-x*x = x*x+y*y+z*z := by omega

/-- The sum over all three coordinate projections has no preferred axis. -/
theorem three_squares (x y z : Int) :
    (x*x+y*y)+(x*x+z*z)+(y*y+z*z) = 2*(x*x+y*y+z*z) := by omega

/-- A squared projected length under each of two opposing tilts detects
    the mixed term. -/
theorem mixed (y z : Int) :
    let s := tilt 3 4 y z
    let t := tilt 3 (-4) y z
    s*s-t*t = 48*(y*z) := by
  simp only [tilt, Int.neg_mul, Int.mul_add, Int.add_mul, Int.mul_neg, Int.mul_assoc]
  simp only [Int.mul_left_comm y (3:Int), Int.mul_left_comm z (3:Int),
    Int.mul_left_comm y (4:Int), Int.mul_left_comm z (4:Int), Int.mul_comm z y]
  omega

/-- Registration at a known unit offset cancels the earlier unknown y. -/
def crossDifference (y z : Int) : Int :=
  tilt 3 4 y z * tilt 3 4 y z - tilt 3 (-4) y z * tilt 3 (-4) y z

theorem offset (y z : Int) :
    crossDifference (y+1) z - crossDifference y z = 48*z := by
  unfold crossDifference
  rw [mixed, mixed, Int.add_mul, Int.one_mul]
  omega

/-- At fixed exact x,y all candidate numerators agree modulo eight. -/
theorem residue (m x y z : Int) (h : Fits m x y z) :
    (tilt 3 4 y z + y - 4*x)%8 = 0 := by
  unfold Fits at h
  unfold tilt
  omega

/-- With x,y known, a measurement of the cleared second entry with error
    strictly below four can have at most one compatible depth. -/
theorem resolution {m x y z w u : Int}
    (h : Fits m x y z) (g : Fits m x y w)
    (hz : (u - tilt 3 4 y z).natAbs < 4)
    (hw : (u - tilt 3 4 y w).natAbs < 4) : z = w := by
  unfold Fits at h g
  unfold tilt at hz hw
  omega

theorem resolution_sharp {m : Int} (hm : 1 ≤ m) :
    Fits m 1 0 1 ∧ Fits m 1 0 (-1) ∧
    (0-tilt 3 4 0 1).natAbs = 4 ∧ (0-tilt 3 4 0 (-1)).natAbs = 4 := by
  unfold Fits tilt
  omega

theorem row_bound {m x y z : Int} (hm : m ≤ 3) (h : Fits m x y z) :
    -6 ≤ y-z ∧ y-z ≤ 6 := by
  unfold Fits at h
  omega

/-- A single oblique view admits no ambiguity for m at most three. -/
theorem short_view {m : Int} (hm : m ≤ 3) : OneView m 3 4 := by
  intro x y z v w h g e
  have r := residue m x y z h
  have s := residue m x v w g
  have r1 := row_bound hm h
  have r2 := row_bound hm g
  clear h g
  unfold tilt at r s e
  omega

theorem one_view_iff (m : Int) : OneView m 3 4 ↔ m ≤ 3 := by
  constructor
  · intro h
    by_cases hm : m ≤ 3
    · exact hm
    have h1 : Fits m 1 4 (-3) := by unfold Fits; omega
    have h2 : Fits m 1 (-4) 3 := by unfold Fits; omega
    have bad := (h 1 4 (-3) (-4) 3 h1 h2 (by decide)).1
    omega
  · exact short_view

/-- At any finite capacity, an exact view with a sufficiently fine second
    coordinate retains every label. The angle may depend on capacity. -/
theorem fine_view (m a : Int) (ha : 4*m < a) : OneView m a 1 := by
  intro x y z v w h g e
  unfold Fits at h g
  simp only [tilt, Int.one_mul] at e
  have ha0 : 0 ≤ a := by omega
  have hy : y = v := by
    by_cases h₁ : 1 ≤ y - v
    · have t := Int.mul_le_mul_of_nonneg_left h₁ ha0
      rw [Int.mul_sub, Int.mul_one] at t
      omega
    by_cases h₂ : 1 ≤ v - y
    · have t := Int.mul_le_mul_of_nonneg_left h₂ ha0
      rw [Int.mul_sub, Int.mul_one] at t
      omega
    omega
  rw [hy] at e
  exact ⟨hy, Int.add_left_cancel e⟩

end R2D.Views
