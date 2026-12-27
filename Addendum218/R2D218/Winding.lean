import Std

/-!
# What can a single joint winding distinguish?

The integer substitutions x, y, z count changes in unwrapped turns of lunar
mean longitude, mean anomaly from perigee and terrestrial rotation.
The comparison fixes q before declaring which substitutions preserve it.
A zero winding means an exactly balanced substitution. Equality of endpoint
phases modulo a turn would be a different comparison.

These theorems concern signed integer counts. Identifying a linear reading
with physical changes of action, choosing the tidal terms and measuring
their strengths require further assumptions or observations.
-/

namespace R2D218.Winding

def winding (q x y z : Int) : Int := 2*x + q*y - 2*z

def reading (A B C x y z : Int) : Int := A*x + B*y + C*z

/-- Balanced substitutions leave the signed reading unchanged. -/
def Compatible (q A B C : Int) : Prop :=
  ∀ x y z : Int, winding q x y z = 0 → reading A B C x y z = 0

/-- Cross multiplication retains the possibility of a half-integer multiplier. -/
theorem proportional (q A B C x y z : Int) (h₁ : A + C = 0) (h₂ : 2*B = q*A) :
    2 * reading A B C x y z = A * winding q x y z := by
  have hz : C = -A := by omega
  unfold reading winding
  rw [hz, Int.neg_mul, ← Int.sub_eq_add_neg, Int.mul_sub, Int.mul_add,
    Int.mul_sub, Int.mul_add, ← Int.mul_assoc 2 B y, h₂]
  ac_rfl

/-- Two balanced substitutions suffice to characterize the entire kernel. -/
theorem compatible_iff (q A B C : Int) :
    Compatible q A B C ↔ A + C = 0 ∧ 2*B = q*A := by
  constructor
  · intro h
    have h₁ := h 1 0 1 (by simp [winding])
    have h₂ := h (-q) 2 0 (by unfold winding; omega)
    simp [reading] at h₁
    simp [reading, Int.mul_neg, Int.mul_comm A q] at h₂
    exact ⟨h₁, by omega⟩
  · rintro ⟨h₁, h₂⟩ x y z hw
    have he := proportional q A B C x y z h₁ h₂
    rw [hw, Int.mul_zero] at he
    omega

theorem zero_radial_weight (A B C : Int) (h : Compatible 0 A B C) :
    B = 0 := by
  have he := ((compatible_iff 0 A B C).mp h).2
  omega

theorem one_radial_weight (A B C : Int) (h : Compatible 1 A B C) :
    2*B = A := by
  simpa using ((compatible_iff 1 A B C).mp h).2

/-- Columns are the weights of q = 0, 1, 2. Rows are longitude, radial
and terrestrial coefficients. -/
def totals (u v w : Int) : Int × Int × Int :=
  (2*(u+v+w), v+2*w, -2*(u+v+w))

/-- With only q = 0, 1, longitude and radial totals recover both weights. -/
theorem two_weights_identified (u v a b : Int)
    (h : totals u v 0 = totals a b 0) : u = a ∧ v = b := by
  simp [totals] at h
  omega

/-- Distinct nonnegative mixtures give identical totals in all three rows. -/
theorem distinct_mixtures :
    ((0, 2, 0) : Int × Int × Int) ≠ (1, 0, 1) ∧
    totals 0 2 0 = totals 1 0 1 := by decide

/-- For two components, the perigee sum admits any compensating shift. -/
theorem same_sum (u v k : Int) : (u+k) + (v-k) = u+v := by omega

/-- In a two-component comparison the opposite mark supplies the difference.
The same proof applies separately to two integer quadratures. -/
theorem sum_difference_identify (u v a b : Int)
    (hs : u+v = a+b) (hd : u-v = a-b) : u = a ∧ v = b := by omega

end R2D218.Winding
