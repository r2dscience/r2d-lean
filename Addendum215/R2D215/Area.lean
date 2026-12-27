import R2D215.Inverse
import R2D215.Refinement

/-!
# Area before radius, finite identities for Addendum 215

Work with exact nonnegative counts. No differential equation, continuum limit,
or physical interpretation of an angular record is postulated.
-/

namespace R2D215.Area
open R2D215.Inverse

/-- For a phase list k realizing clock n and angle c, the inverse factor
is A K²/(D L J). With shares u=n/L, g=c/J and p=k/K,
(u/p)² = [A K²/(D L J)] (u/g) at occupied places. The equality
below clears denominators and cancels the common clock and angle totals.
It does not use a radius or a distance. -/
theorem local_weight {α : Type} {xs : List α} {n c k : α → Nat} {A D : Nat}
    (h : Realizes xs n c k A D) {i : α} (hi : i ∈ xs) :
    (n i * total xs k)^2 * (D * c i) =
      (A * (total xs k)^2) * n i * (k i)^2 := by
  rw [Nat.mul_pow]
  calc
    _ = (D * (n i * c i)) * n i * (total xs k)^2 := by rw [Nat.pow_two (n i)]; ac_rfl
    _ = _ := by rw [← h.2.2.2 i hi]; ac_rfl

/-- For a common positive scale z, suppose r²=z*n*c and s²=z*m*d.
The fine contribution r+s is at most the square root of the
coarse product z*(n+m)*(c+d). Equality requires matching densities.
This compares even a coarse product that has no integer square root. -/
theorem inverse_split {n m c d z r s : Nat}
    (hz : 0 < z) (hr : r^2 = z*(n*c)) (hs : s^2 = z*(m*d)) :
    (r+s)^2 ≤ z*((n+m)*(c+d)) ∧
    ((r+s)^2 = z*((n+m)*(c+d)) ↔ n*d = m*c) := by
  let a := z*(n*d)
  let b := z*(m*c)
  have hp : (r*s)^2 = a*b := by
    dsimp [a,b]
    rw [Nat.mul_pow, hr, hs]; ac_rfl
  have hcmp := R2D215.Refinement.square_compare a b
  have h1 : (r*s+r*s)^2 = a*b+a*b+(a*b+a*b) := by
    rw [← Nat.two_mul, Nat.mul_pow, hp]; omega
  have h2 : (a+b)^2 = a*a+b*b+(a*b+a*b) := by
    rw [Nat.pow_two, Nat.add_mul, Nat.mul_add, Nat.mul_add]
    ac_rfl
  have hle : r*s+r*s ≤ a+b := by
    apply Classical.byContradiction
    intro neg
    have hlt := Nat.pow_lt_pow_left (Nat.lt_of_not_ge neg) (by decide : 2 ≠ 0)
    omega
  have he : (r*s+r*s)^2 = (a+b)^2 ↔ a=b := by omega
  rw [Nat.pow_left_inj (by decide : 2 ≠ 0)] at he
  have hcross : a = b ↔ n*d = m*c :=
    ⟨fun h => Nat.mul_left_cancel hz h, fun h => congrArg (z*·) h⟩
  have h3 : (r+s)^2 = z*(n*c)+z*(m*d)+(r*s+r*s) := by
    rw [← hr, ← hs]
    simp only [Nat.pow_two, Nat.mul_add, Nat.add_mul]; ac_rfl
  have h4 : z*((n+m)*(c+d)) = z*(n*c)+z*(m*d)+(a+b) := by
    dsimp [a,b]
    simp only [Nat.mul_add, Nat.add_mul]; ac_rfl
  omega

/-- The point-sampling expression in (215.17) has gap
2u/(v+u) relative to j, with t^m = u/v. No Fourier identity is assumed
by this cleared arithmetic statement. -/
theorem sample_gap {u v : Nat} (h : u < v) :
    v - u + 2*u = v + u ∧ 0 < v-u ∧ (v-u = v+u ↔ u = 0) := by
  omega

/-- Increasing a positive denominator with numerator one strictly
increases the normalized point coefficient (v-1)/(v+1). -/
theorem sample_order {v w : Nat} (hv : 1 ≤ v) (hw : v < w) :
    (v-1)*(w+1) < (w-1)*(v+1) := by
  have lhs : (v-1)*(w+1)+(w+1) = v*w+v := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hv, Nat.mul_add, Nat.mul_one]
  have rhs : (w-1)*(v+1)+(v+1) = v*w+w := by
    rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel (show 1 ≤ w by omega),
        Nat.mul_add, Nat.mul_one, Nat.mul_comm w v]
  omega

/-- For t=1/3 the correction in (215.17) increases with the number of samples. -/
theorem third_order {m n : Nat} (h : m < n) :
    (3^m-1)*(3^n+1) < (3^n-1)*(3^m+1) :=
  sample_order (Nat.pow_pos (by decide : 0 < 3))
    ((Nat.pow_lt_pow_iff_right (by decide : 1 < 3)).mpr h)

/-- Exact arithmetic for the coefficient and both shares at
the four opening marks. -/
theorem opening :
    (4 * (3^4-1)) * 41 = (5 * (3^4+1)) * 32 ∧
    32*5 < 4*41 ∧
    73+9=82 ∧ (73-9)*41=32*82 := by decide

end R2D215.Area
