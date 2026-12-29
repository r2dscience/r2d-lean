/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Addendum 241, Theorem 241.4. Geometric means compared by positive integer powers.
All ratios are cross multiplied. No logarithm, root, or rounding occurs.
-/

namespace R2D.A241.Exact

def product (f : Nat → Nat) : Nat → Nat
  | 0 => 1
  | n+1 => product f n * f n

theorem product_pos {f : Nat → Nat} (n : Nat) (h : ∀ i, i < n → 0 < f i) :
    0 < product f n := by
  induction n with
  | zero => exact Nat.zero_lt_one
  | succ n ih =>
    exact Nat.mul_pos (ih fun i lt => h i (by omega)) (h n (Nat.lt_succ_self n))

/-- At cut i, d i / e i is the mean identification multiplicity. -/
theorem passage_product (p n : Nat) (W d e : Nat → Nat)
    (pos : ∀ i, i ≤ n → 0 < W i)
    (law : ∀ i, i < n → d i * W (i+1) = e i * (p * W i)) :
    product d n * W n = product e n * (p^n * W 0) := by
  induction n with
  | zero => simp [product]
  | succ n ih =>
    have h := ih (fun i le => pos i (by omega)) (fun i lt => law i (by omega))
    apply Nat.eq_of_mul_eq_mul_right (pos n (by omega))
    rw [product, product, Nat.pow_succ]
    calc
      _ = product d n * W n * (d n * W (n+1)) := by ac_rfl
      _ = product e n * (p^n * W 0) * (e n * (p * W n)) := by
        rw [h, law n (by omega)]
      _ = _ := by ac_rfl

theorem equal_powers {A B n m : Nat} (ha : 0 < A) (hb : 0 < B) (ne : A ≠ B)
    (h : A^m * B^n = A^n * B^m) : n = m := by
  have order : ∀ i j : Nat, i < j → A^j * B^i ≠ A^i * B^j := by
    intro i j lt eq
    have hj : j = i + (j-i) := by omega
    rw [hj, Nat.pow_add, Nat.pow_add] at eq
    have same : A^(j-i) = B^(j-i) := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.mul_pos (Nat.pow_pos (n := i) ha)
        (Nat.pow_pos (n := i) hb))
      calc
        _ = A^i * A^(j-i) * B^i := by ac_rfl
        _ = _ := eq
        _ = _ := by ac_rfl
    exact ne ((Nat.pow_left_inj (by omega : j-i ≠ 0)).mp same)
  exact Classical.byContradiction fun diff =>
    (Nat.lt_or_gt_of_ne diff).elim (fun lt => order n m lt h)
      (fun gt => order m n gt h.symm)

/-- A common origin and endpoint of different sizes. For positive lengths
the equation is exactly equality of the two geometric means. -/
theorem same_ends_iff {p A B : Nat} (hp : 0 < p) (ha : 0 < A) (hb : 0 < B)
    (ne : A ≠ B) (n m : Nat) :
    (p^n * A)^m * B^n = (p^m * A)^n * B^m ↔ n = m := by
  rw [Nat.mul_pow, Nat.mul_pow, Nat.pow_right_comm p n m, Nat.mul_assoc,
    Nat.mul_assoc ((p^m)^n) (A^n), Nat.mul_left_cancel_iff (Nat.pow_pos (Nat.pow_pos hp))]
  exact ⟨equal_powers ha hb ne, fun eq => by rw [eq]⟩

/-- Replacing the fractions by equivalent ones preserves the comparison. -/
theorem change_fraction {x y u v a b c d : Nat}
    (hy : 0 < y) (hv : 0 < v) (hb : 0 < b) (hd : 0 < d)
    (hx : x * b = y * a) (hu : u * d = v * c) (n m : Nat) :
    x^m * v^n = u^n * y^m ↔ a^m * d^n = c^n * b^m := by
  have first := congrArg (fun k : Nat => k^m) hx
  have second := congrArg (fun k : Nat => k^n) hu
  simp only [Nat.mul_pow] at first second
  rw [← Nat.mul_right_cancel_iff
        (Nat.mul_pos (Nat.pow_pos (n := m) hb) (Nat.pow_pos (n := n) hd)),
      ← Nat.mul_right_cancel_iff
        (Nat.mul_pos (Nat.pow_pos (n := m) hy) (Nat.pow_pos (n := n) hv))
        (n := a^m * d^n) (k := c^n * b^m)]
  have aux : ∀ i j k l : Nat, i*j*(k*l) = i*k*(j*l) := by intros; ac_rfl
  rw [aux (x^m), first, Nat.mul_comm (b^m) (d^n), aux (u^n), second]
  ac_nf

/-- Equal endpoint ratios suffice. The initial counts can differ. -/
theorem same_ratio_iff {p A B C D : Nat} (hp : 0 < p)
    (ha : 0 < A) (hb : 0 < B) (hd : 0 < D) (ne : A ≠ B)
    (ratio : A * D = C * B) (n m : Nat) :
    (p^n * A)^m * D^n = (p^m * C)^n * B^m ↔ n = m := by
  have aux : p^m * C * B = D * (p^m * A) := by
    rw [Nat.mul_assoc, ← ratio]
    ac_rfl
  exact (change_fraction hb hd hb hb (Nat.mul_comm _ _) aux n m).trans
    (same_ends_iff hp ha hb ne n m)

/-- Actual products of mean fiber sizes, with one incidence equation per
step. Interpret cross-powers as equality of geometric means for n,m > 0.
The integer equivalence itself extends even to zero lengths. -/
theorem mean_iff_length {p n m : Nat} (hp : 0 < p)
    (W d e V f g : Nat → Nat)
    (hw : ∀ i, i ≤ n → 0 < W i) (hv : ∀ i, i ≤ m → 0 < V i)
    (he : ∀ i, i < n → 0 < e i) (hg : ∀ i, i < m → 0 < g i)
    (left : ∀ i, i < n → d i * W (i+1) = e i * (p * W i))
    (right : ∀ i, i < m → f i * V (i+1) = g i * (p * V i))
    (ne : W 0 ≠ W n) (ratio : W 0 * V m = V 0 * W n) :
    (product d n)^m * (product g m)^n =
      (product f m)^n * (product e n)^m ↔ n = m := by
  have l := passage_product p n W d e hw left
  have r := passage_product p m V f g hv right
  have hb := hw n (Nat.le_refl n)
  have hd := hv m (Nat.le_refl m)
  exact (change_fraction (product_pos n he) (product_pos m hg) hb hd l r n m).trans
    (same_ratio_iff hp (hw 0 (Nat.zero_le n)) hb hd ne ratio n m)

end R2D.A241.Exact
