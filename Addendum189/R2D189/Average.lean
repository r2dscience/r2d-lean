import R2D189.Counts
import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring

/-!
# Addendum 189. Averages over unrestricted copies

Each function from `Fin n` to the original domain contributes one count.
Separating the first coordinate is a bijection of finite sets. The cross
term in the square vanishes by centering the remaining coordinates.
-/

noncomputable section

namespace R2D189.Average

open Finset

variable {Ω : Type} [Fintype Ω]


def variance (g : Ω → ℝ) : ℝ := avg (fun a => (g a - avg g)^2)

def stock (n : ℕ) (g : Ω → ℝ) (a : Fin n → Ω) : ℝ := ∑ i, g (a i)

theorem avg_add (g h : Ω → ℝ) :
    avg (fun a => g a + h a) = avg g + avg h := by
  simp only [avg, sum_add_distrib, add_div]

theorem avg_sub (g h : Ω → ℝ) :
    avg (fun a => g a - h a) = avg g - avg h := by
  simp only [avg, sum_sub_distrib, sub_div]

theorem avg_scale (c : ℝ) (g : Ω → ℝ) :
    avg (fun a => c * g a) = c * avg g := by
  simp only [avg, ← mul_sum, mul_div_assoc]

theorem avg_mono {g h : Ω → ℝ} (hle : ∀ a, g a ≤ h a) : avg g ≤ avg h :=
  div_le_div_of_nonneg_right (sum_le_sum fun a _ => hle a) (Nat.cast_nonneg _)

theorem avg_nonneg {g : Ω → ℝ} (h : ∀ a, 0 ≤ g a) : 0 ≤ avg g :=
  div_nonneg (sum_nonneg fun a _ => h a) (Nat.cast_nonneg _)

theorem variance_nonneg (g : Ω → ℝ) : 0 ≤ variance g :=
  avg_nonneg (fun _ => sq_nonneg _)

/-- The product domain counts the first slot once for each possible tail. -/
theorem avg_succ {n : ℕ} (g : (Fin (n+1) → Ω) → ℝ) :
    avg g = avg (fun x : Ω => avg (fun xs : Fin n → Ω =>
        g (Fin.cons (α := fun _ => Ω) x xs))) := by
  let e := Fin.consEquiv (n := n) (fun _ => Ω)
  unfold avg
  rw [← e.sum_comp g, ← Fintype.card_congr e, Fintype.card_prod, Nat.cast_mul,
    Fintype.sum_prod_type]
  simp only [div_eq_mul_inv, ← sum_mul, mul_inv_rev, ← mul_assoc]
  rfl

omit [Fintype Ω] in
theorem stock_succ (n : ℕ) (g : Ω → ℝ) (x : Ω) (xs : Fin n → Ω) :
    stock (n+1) g (Fin.cons (α := fun _ => Ω) x xs) = g x + stock n g xs := by
  unfold stock
  rw [Fin.sum_univ_succ]
  simp only [Fin.cons_zero, Fin.cons_succ]

variable [Nonempty Ω]

theorem avg_const (c : ℝ) : avg (fun _ : Ω => c) = c := by
  have hc : (Fintype.card Ω : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
  simp only [avg, sum_const, card_univ, nsmul_eq_mul]
  exact mul_div_cancel_left₀ _ hc

/-- The average over all lists of length n is n times the original average. -/
theorem stock_mean (n : ℕ) (g : Ω → ℝ) :
    avg (stock n g) = (n : ℝ) * avg g := by
  induction n with
  | zero => simp [avg, stock]
  | succ n ih =>
    rw [avg_succ]
    simp only [stock_succ, avg_add, avg_const, ih, Nat.cast_succ]
    ring

theorem avg_shift_square (c : ℝ) {g : Ω → ℝ} (h : avg g = 0) :
    avg (fun a => (c + g a)^2) = c^2 + avg (fun a => g a ^ 2) := by
  have eq (a : Ω) : (c + g a)^2 = c^2 + (2*c)*g a + g a^2 := by ring
  simp only [eq, avg_add, avg_scale, h, avg_const, mul_zero, add_zero]

/-- The centered second moment grows linearly on all Cartesian powers. -/
theorem stock_variance (n : ℕ) (g : Ω → ℝ) :
    avg (fun a : Fin n → Ω => (stock n g a - (n : ℝ) * avg g)^2) =
      (n : ℝ) * variance g := by
  induction n with
  | zero => simp [avg, stock]
  | succ n ih =>
    have center : avg (fun a : Fin n → Ω => stock n g a - (n : ℝ) * avg g) = 0 := by
      rw [avg_sub, avg_const, stock_mean, sub_self]
    have shift (x : Ω) (xs : Fin n → Ω) :
        stock (n+1) g (Fin.cons (α := fun _ => Ω) x xs) - (↑(n+1) : ℝ) * avg g =
        (g x - avg g) + (stock n g xs - (n : ℝ) * avg g) := by
      rw [stock_succ, Nat.cast_succ]
      ring
    rw [avg_succ]
    simp only [shift, avg_shift_square _ center, ih, avg_add, avg_const]
    change variance g + (n : ℝ) * variance g = _
    rw [Nat.cast_succ]
    ring

/-- Cauchy--Schwarz for the normalized count on one finite set. -/
theorem abs_le_rms (g : Ω → ℝ) :
    avg (fun a => |g a|) ≤ Real.sqrt (avg (fun a => g a ^ 2)) := by
  have hc : (0 : ℝ) < Fintype.card Ω := Nat.cast_pos.mpr Fintype.card_pos
  have cs := sum_mul_sq_le_sq_mul_sq univ (fun _ : Ω => (1 : ℝ)) (fun a => |g a|)
  simp only [one_mul, one_pow, sum_const, card_univ, nsmul_eq_mul, mul_one, sq_abs] at cs
  apply Real.le_sqrt_of_sq_le
  unfold avg
  rw [div_pow, div_le_div_iff₀ (pow_pos hc _) hc]
  apply (mul_le_mul_of_nonneg_right cs hc.le).trans_eq
  ring

/-- Absolute error of the accumulated score relative to its average. -/
theorem stock_abs (n : ℕ) (g : Ω → ℝ) :
    avg (fun a : Fin n → Ω => |stock n g a - (n : ℝ) * avg g|) ≤
      Real.sqrt ((n : ℝ) * variance g) := by
  rw [← stock_variance n g]
  exact abs_le_rms _

end R2D189.Average
