import R2DSpectral.Joint
import R2DSpectral.Prices

/-!
# Logarithmic readings of finite comparison expressions

The logarithmic arithmetic is used for strictly positive evaluations.
In particular, an indexed sum has a logarithmic reading equal to the
tagged price of its positive branches.
-/

namespace R2DSpectral.Joint

noncomputable section

variable {ι : Type*} [Fintype ι]

def Expr.logE (p : Expr ι) (z : ι → ℝ) : ℝ := Real.logb 2 (p.eval z)

theorem Expr.logE_mul {p q : Expr ι} {z : ι → ℝ} (hp : 0 < p.eval z) (hq : 0 < q.eval z) :
    (p.mul q).logE z = p.logE z + q.logE z := by
  simp only [logE, eval, Real.logb_mul hp.ne' hq.ne']

theorem Expr.logE_pow {p : Expr ι} {z : ι → ℝ} (hp : 0 < p.eval z) (n : ℕ) :
    (p.pow n).logE z = (n : ℝ) * p.logE z := by
  simp only [logE, eval]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ, Real.logb_mul (pow_pos hp n).ne' hp.ne', ih, Nat.cast_succ, add_mul, one_mul]

theorem Expr.logE_lit (k : ℕ) (z : ι → ℝ) :
    (Expr.lit k).logE z = Real.logb 2 (k : ℝ) := by
  rw [logE, eval]

theorem Expr.logE_var (i : ι) (z : ι → ℝ) :
    (Expr.var i).logE z = Real.logb 2 (z i) := by
  rw [logE, eval]

theorem Expr.logE_le {p q : Expr ι} {z : ι → ℝ} (hp : 0 < p.eval z) (hq : 0 < q.eval z) :
    p.logE z ≤ q.logE z ↔ p.eval z ≤ q.eval z :=
  Real.logb_le_logb one_lt_two hp hq

theorem Expr.logE_lt {p q : Expr ι} {z : ι → ℝ} (hp : 0 < p.eval z) (hq : 0 < q.eval z) :
    p.logE z < q.logE z ↔ p.eval z < q.eval z := by
  rw [← not_le, logE_le hq hp, not_le]

theorem Expr.logE_total [Nonempty ι] {f : ι → Expr ι} {z : ι → ℝ}
    (hf : ∀ i, 0 < (f i).eval z) :
    (Expr.total f).logE z = R2DSpectral.Prices.tagged (fun i => (f i).logE z) := by
  unfold R2DSpectral.Prices.tagged logE
  rw [eval]
  congr 1
  exact Finset.sum_congr rfl (fun i _ => (Real.rpow_logb zero_lt_two one_lt_two.ne' (hf i)).symm)

end

end R2DSpectral.Joint

