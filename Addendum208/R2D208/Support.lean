import R2D208.Cuts
import R2D208.Native
import R2D208.Scaling
import Mathlib.Data.Fintype.Prod

/-! # A shared angular reference and independent tests of a physical identification -/
namespace R2D208.Support
open R2D208.Cuts Filter Real
open scoped Classical Topology
noncomputable section
set_option autoImplicit false

variable {I : Type*} {X : I → Type*}

/-- Independent register. A specific delay is compatible with every choice
of starting mark. -/
def delay {G : Type*} [AddCommGroup G] (D : Set G) :
    {p : G × G // p.2 - p.1 ∈ D} ≃ G × D where
  toFun p := (p.val.1, ⟨p.val.2 - p.val.1,p.property⟩)
  invFun p := ⟨(p.1,p.2.val+p.1),by simp⟩
  left_inv p := by apply Subtype.ext; simp
  right_inv p := by simp

theorem angular_count {G : Type*} [AddCommGroup G] [Fintype G] (D : Set G) :
    Fintype.card {p : G × G // p.2 - p.1 ∈ D} = Fintype.card G * Fintype.card D := by
  rw [Fintype.card_congr (delay D),Fintype.card_prod]

section Comparison
variable [Fintype I] [Nonempty I] {Ω : Finset (Tuple X)}

theorem step_pos (h : Ω.Nonempty) (i : I) : 0 < step Ω i :=
  div_pos (by exact_mod_cast W_pos h i) (Z_pos h)

omit [Fintype I] [Nonempty I] in
theorem extension_pos (h : Ω.Nonempty) (i : I) : 0 < K Ω i :=
  div_pos (by exact_mod_cast Finset.card_pos.mpr h) (by exact_mod_cast W_pos h i)

omit [Nonempty I] in
theorem patch (h : Ω.Nonempty) (i : I) (d M : ℝ) (hm : 0 < M) :
    ((Ω.card:ℝ)*(M*d) / ((W Ω i:ℝ)*M^2)) * step Ω i =
      (d/M) * (Ω.card / Z Ω) := by
  rw [← conserved h i,K]
  have hw : (0:ℝ) < W Ω i := by exact_mod_cast W_pos h i
  field_simp
  ring

def calibration (Ω : Finset (Tuple X)) (A rate length : I → ℝ) (i : I) :=
  (A i / K Ω i) * (rate i / step Ω i) / length i

theorem factorization (h : Ω.Nonempty) (A rate length : I → ℝ) (c : ℝ) (i : I) :
    c^2*A i*rate i/length i = c^2*(Ω.card / Z Ω) * calibration Ω A rate length i := by
  have hp := step_pos h i
  have hk := extension_pos h i
  rw [← conserved h i,calibration]
  rw [← mul_div_assoc]
  congr 1
  field_simp
  ring

theorem calibration_iff (h : Ω.Nonempty) (A rate length : I → ℝ) {c : ℝ} (hc : 0 < c)
    (i j : I) :
    c^2*A i*rate i/length i = c^2*A j*rate j/length j ↔
      calibration Ω A rate length i = calibration Ω A rate length j := by
  have pos : 0 < (Ω.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h
  have hz := Z_pos h
  rw [factorization h, factorization h, mul_right_inj' (by positivity)]

theorem equal_steps [∀ i, Fintype (X i)] (h : Ω.Nonempty) {a b l : ℝ}
    (ha : 0 < a) (hb : 0 < b) (hl : 0 < l) (i j : I) :
    a*n X i*(b*step Ω i)/l = a*n X j*(b*step Ω j)/l ↔
      fraction Ω i = fraction Ω j := by
  rw [← same_shell_step h i j,div_left_inj' hl.ne']
  rw [show a * n X i * (b*step Ω i) = a*b*(n X i * step Ω i) by ring,
      show a * n X j * (b*step Ω j) = a*b*(n X j * step Ω j) by ring,
      mul_right_inj' (by positivity)]

end Comparison

theorem support_limit {j : ℕ → ℕ} {x : ℝ} (law : Native.Discrepancy)
    (hj : Sphere.Scale j x) (hx : 0 < x) {fm k : ℕ → ℝ} {f : ℝ → ℝ}
    (hf : Tendsto fm atTop (𝓝 (f (x^2))))
    (hk : ∀ᶠ m in atTop, k m = fm m * Binomial.K m (j m)) :
    Tendsto (fun m => k m / m) atTop (𝓝 (Scaling.support f (x^2))) := by
  have t := (Native.single_mark law hj hx).mul hf
  refine t.congr' ?_
  filter_upwards [hk] with m h
  rw [h]
  ring

theorem calibrated_area {x l : ℝ} (hx : 0 < x) (hl : 0 < l) :
    √(l^2 * (4*π*x^2)/(4*π)) = l*x := by
  rw [show l^2 * (4*π*x^2)/(4*π) = (l*x)^2 by field_simp; ring,
    sqrt_sq (by positivity)]

theorem inverse_area {K U J c a b l : ℝ} (h : K*U = J) :
    c^2*(a*K)*(b*U)/l = c^2*a*b*J/l := by
  rw [← h]
  ring

end
end R2D208.Support
