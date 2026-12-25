import R2D207.Catalogs

/-! # Joint signs and a finite trace obstruction -/
namespace R2D207.Signs
open R2D207.Catalogs Finset
set_option autoImplicit false
noncomputable section
variable {n : ℕ}

def P (v : Word n → ℝ) (x : Word n) := parity x * v x
def F (v : Word n → ℝ) (x : Word n) := v xᶜ

theorem sign_twice (v : Word n → ℝ) : P (P v) = v := by
  funext x
  simp only [P,← mul_assoc,← sq,parity_sq,one_mul]

theorem exchange_twice (v : Word n → ℝ) : F (F v) = v := by
  funext x
  simp [F]

theorem sign_rule (v : Word n → ℝ) (x : Word n) :
    F (P v) x = (-1:ℝ)^n * P (F v) x := by
  simp only [F,P,parity_compl,mul_assoc]

theorem variance_sign {t : ℝ} (p q : ℝ) (h : p+q=1) (hm : p-q=t) :
    p*(1-t)^2 + q*(-1-t)^2 = 1-t^2 := by
  rw [← hm]
  rw [show q = 1-p by linarith]
  ring

variable {ι 𝕜 : Type*} [Fintype ι] [Field 𝕜]

def productEntry (a b : ι → ι → 𝕜) (i j : ι) := ∑ k, a i k * b k j

theorem commutator_trace (a b : ι → ι → 𝕜) :
    ∑ i, (productEntry a b i i - productEntry b a i i) = 0 := by
  rw [sum_sub_distrib,sub_eq_zero]
  unfold productEntry
  rw [sum_comm]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_comm _ _

/-- Even constant nonzero diagonal entries of a commutator are impossible. -/
theorem finite_obstruction [CharZero 𝕜] [Nonempty ι] (a b : ι → ι → 𝕜)
    (z : 𝕜) (hz : z ≠ 0) :
    ¬ ∀ i, productEntry a b i i - productEntry b a i i = z := by
  intro h
  have ht := commutator_trace a b
  simp only [h,sum_const,card_univ,nsmul_eq_mul] at ht
  have hN : (Fintype.card ι : 𝕜) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  exact mul_ne_zero hN hz ht

end
end R2D207.Signs
