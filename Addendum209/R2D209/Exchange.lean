import Mathlib.Data.Complex.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-! # Exchange against a retained reference and return periods -/
namespace R2D209.Exchange
noncomputable section
open Complex
open scoped ComplexConjugate
set_option autoImplicit false

def left (a c : ℝ) := (3*a+4*c)/5
def right (a c : ℝ) := (4*a-3*c)/5
def mix (A C : ℂ) : ℂ := ⟨left A.re C.re,left A.im C.im⟩
def other (A C : ℂ) : ℂ := ⟨right A.re C.re,right A.im C.im⟩

theorem conserve (A C : ℂ) :
    normSq (mix A C) + normSq (other A C) = normSq A + normSq C := by
  simp only [normSq_apply,mix,other,left,right]
  ring

theorem difference (A C : ℂ) :
    normSq (mix A C) - normSq (mix (-A) C) = (48/25:ℝ) * (A * conj C).re := by
  simp only [normSq_apply,mix,left,neg_re,neg_im,mul_re,conj_re,conj_im]
  ring

theorem together (A C : ℂ) : normSq (mix (-A) (-C)) = normSq (mix A C) := by
  simp only [normSq_apply,mix,left,neg_re,neg_im]
  ring

theorem aligned (A : ℂ) :
    normSq (mix A A) = (49/25:ℝ) * normSq A ∧
    normSq (other A A) = (1/25:ℝ) * normSq A ∧
    normSq (mix (-A) A) = (1/25:ℝ) * normSq A ∧
    normSq (other (-A) A) = (49/25:ℝ) * normSq A := by
  simp only [normSq_apply,mix,other,left,right,neg_re,neg_im]
  constructor
  · ring
  constructor
  · ring
  constructor <;> ring

theorem detectable (A : ℂ) (h : 0 < normSq A) :
    normSq (mix (-A) A) < normSq (mix A A) := by
  rw [(aligned A).1,(aligned A).2.2.1]
  linarith

/-- The last bit tells whether the visit lies in an odd-numbered lap. -/
def clock (n : ℕ) (flip : Bool) (t : ℕ) : ℕ × ℕ :=
  (t%n, if flip then (t/n)%2 else 0)

theorem ordinary_history (n t : ℕ) :
    (clock n false t).1 = (clock n true t).1 := rfl

theorem return_iff (n t : ℕ) (hn : 0 < n) :
    clock n true t = clock n true 0 ↔ 2*n ∣ t := by
  simp only [clock,if_true,Prod.mk.injEq,Nat.zero_mod,Nat.zero_div]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨k,hk⟩ := Nat.dvd_of_mod_eq_zero b
    exact ⟨k,by
      calc
        t = t%n+n*(t/n) := (Nat.mod_add_div t n).symm
        _ = 2*n*k := by rw [a,hk]; ring⟩
  · rintro ⟨k,rfl⟩
    rw [show 2*n*k=n*(2*k) by ring,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hn,
      Nat.mul_mod_right]
    exact ⟨rfl,rfl⟩

theorem period (n : ℕ) (hn : 0 < n) (b : Bool) :
    IsLeast {t : ℕ | 0 < t ∧ clock n b t = clock n b 0} (if b then 2*n else n) := by
  cases b
  · simp only [Bool.false_eq_true,if_false,clock,Prod.mk.injEq,Nat.zero_mod,and_true]
    exact ⟨⟨hn,Nat.mod_self _⟩,fun t ht => Nat.le_of_dvd ht.1 (Nat.dvd_of_mod_eq_zero ht.2)⟩
  · have hp : 0 < 2*n := by omega
    exact ⟨⟨hp,(return_iff _ _ hn).mpr (dvd_refl _)⟩,
      fun t ht => Nat.le_of_dvd ht.1 ((return_iff _ _ hn).mp ht.2)⟩

end
end R2D209.Exchange
