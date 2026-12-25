import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.BooleanAlgebra
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.NormNum

/-! # The one distinction left by all one-peer omissions -/
namespace R2D207.Catalogs
set_option autoImplicit false
noncomputable section
open Finset
abbrev Word (n : ℕ) := Finset (Fin n)
variable {n : ℕ}

def parity (x : Word n) : ℝ := (-1 : ℝ)^x.card
def mass (n : ℕ) : ℝ := 2^n

theorem mass_pos (n : ℕ) : 0 < mass n := by unfold mass; positivity

theorem word_card (n : ℕ) : Fintype.card (Word n) = 2^n := by simp [Word]

theorem sum_const_word (n : ℕ) (c : ℝ) : (∑ _ : Word n, c) = mass n * c := by
  rw [sum_const, card_univ, word_card, nsmul_eq_mul]
  simp [mass]

theorem parity_sq (x : Word n) : parity x ^ 2 = 1 := by
  rw [parity, ← pow_mul, mul_comm, pow_mul]
  norm_num

theorem parity_sign (x : Word n) : parity x = 1 ∨ parity x = -1 := by
  have h : (parity x - 1) * (parity x + 1) = 0 := by nlinarith [parity_sq x]
  rcases mul_eq_zero.mp h with h' | h'
  · left; linarith
  · right; linarith

theorem parity_insert (i : Fin n) (x : Word n) (hi : i ∉ x) :
    parity (insert i x) = -parity x := by
  rw [parity, card_insert_of_not_mem hi, pow_succ, parity]
  ring

theorem parity_compl (x : Word n) : parity xᶜ = (-1 : ℝ)^n * parity x := by
  have h : xᶜ.card + x.card = n := by simp
  have h' : parity xᶜ * parity x = (-1:ℝ)^n := by rw [parity, parity, ← pow_add, h]
  rw [← h',mul_assoc,← sq,parity_sq,mul_one]

theorem compl_ne (hn : 0 < n) (x : Word n) : xᶜ ≠ x := by
  intro e
  let i : Fin n := ⟨0, hn⟩
  have h : i ∈ xᶜ ↔ i ∉ x := mem_compl
  rw [e] at h
  exact not_iff_self h.symm

theorem sum_compl (g : Word n → ℝ) : (∑ x : Word n, g xᶜ) = ∑ x, g x :=
  Equiv.sum_comp (Function.Involutive.toPerm _ (fun x : Word n => compl_compl x)) g

def toggle (i : Fin n) (x : Word n) := if i ∈ x then x.erase i else insert i x

theorem toggle_twice (i : Fin n) : Function.Involutive (toggle i) := by
  intro x
  by_cases h : i ∈ x
  · simp [toggle,h,insert_erase h]
  · simp [toggle,h]

theorem parity_toggle (i : Fin n) (x : Word n) : parity (toggle i x) = -parity x := by
  by_cases h : i ∈ x
  · rw [toggle,if_pos h]
    have e := parity_insert i (x.erase i) (by simp)
    rw [insert_erase h] at e
    linarith
  · rw [toggle, if_neg h, parity_insert i x h]

theorem balanced (hn : 0 < n) : (∑ x : Word n, parity x) = 0 := by
  let i : Fin n := ⟨0,hn⟩
  have h : (∑ x : Word n, parity (toggle i x)) = ∑ x : Word n, parity x :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (toggle_twice i)) parity
  simp only [parity_toggle,sum_neg_distrib] at h
  linarith

/-- Hold the other marks fixed and sum over both choices of the omitted peer. -/
def Same (w v : Word n → ℝ) : Prop :=
  ∀ (i : Fin n) (x : Word n), i ∉ x →
    w x + w (insert i x) = v x + v (insert i x)

theorem kernel_iff (w v : Word n → ℝ) :
    Same w v ↔ ∀ x, w x - v x = (w ∅ - v ∅) * parity x := by
  constructor
  · intro h x
    induction x using Finset.induction_on with
    | empty => simp [parity]
    | @insert i x hi ih =>
      rw [parity_insert i x hi]
      linarith [h i x hi]
  · intro h i x hi
    have e := h (insert i x)
    rw [parity_insert i x hi] at e
    linarith [h x]

def mean (w g : Word n → ℝ) := ∑ x, w x * g x
def alternating (g : Word n → ℝ) := ∑ x, parity x * g x

theorem difference {w v : Word n → ℝ} (h : Same w v) (g : Word n → ℝ) :
    mean w g - mean v g = (w ∅ - v ∅) * alternating g := by
  rw [mean,mean,← sum_sub_distrib,alternating,mul_sum]
  refine sum_congr rfl fun x _ => ?_
  rw [← sub_mul,(kernel_iff w v).mp h x, mul_assoc]

theorem recovery {w v : Word n → ℝ} (h : Same w v) (hne : w ≠ v) (g : Word n → ℝ) :
    mean w g = mean v g ↔ alternating g = 0 := by
  have h0 : w ∅ - v ∅ ≠ 0 := by
    intro he
    apply hne
    funext x
    apply sub_eq_zero.mp
    rw [(kernel_iff w v).mp h x,he,zero_mul]
  rw [← sub_eq_zero, difference h g, mul_eq_zero, or_iff_right h0]


theorem omitted_zero {g : Word n → ℝ} (i : Fin n) (hg : ∀ x, g (toggle i x) = g x) :
    alternating g = 0 := by
  have h : (∑ x : Word n, parity (toggle i x) * g (toggle i x)) = alternating g :=
    Equiv.sum_comp (Function.Involutive.toPerm _ (toggle_twice i)) (fun x => parity x * g x)
  simp only [parity_toggle,hg,neg_mul,sum_neg_distrib,alternating] at h
  unfold alternating
  linarith

theorem parity_recovers {w v : Word n → ℝ} (h : Same w v)
    (he : mean w parity = mean v parity) : w = v := by
  by_contra hne
  have e := (recovery h hne parity).mp he
  simp only [alternating, ← sq, parity_sq, sum_const_word, mul_one] at e
  exact (mass_pos n).ne' e

def law (n : ℕ) (t : ℝ) (x : Word n) := (1 + t * parity x) / mass n

theorem law_sum (hn : 0 < n) (t : ℝ) : ∑ x, law n t x = 1 := by
  unfold law
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv, sum_add_distrib, sum_const_word, ← mul_sum, balanced hn]
  simp [div_self (mass_pos n).ne']

theorem law_mean (hn : 0 < n) (t : ℝ) : mean (law n t) parity = t := by
  have h (x : Word n) : law n t x * parity x = (parity x + t) / mass n := by
    rw [law,div_mul_eq_mul_div,add_mul,mul_assoc,← sq,parity_sq,mul_one,one_mul]
  simp_rw [mean,h]
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,← div_eq_mul_inv,sum_add_distrib,balanced hn,sum_const_word,zero_add]
  exact mul_div_cancel_left₀ _ (mass_pos n).ne'


theorem law_nonnegative {t : ℝ} (ht : t^2 ≤ 1) (x : Word n) : 0 ≤ law n t x := by
  apply div_nonneg _ (mass_pos _).le
  rcases parity_sign x with e|e <;> rw [e] <;> nlinarith [sq_nonneg (t-1),sq_nonneg (t+1)]

theorem law_omission (t : ℝ) (i : Fin n) (x : Word n) (hi : i ∉ x) :
    law n t x + law n t (insert i x) = 2 / mass n := by
  rw [law,law,parity_insert i x hi,← add_div]
  ring

theorem uniform_iff (hn : 0 < n) (w : Word n → ℝ) :
    Same w (law n 0) ↔ w = law n (mean w parity) := by
  have same (t : ℝ) : Same (law n t) (law n 0) := by
    intro i x hi
    rw [law_omission _ i x hi, law_omission _ i x hi]
  constructor
  · intro h
    have hh : Same w (law n (mean w parity)) := by
      intro i x hi
      exact (h i x hi).trans ((same _ i x hi).symm)
    exact parity_recovers hh (law_mean hn _).symm
  · intro h
    exact h.symm ▸ same (mean w parity)
end
end R2D207.Catalogs
