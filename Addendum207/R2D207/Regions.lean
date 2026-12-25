import R2D207.States

/-! # Exact regions for the two means, with and without common smaller records -/
namespace R2D207.Regions
open R2D207.Catalogs R2D207.States
open Finset hiding diag
set_option autoImplicit false
noncomputable section
variable {n : ℕ} {K : Kernel n} {t f : ℝ}

/-- Test the unit disk by an arbitrary pair of real coefficients. -/
theorem support {s u v : ℝ} (hs : 0 ≤ s) (h : u^2+v^2 ≤ s^2) (r q : ℝ) :
    2*(r*u+q*v) ≤ (1+r^2+q^2)*s := by
  rcases hs.eq_or_lt with e|e
  · have hu : u = 0 := by nlinarith [sq_nonneg v]
    have hv : v = 0 := by nlinarith [sq_nonneg u]
    simp [hu,hv,← e]
  · apply le_of_mul_le_mul_right _ e
    nlinarith only [h,sq_nonneg (r*s-u),sq_nonneg (q*s-v)]

theorem local_support {a b c p : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hc : c^2 ≤ a*b)
    (hp : p^2 = 1) (r q : ℝ) :
    2*(r*(p*(a-b))+q*(2*c)) ≤ (1+r^2+q^2)*(a+b) := by
  apply support (add_nonneg ha hb)
  rw [mul_pow p, hp]
  nlinarith

theorem parity_bound (h : State K) : (parMean K)^2 ≤ 1 := by
  have b (x : Word n) : -(diag K x) ≤ diag K x * parity x ∧
      diag K x * parity x ≤ diag K x := by
    have h0 : 0 ≤ diag K x := (entries h x x).1
    rcases parity_sign x with e|e <;> rw [e] <;> constructor <;> linarith
  have hl := sum_le_sum (s := univ) (fun x _ => (b x).1)
  have hu := sum_le_sum (s := univ) (fun x _ => (b x).2)
  rw [sum_neg_distrib,h.trace] at hl
  rw [h.trace] at hu
  unfold parMean mean
  nlinarith

theorem bound (h : State K) (r q : ℝ) :
    2*(r*(parMean K - ∑ x : Word n, parity x * diag K xᶜ) + q*(2*flipMean K))
      ≤ (1+r^2+q^2)*2 := by
  have p (x : Word n) :=
    local_support (entries h x xᶜ).1 (entries h x xᶜ).2.1 (entries h x xᶜ).2.2
      (parity_sq x) r q
  have ht := sum_le_sum (s := univ) (fun x _ => p x)
  have hsum : (∑ x : Word n, (K x x + K xᶜ xᶜ)) = 2 := by
    change (∑ x : Word n, (diag K x + diag K xᶜ)) = 2
    rw [sum_add_distrib, sum_compl (diag K),h.trace]
    norm_num
  have hdiff : (∑ x : Word n, parity x * (K x x-K xᶜ xᶜ)) =
      parMean K - ∑ x : Word n, parity x * diag K xᶜ := by
    simp only [parMean,mean,diag,mul_sub,sum_sub_distrib]
    congr 1
    exact sum_congr rfl fun x _ => mul_comm _ _
  rw [← mul_sum, sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,
    ← mul_sum,hsum,hdiff] at ht
  exact ht

theorem flip_bound (h : State K) : flipMean K ^ 2 ≤ 1 := by
  have hu := bound h 0 1
  have hl := bound h 0 (-1)
  norm_num at hu hl
  nlinarith

theorem disk (h : State K) (hn : (-1:ℝ)^n = -1) :
    parMean K ^ 2 + flipMean K ^ 2 ≤ 1 := by
  have hc : (∑ x : Word n, parity x * diag K xᶜ) = -parMean K := by
    rw [← sum_compl (fun x => parity x * diag K xᶜ)]
    simp only [compl_compl,parity_compl,hn,neg_one_mul,neg_mul,sum_neg_distrib]
    simp [parMean,mean,mul_comm]
  have ht := bound h (parMean K) (flipMean K)
  rw [hc] at ht
  linarith


def Attained (n : ℕ) (t f : ℝ) : Prop :=
  ∃ K : Kernel n, State K ∧ Flat K ∧ parMean K = t ∧ flipMean K = f

theorem odd_iff (h0 : 0 < n) (hn : (-1:ℝ)^n = -1) :
    Attained n t f ↔ t^2 + f^2 ≤ 1 := by
  constructor
  · rintro ⟨K,h,_,rfl,rfl⟩
    exact disk h hn
  intro hd
  let c := fun _ : Word n => f / mass n
  have hc (x : Word n) : c x ^2 ≤ law n t x * law n t xᶜ := by
    simp only [c,law,parity_compl,hn,div_pow,div_mul_div_comm,← sq]
    apply div_le_div_of_nonneg_right _ (sq_nonneg _)
    rcases parity_sign x with e|e <;> rw [e] <;> linarith
  refine ⟨sparse (law n t) c,
    sparse_state h0 (law_nonnegative (by linarith [sq_nonneg f])) (fun _ => rfl)
      hc (law_sum h0 t), sparse_flat t c,?_,?_⟩
  · rw [parMean,sparse_diag h0,law_mean h0]
  · rw [sparse_flip h0, sum_const_word]
    field_simp [(mass_pos n).ne']

theorem even_iff (h0 : 0 < n) (hn : (-1:ℝ)^n = 1) :
    Attained n t f ↔ t^2 ≤ 1 ∧ f^2 ≤ 1 := by
  constructor
  · rintro ⟨K,h,_,rfl,rfl⟩
    exact ⟨parity_bound h,flip_bound h⟩
  rintro ⟨ht,hf⟩
  let c := fun x => f * law n t x
  have hw (x : Word n) : law n t xᶜ = law n t x := by rw [law,law,parity_compl,hn,one_mul]
  have hc (x : Word n) : c x ^2 ≤ law n t x * law n t xᶜ := by
    rw [hw,← sq]
    unfold c
    rw [mul_pow]
    exact mul_le_of_le_one_left (sq_nonneg _) hf
  refine ⟨sparse (law n t) c, sparse_state h0 (law_nonnegative ht)
    (fun x => by simp [c,hw]) hc (law_sum h0 t), sparse_flat t c, ?_, ?_⟩
  · rw [parMean,sparse_diag h0,law_mean h0]
  · rw [sparse_flip h0]
    simp only [c,← mul_sum,law_sum h0,mul_one]

def spread (t f : ℝ) := (1-t^2)+(1-f^2)

theorem odd_minimum (h0 : 0 < n) (hn : (-1:ℝ)^n = -1) :
    (∀ t f, Attained n t f → 1 ≤ spread t f) ∧
    Attained n 1 0 ∧ spread 1 0 = 1 := by
  refine ⟨fun t f h => ?_,(odd_iff h0 hn).mpr (by norm_num),by norm_num [spread]⟩
  unfold spread
  linarith [(odd_iff h0 hn).mp h]

theorem even_minimum (h0 : 0 < n) (hn : (-1:ℝ)^n = 1) :
    (∀ t f, Attained n t f → 0 ≤ spread t f) ∧
    Attained n 1 1 ∧ spread 1 1 = 0 := by
  refine ⟨fun t f h => ?_,(even_iff h0 hn).mpr (by norm_num),by norm_num [spread]⟩
  obtain ⟨a,b⟩ := (even_iff h0 hn).mp h
  unfold spread
  linarith

theorem three_and_four : (¬ Attained 3 1 1) ∧ Attained 4 1 1 := by
  rw [odd_iff (n:=3) (by decide) (by norm_num), even_iff (n:=4) (by decide) (by norm_num)]
  norm_num

end
end R2D207.Regions
