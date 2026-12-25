import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! # A shell label and the record at the other shells

The ambient type at i specifies its available labels. A tuple in Ω is
counted once, irrespective of how many deeper continuations it admits.
The projection keeps exactly the other labels. -/
namespace R2D208.Cuts
open Finset Function
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {I : Type*} {X : I → Type*}

abbrev Tuple (X : I → Type*) := (i : I) → X i

def rest (i : I) (x : Tuple X) : (j : {j : I // j ≠ i}) → X j.1 :=
  fun j => x j.1

def W (Ω : Finset (Tuple X)) (i : I) := (Ω.image (rest i)).card

theorem W_pos {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (i : I) : 0 < W Ω i :=
  card_pos.mpr (h.image _)

theorem sum_fibers (Ω : Finset (Tuple X)) (i : I) :
    Ω.card = ∑ y ∈ Ω.image (rest i), (Ω.filter fun x => rest i x = y).card :=
  card_eq_sum_card_fiberwise fun _ hx => mem_image_of_mem _ hx

theorem split_injective (i : I) :
    Injective (fun x : Tuple X => (x i, rest i x)) := by
  intro x y h
  have h₁ : x i = y i := congrArg Prod.fst h
  have h₂ : rest i x = rest i y := congrArg Prod.snd h
  funext j
  by_cases hj : j = i
  · exact hj.symm ▸ h₁
  · exact congrFun h₂ ⟨j,hj⟩

variable [∀ i, Fintype (X i)]

def n (X : I → Type*) [∀ i, Fintype (X i)] (i : I) := Fintype.card (X i)

theorem n_pos {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (i : I) : 0 < n X i := by
  obtain ⟨x,_⟩ := h
  exact Fintype.card_pos_iff.mpr ⟨x i⟩

theorem split_subset (Ω : Finset (Tuple X)) (i : I) :
    Ω.image (fun x => (x i, rest i x)) ⊆ (univ : Finset (X i)) ×ˢ Ω.image (rest i) := by
  intro p hp
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hp
  exact mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩

theorem card_bound (Ω : Finset (Tuple X)) (i : I) :
    Ω.card ≤ n X i * W Ω i := by
  have h := card_le_card (split_subset Ω i)
  rwa [card_image_of_injective _ (split_injective i), card_product, card_univ] at h

variable [DecidableEq I]

omit [∀ i, Fintype (X i)] in
theorem update_rest (i : I) (x : Tuple X) (a : X i) :
    rest i (update x i a) = rest i x :=
  funext fun j => update_of_ne j.property _ _

omit [∀ i, Fintype (X i)] in
theorem W_eq_of_repair {Ω Γ : Finset (Tuple X)} (i : I) (h : Ω ⊆ Γ)
    (hr : ∀ x ∈ Γ, ∃ a : X i, update x i a ∈ Ω) : W Ω i = W Γ i := by
  unfold W
  congr 1
  apply Subset.antisymm (image_mono _ h)
  intro y hy
  obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
  obtain ⟨a,ha⟩ := hr x hx
  exact mem_image.mpr ⟨_,ha,update_rest i x a⟩

theorem card_eq_iff (Ω : Finset (Tuple X)) (i : I) :
    Ω.card = n X i * W Ω i ↔ ∀ x ∈ Ω, ∀ a : X i, update x i a ∈ Ω := by
  constructor
  · intro h x hx a
    have hall := eq_of_subset_of_card_le (split_subset Ω i) (by
      rw [card_product, card_univ, card_image_of_injective _ (split_injective i)]
      exact h.ge)
    have hp : (a,rest i x) ∈ (univ : Finset (X i)) ×ˢ Ω.image (rest i) :=
      mem_product.mpr ⟨mem_univ _,mem_image_of_mem _ hx⟩
    rw [← hall] at hp
    obtain ⟨y,hy,he⟩ := mem_image.mp hp
    have : y = update x i a := split_injective i (by
      simp only [update_self,update_rest]
      exact he)
    rwa [← this]
  · intro h
    have he := Subset.antisymm (split_subset Ω i) (by
      intro p hp
      obtain ⟨a,y⟩ := p
      obtain ⟨x,hx,rfl⟩ := mem_image.mp (mem_product.mp hp).2
      exact mem_image.mpr ⟨update x i a,h x hx a,by simp only [update_self, update_rest]⟩)
    have hc := congrArg Finset.card he
    rwa [card_image_of_injective _ (split_injective i),card_product,card_univ] at hc

theorem all_substitutions [Fintype I] {Ω : Finset (Tuple X)} (h : Ω.Nonempty) :
    (∀ i, Ω.card = n X i * W Ω i) ↔ Ω = univ := by
  constructor
  · intro hc
    apply eq_univ_of_forall
    intro y
    have extend (s : Finset I) : ∃ x ∈ Ω, ∀ j ∈ s, x j = y j := by
      induction s using Finset.induction_on with
      | empty =>
        obtain ⟨x,hx⟩ := h
        exact ⟨x,hx,by simp⟩
      | @insert i s hi ih =>
        obtain ⟨x,hx,hagree⟩ := ih
        refine ⟨update x i (y i),(card_eq_iff Ω i).mp (hc i) x hx _,?_⟩
        intro j hj
        rcases mem_insert.mp hj with rfl | hj
        · exact update_self _ _ _
        · rw [update_of_ne (show j ≠ i from fun e => hi (e ▸ hj)), hagree j hj]
    obtain ⟨x,hx,hxy⟩ := extend univ
    exact (funext fun j => hxy j (mem_univ _)) ▸ hx
  · rintro rfl i
    exact (card_eq_iff _ _).mpr fun _ _ _ => mem_univ _

section Weights
omit [DecidableEq I]

omit [∀ i, Fintype (X i)] in
def K (Ω : Finset (Tuple X)) (i : I) : ℝ := (Ω.card : ℝ) / W Ω i

def fraction (Ω : Finset (Tuple X)) (i : I) : ℝ :=
  (Ω.card : ℝ) / (n X i * (W Ω i : ℝ))

theorem fraction_pos {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (i : I) :
    0 < fraction Ω i :=
  div_pos (by exact_mod_cast card_pos.mpr h)
    (mul_pos (by exact_mod_cast n_pos h i) (by exact_mod_cast W_pos h i))

theorem fraction_le_one {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (i : I) :
    fraction Ω i ≤ 1 := by
  apply (div_le_one (mul_pos (by exact_mod_cast n_pos h i)
    (by exact_mod_cast W_pos h i))).mpr
  exact_mod_cast card_bound Ω i

theorem cut_factor {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (i : I) :
    K Ω i = fraction Ω i * n X i := by
  have hn : (n X i : ℝ) ≠ 0 := by exact_mod_cast (n_pos h i).ne'
  unfold K fraction
  rw [← div_div, div_right_comm, div_mul_cancel₀ _ hn]

theorem fraction_one {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (i : I) :
    fraction Ω i = 1 ↔ Ω.card = n X i * W Ω i := by
  have hp : (0:ℝ) < (n X i : ℝ) * W Ω i :=
    mul_pos (by exact_mod_cast n_pos h i) (by exact_mod_cast W_pos h i)
  unfold fraction
  rw [div_eq_iff hp.ne',one_mul]
  norm_cast

theorem calibration {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (b : ℝ) :
    (∀ i, K Ω i = b * n X i) ↔ ∀ i, fraction Ω i = b := by
  apply forall_congr'
  intro i
  rw [cut_factor h, mul_left_inj' (by exact_mod_cast (n_pos h i).ne' : (n X i : ℝ) ≠ 0)]

theorem one_calibration [Nonempty I] {Ω : Finset (Tuple X)} (h : Ω.Nonempty) :
    (∃ b : ℝ, 0 < b ∧ ∀ i, K Ω i = b * n X i) ↔
      ∀ i j, fraction Ω i = fraction Ω j := by
  constructor
  · rintro ⟨b,_,hb⟩ i j
    exact ((calibration h b).mp hb i).trans ((calibration h b).mp hb j).symm
  · intro hpair
    obtain ⟨i⟩ := ‹Nonempty I›
    exact ⟨fraction Ω i,fraction_pos h i,(calibration h _).mpr fun j => hpair j i⟩

end Weights

theorem calibrated_univ [Fintype I] {Ω : Finset (Tuple X)} (h : Ω.Nonempty) :
    (∀ i, K Ω i = n X i) ↔ Ω = univ := by
  rw [← all_substitutions h]
  apply forall_congr'
  intro i
  rw [← fraction_one h,cut_factor h]
  have hn : (n X i : ℝ) ≠ 0 := by exact_mod_cast (n_pos h i).ne'
  simpa using (mul_left_inj' hn : fraction Ω i * n X i = 1 * n X i ↔ fraction Ω i = 1)

section Normalized
omit [∀ i, Fintype (X i)] [DecidableEq I]
variable [Fintype I] [Nonempty I]

def Z (Ω : Finset (Tuple X)) : ℝ := ∑ i, (W Ω i : ℝ)
def step (Ω : Finset (Tuple X)) (i : I) : ℝ := W Ω i / Z Ω

theorem Z_pos {Ω : Finset (Tuple X)} (h : Ω.Nonempty) : 0 < Z Ω :=
  sum_pos (fun i _ => by exact_mod_cast W_pos h i) univ_nonempty

theorem normalized {Ω : Finset (Tuple X)} (h : Ω.Nonempty) : ∑ i, step Ω i = 1 := by
  simp only [step,div_eq_mul_inv, ← sum_mul]
  exact mul_inv_cancel₀ (Z_pos h).ne'

omit [Nonempty I] in
theorem conserved {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (i : I) :
    K Ω i * step Ω i = Ω.card / Z Ω := by
  have hw : (W Ω i : ℝ) ≠ 0 := by exact_mod_cast (W_pos h i).ne'
  rw [K,step,← mul_div_assoc,div_mul_cancel₀ _ hw]

end Normalized

omit [DecidableEq I] in
theorem shell_step [Fintype I] {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (i : I) :
    n X i * step Ω i = Ω.card / (Z Ω * fraction Ω i) := by
  rw [← div_div, ← conserved h i,cut_factor h]
  field_simp [(fraction_pos h i).ne']
  ring

omit [DecidableEq I] in
theorem same_shell_step [Fintype I] [Nonempty I]
    {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (i j : I) :
    n X i * step Ω i = n X j * step Ω j ↔ fraction Ω i = fraction Ω j := by
  have hc : (Ω.card : ℝ) ≠ 0 := by exact_mod_cast (card_pos.mpr h).ne'
  rw [shell_step h i,shell_step h j,div_eq_mul_inv, div_eq_mul_inv,mul_right_inj' hc, inv_inj, mul_right_inj' (Z_pos h).ne']

end
end R2D208.Cuts
