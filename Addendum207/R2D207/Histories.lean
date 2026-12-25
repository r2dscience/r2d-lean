import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Powerset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Histories, retained words and the coincidence of two totals

Two named peers break agreement. The other r peers leave it intact. A
history chooses one of these 2+r peers at each of k returns. A word is the
set of return positions at which agreement is broken. The second comparison
counts every attainable word once, regardless of its fiber size.
-/
namespace R2D207.Histories
open Finset
set_option autoImplicit false

abbrev Peer (r : ℕ) := Fin 2 ⊕ Fin r
abbrev History (r k : ℕ) := Fin k → Peer r
abbrev Word (k : ℕ) := Finset (Fin k)

def record {r k : ℕ} (h : History r k) : Word k :=
  univ.filter fun i => (h i).isLeft

def words (r k : ℕ) : Finset (Word k) := (univ : Finset (History r k)).image record

def fiber (r : ℕ) {k : ℕ} (w : Word k) : Finset (History r k) :=
  univ.filter fun h => record h = w

theorem history_count (r k : ℕ) : Fintype.card (History r k) = (2+r)^k := by
  simp [History, Peer, Fintype.card_fun]

/-- All positions with a given mark have the same list of eligible peers. -/
def eligible (r : ℕ) {k : ℕ} (w : Word k) (i : Fin k) : Finset (Peer r) :=
  if i ∈ w then univ.image Sum.inl else univ.image Sum.inr

theorem eligible_count (r : ℕ) {k : ℕ} (w : Word k) (i : Fin k) :
    (eligible r w i).card = if i ∈ w then 2 else r := by
  unfold eligible
  split <;> simp [card_image_of_injective, Sum.inl_injective, Sum.inr_injective]

theorem fiber_product (r : ℕ) {k : ℕ} (w : Word k) :
    fiber r w = Fintype.piFinset (eligible r w) := by
  ext h
  simp only [fiber, mem_filter, mem_univ, true_and, Fintype.mem_piFinset]
  rw [Finset.ext_iff]
  apply forall_congr'
  intro i
  by_cases hi : i ∈ w <;> cases he : h i <;> simp [record, eligible, hi, he]

theorem fiber_count (r : ℕ) {k : ℕ} (w : Word k) :
    (fiber r w).card = 2^w.card * r^(k-w.card) := by
  rw [fiber_product, Fintype.card_piFinset]
  simp_rw [eligible_count]
  rw [← prod_mul_prod_compl w]
  have he : (∏ i ∈ w, if i ∈ w then 2 else r) = ∏ _i ∈ w, (2 : ℕ) :=
    prod_congr rfl fun i hi => if_pos hi
  have hf : (∏ i ∈ wᶜ, if i ∈ w then 2 else r) = ∏ _i ∈ wᶜ, r :=
    prod_congr rfl fun i hi => if_neg (mem_compl.mp hi)
  rw [he,hf,prod_const,prod_const,card_compl,Fintype.card_fin]

theorem two_peers (k : ℕ) : words 0 k = {univ} := by
  have uniq (h : History 0 k) : record h = univ := by
    ext i
    cases hi : h i with
    | inl a => simp [record, hi]
    | inr b => exact Fin.elim0 b
  ext w
  rw [words, mem_image, mem_singleton]
  constructor
  · rintro ⟨h, _, rfl⟩
    exact uniq h
  · intro hw
    exact ⟨fun _ => Sum.inl 0,mem_univ _,(uniq _).trans hw.symm⟩

theorem all_words (r k : ℕ) (hr : 0 < r) : words r k = univ := by
  ext w
  have hw : 0 < (fiber r w).card := by rw [fiber_count]; positivity
  obtain ⟨h,hh⟩ := card_pos.mp hw
  exact iff_of_true (mem_image.mpr ⟨h,mem_univ _,(mem_filter.mp hh).2⟩) (mem_univ _)

theorem word_count (r k : ℕ) (hr : 0 < r) : (words r k).card = 2^k := by
  rw [all_words r k hr]
  change (univ : Finset (Fin k)).powerset.card = 2^k
  rw [card_powerset,card_univ,Fintype.card_fin]

/-- Each distinct retained word contributes one mark to its total. -/
def level (r k j : ℕ) : Finset (Word k) := (words r k).filter fun w => w.card = j

theorem level_count (r k j : ℕ) (hr : 0 < r) : (level r k j).card = k.choose j := by
  have e : level r k j = powersetCard j (univ : Finset (Fin k)) := by
    ext w
    simp [level, all_words r k hr]
  rw [e,card_powersetCard,card_univ,Fintype.card_fin]

def collisions (r k : ℕ) : Finset (Word k × Word k) :=
  (words r k ×ˢ words r k).filter fun pair => pair.1.card = pair.2.card

theorem collisions_by_level (r k : ℕ) :
    (collisions r k).card = ∑ j ∈ range (k+1), (level r k j).card^2 := by
  have hb : Set.MapsTo (fun pair : Word k × Word k => pair.1.card)
      ↑(collisions r k) ↑(range (k+1)) := by
    intro pair _
    exact mem_range.mpr (Nat.lt_succ_of_le (by simpa using card_le_univ pair.1))
  rw [card_eq_sum_card_fiberwise hb]
  apply sum_congr rfl
  intro j _
  have he : ((collisions r k).filter fun pair => pair.1.card = j) =
      level r k j ×ˢ level r k j := by
    ext pair
    simp only [collisions, level, mem_filter, mem_product]
    constructor
    · rintro ⟨⟨⟨hp,hq⟩,he⟩,hj⟩
      exact ⟨⟨hp,hj⟩,hq,he.symm.trans hj⟩
    · rintro ⟨⟨hp,hj⟩,hq,hl⟩
      exact ⟨⟨⟨hp,hq⟩,hj.trans hl.symm⟩,hj⟩
  rw [he,card_product,sq]

theorem vandermonde (k : ℕ) :
    (∑ j ∈ range (k+1), (k.choose j)^2) = (2*k).choose k := by
  rw [two_mul, Nat.add_choose_eq, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  apply sum_congr rfl
  intro j hj
  rw [Nat.choose_symm (Nat.le_of_lt_succ (mem_range.mp hj)),sq]

theorem collision_count (r k : ℕ) (hr : 0 < r) :
    (collisions r k).card = (2*k).choose k := by
  rw [collisions_by_level, ← vandermonde]
  exact sum_congr rfl fun j _ => congrArg (· ^ 2) (level_count r k j hr)

theorem pair_count (r k : ℕ) (hr : 0 < r) :
    (words r k ×ˢ words r k).card = 4^k := by
  rw [card_product,word_count r k hr,← mul_pow]
  norm_num

noncomputable def meanExtensions (r k : ℕ) : ℝ :=
  (Fintype.card (History r k) : ℝ) / (words r k).card

noncomputable def collisionFraction (r k : ℕ) : ℝ :=
  ((collisions r k).card : ℝ) / (words r k ×ˢ words r k).card

noncomputable def coefficient (r k : ℕ) : ℝ :=
  1 / ((k : ℝ) * (collisionFraction r k)^2)

theorem extension_ratio (r k : ℕ) (hr : 0 < r) :
    meanExtensions r k = ((2+(r : ℝ))/2)^k := by
  rw [meanExtensions, history_count, word_count r k hr, div_pow]
  push_cast
  rfl

theorem collision_fraction (r k : ℕ) (hr : 0 < r) :
    collisionFraction r k = ((2*k).choose k : ℝ) / 4^k := by
  rw [collisionFraction, collision_count r k hr, pair_count r k hr]
  push_cast
  rfl

theorem coefficient_formula (r k : ℕ) (hr : 0 < r) :
    coefficient r k = (16 : ℝ)^k / (k * ((2*k).choose k : ℝ)^2) := by
  rw [coefficient,collision_fraction r k hr,div_pow,← pow_mul,mul_comm k 2,pow_mul]
  norm_num [← mul_div_assoc,div_div_eq_mul_div]

theorem three_and_four (k : ℕ) (hk : 0 < k) :
    coefficient 1 k = coefficient 2 k ∧
    meanExtensions 1 k = (3/2 : ℝ)^k ∧ meanExtensions 2 k = (2 : ℝ)^k ∧
    meanExtensions 1 k < meanExtensions 2 k := by
  rw [coefficient_formula 1 k (by decide),coefficient_formula 2 k (by decide),
    extension_ratio 1 k (by decide),extension_ratio 2 k (by decide)]
  norm_num
  exact pow_lt_pow_left₀ (by norm_num) (by norm_num) hk.ne'

end R2D207.Histories
