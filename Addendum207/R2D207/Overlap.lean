import Mathlib.Data.Real.Sqrt
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# The comparison of a count with its reversal

Each index labels one reversal pair, with its two members in opposite classes.
The hypotheses on the two lists allow arbitrary nonnegative real weights.
The double sum runs over all ordered pairs of indices, including the diagonal.
-/
namespace R2D207.Overlap
set_option autoImplicit false
noncomputable section

/-- Exchanging a pair and taking an independent product forces its comparison. -/
theorem forced_geometric (h : ℕ → ℕ → ℝ)
    (hn : ∀ a b, 0 ≤ h a b) (hs : ∀ a b, h a b = h b a)
    (hd : ∀ a, h a a = a)
    (hp : ∀ a b c d, h (a*c) (b*d) = h a b * h c d) (a b : ℕ) :
    h a b = Real.sqrt ((a : ℝ) * b) := by
  have e : h a b ^ 2 = (a : ℝ) * b := by
    calc
      _ = h a b * h b a := by rw [← hs a b, sq]
      _ = h (a*b) (b*a) := (hp a b b a).symm
      _ = _ := by rw [Nat.mul_comm b a, hd, Nat.cast_mul]
  rw [← e, Real.sqrt_sq (hn a b)]

/-- The nonnegative geometric comparison for real weights has all three properties. -/
theorem geometric_rule (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) :
    0 ≤ Real.sqrt (a*b) ∧ Real.sqrt (a*b) = Real.sqrt (b*a) ∧
    Real.sqrt (a*a) = a ∧
    Real.sqrt ((a*c)*(b*d)) = Real.sqrt (a*b) * Real.sqrt (c*d) := by
  refine ⟨Real.sqrt_nonneg _, by rw [mul_comm a b], Real.sqrt_mul_self ha, ?_⟩
  rw [show a*c*(b*d) = a*b*(c*d) by ring, Real.sqrt_mul (mul_nonneg ha hb)]

/-- A one-to-one matching count does not multiply for a pair and its exchange. -/
theorem matching_counterexample :
    min ((1:ℕ)*2) (2*1) ≠ min 1 2 * min 2 1 := by decide

variable {ι : Type*} [Fintype ι]

def total (a b : ι → ℝ) := (∑ i, a i) + ∑ i, b i

def imbalance (a b : ι → ℝ) := ((∑ i, a i) - ∑ i, b i) / total a b

def overlap (a b : ι → ℝ) := 2 * (∑ i, Real.sqrt (a i * b i)) / total a b

def signed (a b c : ι → ℝ) := 2 * (∑ i, c i) / total a b

def dispersion (a b : ι → ℝ) :=
  ∑ i, ∑ j, (Real.sqrt (a i * b j) - Real.sqrt (a j * b i)) ^ 2

theorem cell_expansion (a b c d : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hc : 0 ≤ c) (hd : 0 ≤ d) :
    (Real.sqrt (a*d) - Real.sqrt (c*b))^2 =
    a*d+c*b - 2*Real.sqrt (a*b)*Real.sqrt (c*d) := by
  rw [sub_sq, Real.sq_sqrt (mul_nonneg ha hd), Real.sq_sqrt (mul_nonneg hc hb),
    Real.sqrt_mul ha, Real.sqrt_mul hc, Real.sqrt_mul ha, Real.sqrt_mul hc]
  ring

variable {a b : ι → ℝ}

theorem dispersion_nonneg (a b : ι → ℝ) : 0 ≤ dispersion a b :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _

theorem ordered_gap (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    dispersion a b = 2 * ((∑ i, a i) * (∑ i, b i) -
      (∑ i, Real.sqrt (a i * b i)) ^ 2) := by
  unfold dispersion
  simp_rw [fun i j => cell_expansion (a i) (b i) (a j) (b j) (ha i) (hb i) (ha j) (hb j)]
  simp only [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_mul]
  ring

/-- Each off-diagonal unordered pair appears twice in the ordered sum. -/
theorem deficit_identity (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ht : 0 < total a b) :
    1 - imbalance a b ^ 2 - overlap a b ^ 2 =
      2 * dispersion a b / total a b ^ 2 := by
  unfold imbalance overlap
  rw [ordered_gap ha hb]
  field_simp
  unfold total
  ring

theorem overlap_bound (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ht : 0 < total a b) :
    imbalance a b ^ 2 + overlap a b ^ 2 ≤ 1 := by
  have h : 0 ≤ 1 - imbalance a b ^ 2 - overlap a b ^ 2 := by
    rw [deficit_identity ha hb ht]
    exact div_nonneg (mul_nonneg (by norm_num) (dispersion_nonneg _ _)) (sq_nonneg _)
  linarith only [h]

theorem zero_iff_balanced (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) :
    dispersion a b = 0 ↔ ∀ i j, a i * b j = a j * b i := by
  constructor
  · intro hz i j
    have hi := (Finset.sum_eq_zero_iff_of_nonneg
      (fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _)).mp hz i (Finset.mem_univ i)
    have hij := (Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => sq_nonneg _)).mp hi j
      (Finset.mem_univ j)
    have he := sub_eq_zero.mp (sq_eq_zero_iff.mp hij)
    rw [← Real.sq_sqrt (mul_nonneg (ha i) (hb j)), he, Real.sq_sqrt (mul_nonneg (ha j) (hb i))]
  · intro h
    apply Finset.sum_eq_zero
    intro i _
    apply Finset.sum_eq_zero
    intro j _
    rw [h i j, sub_self]
    norm_num

theorem overlap_sharp (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i) (ht : 0 < total a b) :
    imbalance a b ^ 2 + overlap a b ^ 2 = 1 ↔ ∀ i j, a i * b j = a j * b i := by
  rw [← zero_iff_balanced ha hb]
  have h := deficit_identity ha hb ht
  constructor
  · intro he
    have hz : 2 * dispersion a b / total a b ^ 2 = 0 := by linarith only [he, h]
    have hm := (div_eq_zero_iff.mp hz).resolve_right (pow_ne_zero _ ht.ne')
    linarith only [hm]
  · intro hz
    rw [hz,mul_zero,zero_div] at h
    linarith only [h]

theorem uniform_saturation (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ht : 0 < total a b) (hc : ∀ i j, a i = a j) (hd : ∀ i j, b i = b j) :
    imbalance a b ^ 2 + overlap a b ^ 2 = 1 := by
  exact (overlap_sharp ha hb ht).mpr fun i j => by rw [hc i j, hd i j]

theorem signed_abs_le_overlap (ht : 0 < total a b) (c : ι → ℝ)
    (hc : ∀ i, |c i| ≤ Real.sqrt (a i * b i)) :
    |signed a b c| ≤ overlap a b := by
  unfold signed overlap
  rw [abs_div, abs_of_pos ht, abs_mul, abs_of_pos (show (0:ℝ)<2 by norm_num)]
  apply div_le_div_of_nonneg_right _ ht.le
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  exact (Finset.abs_sum_le_sum_abs c Finset.univ).trans (Finset.sum_le_sum fun i _ => hc i)

theorem signed_bound (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ht : 0 < total a b) (c : ι → ℝ) (hc : ∀ i, |c i| ≤ Real.sqrt (a i * b i)) :
    imbalance a b ^ 2 + signed a b c ^ 2 ≤ 1 := by
  have hs := signed_abs_le_overlap ht c hc
  have h2 : signed a b c ^ 2 ≤ overlap a b ^ 2 := by
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) hs 2
  exact (add_le_add le_rfl h2).trans (overlap_bound ha hb ht)

/-- If the only constraint on each signed block is its overlap bound, the
full interval is attained by scaling all blocks by one common factor. -/
theorem signed_range (ht : 0 < total a b) (f : ℝ) :
    (∃ c : ι → ℝ, (∀ i, |c i| ≤ Real.sqrt (a i * b i)) ∧ signed a b c = f) ↔
    |f| ≤ overlap a b := by
  constructor
  · rintro ⟨c, hc, rfl⟩
    exact signed_abs_le_overlap ht c hc
  · intro h
    rcases (le_trans (abs_nonneg f) h).eq_or_lt with ho | ho
    · have hf : f = 0 := abs_eq_zero.mp (le_antisymm (h.trans ho.ge) (abs_nonneg f))
      refine ⟨fun _ => 0, fun _ => by rw [abs_zero]; exact Real.sqrt_nonneg _, ?_⟩
      simp [signed,hf]
    · let k := f / overlap a b
      have hk : |k| ≤ 1 := by
        rw [show k = f / overlap a b from rfl, abs_div, abs_of_pos ho, div_le_iff₀ ho, one_mul]
        exact h
      refine ⟨fun i => k * Real.sqrt (a i * b i), ?_, ?_⟩
      · intro i
        rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
        exact mul_le_of_le_one_left (Real.sqrt_nonneg _) hk
      · unfold signed
        rw [← Finset.mul_sum]
        calc
          _ = k * overlap a b := by unfold overlap; ring
          _ = f := div_mul_cancel₀ f ho.ne'

/-- For weights constant in each class, admissibility under just the block
bounds is equivalent to the disk inequality. -/
theorem uniform_disk_iff (ha : ∀ i, 0 ≤ a i) (hb : ∀ i, 0 ≤ b i)
    (ht : 0 < total a b) (hc : ∀ i j, a i = a j) (hd : ∀ i j, b i = b j) (f : ℝ) :
    (∃ c : ι → ℝ, (∀ i, |c i| ≤ Real.sqrt (a i * b i)) ∧ signed a b c = f) ↔
      imbalance a b ^ 2 + f ^ 2 ≤ 1 := by
  constructor
  · rintro ⟨c, h, rfl⟩
    exact signed_bound ha hb ht c h
  · intro h
    apply (signed_range ht f).mpr
    have hB : 0 ≤ overlap a b :=
      div_nonneg (mul_nonneg (by norm_num)
        (Finset.sum_nonneg fun _ _ => Real.sqrt_nonneg _)) ht.le
    have he := uniform_saturation ha hb ht hc hd
    have h2 : |f| ^ 2 ≤ overlap a b ^ 2 := by rw [sq_abs]; linarith only [he,h]
    exact le_of_sq_le_sq h2 hB

/-- If every reversal mate has the same weight, the normalized overlap over
all labels is one. This applies when reversal preserves the parity class
and weights are constant within each class. -/
theorem preserved_overlap (n : ι → ℝ) (J : ι → ι) (hn : ∀ i, 0 ≤ n i)
    (ht : 0 < ∑ i, n i) (hj : ∀ i, n (J i) = n i) :
    (∑ i, Real.sqrt (n i * n (J i))) / (∑ i, n i) = 1 := by
  have h (i : ι) : Real.sqrt (n i * n (J i)) = n i := by
    rw [hj, Real.sqrt_mul_self (hn i)]
  simp_rw [h]
  exact div_self ht.ne'

end
end R2D207.Overlap
