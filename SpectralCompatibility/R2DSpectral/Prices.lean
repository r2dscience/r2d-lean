import Mathlib.Analysis.SpecialFunctions.Log.Base

/-!
# The logarithmic reading of distinguishable alternatives

A tag is readable at every site. The multiplicities of the alternatives
therefore add before the logarithm is taken. All statements about a price
use nonempty alternatives. Prices are normalized by default, and the last
three lemmas restore the geometric factor.
-/

namespace R2DSpectral.Prices

noncomputable section

variable {ι : Type*} [Fintype ι]

/-- Normalized base-two log of the sum of branch multiplicities. -/
def tagged (f : ι → ℝ) : ℝ := Real.logb 2 (∑ i, (2 : ℝ) ^ f i)

private theorem total_pos [Nonempty ι] (f : ι → ℝ) :
    0 < ∑ i, (2 : ℝ) ^ f i :=
  Finset.sum_pos (fun i _ => Real.rpow_pos_of_pos zero_lt_two (f i)) Finset.univ_nonempty

theorem le_tagged (f : ι → ℝ) (i : ι) : f i ≤ tagged f := by
  letI : Nonempty ι := ⟨i⟩
  apply (Real.le_logb_iff_rpow_le one_lt_two (total_pos f)).mpr
  exact Finset.single_le_sum
    (fun j _ => (Real.rpow_pos_of_pos zero_lt_two (f j)).le) (Finset.mem_univ i)

theorem tagged_mono [Nonempty ι] {f g : ι → ℝ} (h : ∀ i, f i ≤ g i) :
    tagged f ≤ tagged g := by
  apply Real.logb_le_logb_of_le one_lt_two (total_pos f)
  exact Finset.sum_le_sum (fun i _ => Real.rpow_le_rpow_of_exponent_le one_le_two (h i))

theorem tagged_add_const [Nonempty ι] (f : ι → ℝ) (c : ℝ) :
    tagged (fun i => f i + c) = tagged f + c := by
  unfold tagged
  simp only [Real.rpow_add (show (0 : ℝ) < 2 from zero_lt_two), ← Finset.sum_mul]
  rw [Real.logb_mul (total_pos f).ne' (Real.rpow_pos_of_pos zero_lt_two c).ne',
    Real.logb_rpow zero_lt_two one_lt_two.ne']

theorem tagged_const [Nonempty ι] (c : ℝ) :
    tagged (fun _ : ι => c) = c + Real.logb 2 (Fintype.card ι) := by
  have h := tagged_add_const (fun _ : ι => 0) c
  simpa [tagged, add_comm] using h

theorem tagged_le [Nonempty ι] (f : ι → ℝ) (c : ℝ) (h : ∀ i, f i ≤ c) :
    tagged f ≤ c + Real.logb 2 (Fintype.card ι) :=
  (tagged_mono (g := fun _ => c) h).trans_eq (tagged_const c)

/-- Independent choices of tagged families add logarithmic prices. -/
theorem tagged_prod {κ : Type*} [Fintype κ] [Nonempty ι] [Nonempty κ]
    (f : ι → ℝ) (g : κ → ℝ) :
    tagged (fun p : ι × κ => f p.1 + g p.2) = tagged f + tagged g := by
  unfold tagged
  rw [← Real.logb_mul (total_pos f).ne' (total_pos g).ne', Fintype.sum_prod_type, Finset.sum_mul]
  simp only [Real.rpow_add (show (0 : ℝ) < 2 from zero_lt_two), Finset.mul_sum]

/-- Unnormalized reading at a geometric scale δ. -/
def price (δ : ℝ) (f : ι → ℝ) : ℝ := δ * tagged (fun i => f i / δ)

theorem price_scaled (δ : ℝ) (hδ : 0 < δ) (f : ι → ℝ) :
    price δ (fun i => δ * f i) = δ * tagged f := by
  simp only [price, mul_div_cancel_left₀ _ hδ.ne']

theorem le_price (δ : ℝ) (hδ : 0 < δ) (f : ι → ℝ) (i : ι) : f i ≤ price δ f := by
  rw [price, mul_comm]
  exact (div_le_iff₀ hδ).mp (le_tagged (fun j => f j / δ) i)

theorem price_le [Nonempty ι] (δ : ℝ) (hδ : 0 < δ) (f : ι → ℝ)
    (c : ℝ) (h : ∀ i, f i ≤ c) : price δ f ≤ c + δ * Real.logb 2 (Fintype.card ι) := by
  have h' := tagged_le (fun i => f i / δ) (c / δ)
    (fun i => div_le_div_of_nonneg_right (h i) hδ.le)
  have hh := mul_le_mul_of_nonneg_left h' hδ.le
  rwa [mul_add, mul_div_cancel₀ _ hδ.ne'] at hh

end

end R2DSpectral.Prices

