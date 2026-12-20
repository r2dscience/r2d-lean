import R2DPartI.Boundary
import R2DPartI.Compatibility
import R2DPartI.Realization

/-!
# What follows from possible counts before the realization postulates?

The two finite observation domains below may be chosen freely. There is no
time order, sampling mechanism, conservation law or bound on repetitions in
the bare definition. That scope matters to the converse proved here.
-/

set_option autoImplicit false
noncomputable section
open scoped Classical

namespace R2D.PartI.Support
variable {X M : Type} [Fintype M]

/-- Formal indices for a proposed histogram. -/
abbrev Tokens (v : M → ℕ) := (i : M) × Fin (v i)

theorem token_count (v : M → ℕ) (i : M) :
    fiberCount (fun t : Tokens v => t.fst) i = v i := by
  let e : {t : Tokens v // t.fst = i} ≃ Fin (v i) :=
    { toFun := fun ⟨⟨j, k⟩, h⟩ => (show j = i from h) ▸ k
      invFun := fun k => ⟨⟨i, k⟩, rfl⟩
      left_inv := by
        rintro ⟨⟨j, k⟩, h⟩
        change j = i at h
        subst j
        rfl
      right_inv := fun _ => rfl }
  rw [fiberCount, Fintype.card_congr e, Fintype.card_fin]

variable [Fintype X] (B : Boundary X M)

theorem assign (v : M → ℕ) (h : ∀ i, 0 < v i → 0 < B.W i) :
    ∃ f : Tokens v → B.Micro, fiberCount (B.classify ∘ f) = v := by
  have valid (t : Tokens v) : ∃ μ, B.classify μ = t.fst :=
    (B.W_positive_iff t.fst).mp (h t.fst (Nat.zero_lt_of_lt t.snd.isLt))
  let f := fun t => Classical.choose (valid t)
  have eq : B.classify ∘ f = fun t => t.fst :=
    funext fun t => Classical.choose_spec (valid t)
  exact ⟨f, by rw [eq]; exact funext (token_count v)⟩

/-- Finite counts alone allow every pair of histograms on the native support
when their index domains can be chosen. This is a representation theorem,
not a prediction about which histograms will be physically observed. -/
theorem histograms_iff (v c : M → ℕ) :
    (∃ r : B.Realization (Tokens v) (Tokens c), r.nu = v ∧ r.occupancy = c) ↔
    (∀ i, 0 < v i ∨ 0 < c i → 0 < B.W i) := by
  constructor
  · rintro ⟨r, hv, hc⟩ i (h | h)
    · exact r.nu_requires_possible i (hv.symm ▸ h)
    · exact r.occupancy_requires_possible i (hc.symm ▸ h)
  · intro h
    obtain ⟨f, hf⟩ := assign B v (fun i hi => h i (Or.inl hi))
    obtain ⟨g, hg⟩ := assign B c (fun i hi => h i (Or.inr hi))
    exact ⟨⟨f, g⟩, hf, hg⟩

omit [Fintype M] [Fintype X] in
/-- On positive occupancies the logarithmic reading preserves the entire
set of maximizers, including ties. -/
theorem mode_log {E C : Type} [Fintype C] (r : B.Realization E C)
    (positive : ∀ j, 0 < r.occupancy j) (i : M) :
    r.mode i ↔ ∀ j, Real.log (r.occupancy j) ≤ Real.log (r.occupancy i) := by
  unfold Boundary.Realization.mode
  exact forall_congr' fun j =>
    (Nat.cast_le (α := ℝ)).symm.trans
      (Real.log_le_log_iff (Nat.cast_pos.mpr (positive j)) (Nat.cast_pos.mpr (positive i))).symm

/-! ## Conditional statements. These require assumptions beyond support. -/

omit [Fintype M] in
/-- T7 and postulates 1 and 2 combined at two actual compatible fibers.
P1's entire log error passes through to the occupancy prediction. -/
theorem occupancy_from_counts {U E C : Type} [Fintype U] [Fintype E] [Fintype C]
    (D : M → U → Prop) (r : B.Realization E C) (i k : M)
    (ei : 0 < Compatibility.conditional D i) (ek : 0 < Compatibility.conditional D k)
    (ni : 0 < r.nu i) (nk : 0 < r.nu k)
    (ci : 0 < r.occupancy i) (ck : 0 < r.occupancy k)
    (retention ε : ℝ)
    (p₁ : Realization.Proportional (Real.log ((r.nu k : ℝ) / r.nu i))
      (Real.log (B.W k) - Real.log (B.W i)) ε)
    (p₂ : Realization.BiasedOccupancy (Real.log ((r.occupancy k : ℝ) / r.occupancy i))
      (Real.log ((r.nu k : ℝ) / r.nu i))
      (Realization.asymmetry (Compatibility.possibility D B k -
        Compatibility.possibility D B i) retention)) :
    let q := (Compatibility.conditional D k : ℝ) / Compatibility.conditional D i
    let y := (r.occupancy k : ℝ) / r.occupancy i
    q * Real.exp (-retention) * Real.exp (-ε) ≤ y ∧
      y ≤ q * Real.exp (-retention) * Real.exp ε := by
  have dir := Compatibility.direction D B i k (r.nu_requires_possible i ni)
    (r.nu_requires_possible k nk) ei ek
  exact Realization.occupancy_ratio_bounds
    (div_pos (Nat.cast_pos.mpr ck) (Nat.cast_pos.mpr ci))
    (div_pos (Nat.cast_pos.mpr ek) (Nat.cast_pos.mpr ei)) dir p₁ p₂

/-- Appendix B.17. The value of the product follows from arithmetic. -/
theorem five_each : Realization.factor 5 5 * Realization.factor 5 5 = 25 / 36 := by
  norm_num [Realization.factor]

/-- Appendix B.17–18. The interpretation of that number as efficiency
and the background reading are separate hypotheses, P3 and P5. -/
theorem background_example {η before after : ℝ}
    (hb : 0 < before) (ha : 0 < after)
    (p₃ : Realization.FiniteEfficiency η 5 5)
    (p₅ : Realization.SecondLaw (Real.log (after / before)) η) :
    η = 25 / 36 ∧ -Real.log η = Real.log (36 / 25) ∧ after / before = 36 / 25 := by
  have he : η = 25 / 36 := Eq.trans p₃ five_each
  have hl : -Real.log η = Real.log (36 / 25) := by rw [← Real.log_inv, he, inv_div]
  exact ⟨he, hl, Real.log_injOn_pos (div_pos ha hb) (by norm_num) (Eq.trans p₅ hl)⟩

end R2D.PartI.Support
