import R2D189.Counts

/-!
# Counting substitution tables

A table selects for each initial unit a representative from its own class.
Separate units may select the same representative. The tables count mathematical
possibilities and impose no trajectories on the initial units.
-/

noncomputable section
open scoped Classical
open Finset

namespace R2D189
variable {Ω α β : Type} [Fintype Ω]

def tables (X : Ω → α) : ℕ := Fintype.card ((a : Ω) → {b // X b = X a})

theorem tables_prod (X : Ω → α) : tables X = ∏ a, size X a :=
  Fintype.card_pi

theorem tables_pos (X : Ω → α) : 0 < tables X := by
  rw [tables_prod]
  exact Finset.prod_pos fun a _ => size_pos X a

/-- A class of size w contributes w independent choices, each with w options. -/
theorem tables_grouped (X : Ω → α) :
    tables X = ∏ x ∈ univ.image X,
      (univ.filter fun a => X a = x).card ^ (univ.filter fun a => X a = x).card := by
  rw [tables_prod]
  symm
  apply Finset.prod_image'
  intro a _
  rw [← Finset.prod_const]
  apply Finset.prod_congr rfl
  intro b hb
  rw [size, Fintype.card_subtype]
  congr 1
  ext c
  simp [(mem_filter.mp hb).2]

theorem log_tables (X : Ω → α) :
    Real.log (tables X) = ∑ a, Real.log (size X a) := by
  rw [tables_prod, Nat.cast_prod, Real.log_prod]
  intro a _
  exact (Nat.cast_pos.mpr (size_pos X a)).ne'

theorem entropy_tables [Nonempty Ω] (X : Ω → α) :
    entropy X = Real.log (((Fintype.card Ω : ℝ) ^ Fintype.card Ω) / tables X) /
      Fintype.card Ω := by
  have hN : (Fintype.card Ω : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have hT : (tables X : ℝ) ≠ 0 := (Nat.cast_pos.mpr (tables_pos X)).ne'
  rw [Real.log_div (pow_ne_zero _ hN) hT, Real.log_pow, log_tables, sub_div,
    mul_div_cancel_left₀ _ hN]
  rfl

/-- The log ratio is valid for any two readings of the same uniformly counted domain. -/
theorem entropy_ratio (X : Ω → α) (Y : Ω → β) :
    entropy X - entropy Y = Real.log ((tables Y : ℝ) / tables X) / Fintype.card Ω := by
  have hx : (tables X : ℝ) ≠ 0 := (Nat.cast_pos.mpr (tables_pos X)).ne'
  have hy : (tables Y : ℝ) ≠ 0 := (Nat.cast_pos.mpr (tables_pos Y)).ne'
  rw [Real.log_div hy hx, log_tables, log_tables, sub_div, entropy, entropy,
    sub_sub_sub_cancel_left]
  rfl

theorem size_refinement_le {X : Ω → α} {Y : Ω → β}
    (h : ∀ a b, X a = X b → Y a = Y b) (a : Ω) : size X a ≤ size Y a := by
  simp only [size, Fintype.card_subtype]
  apply Finset.card_le_card
  intro b hb
  exact mem_filter.mpr ⟨mem_univ _, h b a (mem_filter.mp hb).2⟩

theorem tables_mono {X : Ω → α} {Y : Ω → β}
    (h : ∀ a b, X a = X b → Y a = Y b) : tables X ≤ tables Y := by
  rw [tables_prod, tables_prod]
  exact Finset.prod_le_prod (fun _ _ => Nat.zero_le _) (fun a _ => size_refinement_le h a)

theorem tables_strict {X : Ω → α} {Y : Ω → β}
    (h : ∀ a b, X a = X b → Y a = Y b)
    (loss : ∃ a b, Y a = Y b ∧ X a ≠ X b) : tables X < tables Y := by
  obtain ⟨a, b, hy, hx⟩ := loss
  rw [tables_prod, tables_prod]
  refine Finset.prod_lt_prod (fun i _ => size_pos X i) (fun i _ => size_refinement_le h i)
    ⟨b, mem_univ _, ?_⟩
  simp only [size, Fintype.card_subtype]
  apply Finset.card_lt_card
  constructor
  · intro i hi
    exact mem_filter.mpr ⟨mem_univ _, h i b (mem_filter.mp hi).2⟩
  · intro back
    exact hx (mem_filter.mp (back (mem_filter.mpr ⟨mem_univ a, hy⟩))).2

theorem nested_entropy_eq_iff [Nonempty Ω] {X : Ω → α} {Y : Ω → β}
    (h : ∀ a b, X a = X b → Y a = Y b) :
    entropy X = entropy Y ↔ ∀ a b, Y a = Y b → X a = X b := by
  constructor
  · intro he
    by_contra! loss
    have hlt : (tables X : ℝ) < tables Y := by exact_mod_cast tables_strict h loss
    have hpos : (0 : ℝ) < tables X := Nat.cast_pos.mpr (tables_pos X)
    have e := entropy_ratio X Y
    rw [he, sub_self] at e
    exact (div_pos (Real.log_pos ((one_lt_div hpos).mpr hlt))
      (show (0 : ℝ) < Fintype.card Ω by exact_mod_cast Fintype.card_pos)).ne e
  · intro back
    apply sub_eq_zero.mp
    have hT : (tables X : ℝ) ≠ 0 := (Nat.cast_pos.mpr (tables_pos X)).ne'
    rw [entropy_ratio, le_antisymm (tables_mono back) (tables_mono h), div_self hT,
      Real.log_one, zero_div]

end R2D189
