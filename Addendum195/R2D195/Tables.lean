import R2D195.Comparison
import Mathlib.Data.Fintype.BigOperators

/-!
# Counting coherent comparison tables and new ordered substitutions

A row of a coherent table has a fixed diagonal entry. Every other entry
can be set independently. For two roles, forgetting the common reference
admits exactly the nonidentity simultaneous translations as new substitutions.
-/

namespace R2D195

variable {ι G : Type*} [AddCommGroup G]

/-- Insert the zero diagonal entry at the reference position. -/
def anchoredRow [DecidableEq ι] (r : ι) (w : {i // i ≠ r} → G) (i : ι) : G :=
  if h : i = r then 0 else w ⟨i,h⟩

/-- The free entries in one row parameterize all coherent delay tables. -/
def tableEquiv [DecidableEq ι] (r : ι) :
    ({i // i ≠ r} → G) ≃ {D : ι → ι → G // ∀ i j k, D i j + D j k = D i k} where
  toFun w := ⟨fun i j => offset (anchoredRow r w i) (anchoredRow r w j),
    fun _ _ _ => compose _ _ _⟩
  invFun D i := D.val r i.val
  left_inv w := by
    funext i
    change offset (anchoredRow r w r) (anchoredRow r w i.val) = w i
    simp [offset, anchoredRow, i.property]
  right_inv D := by
    have row (i : ι) : anchoredRow r (fun j => D.val r j.val) i = D.val r i := by
      by_cases hi : i = r
      · subst i
        simpa [anchoredRow, offset] using recover_table D.val r D.property r r
      · simp [anchoredRow, hi]
    apply Subtype.ext
    funext i j
    change offset (anchoredRow r (fun u => D.val r u.val) i)
      (anchoredRow r (fun u => D.val r u.val) j) = D.val i j
    rw [row, row, recover_table D.val r D.property]

/-- With a chosen reference and hence at least one role, there are
K^(s-1) coherent tables of s roles over K marks. -/
theorem table_count [Fintype ι] [DecidableEq ι] [Fintype G] [DecidableEq G] (r : ι) :
    Fintype.card {D : ι → ι → G // ∀ i j k, D i j + D j k = D i k} =
      Fintype.card G ^ (Fintype.card ι - 1) := by
  rw [← Fintype.card_congr (tableEquiv (G := G) r), Fintype.card_fun,
    Fintype.card_subtype_compl (fun i => i = r), Fintype.card_subtype_eq]

/-- Every ordered change between different pairs with the same delay is
specified uniquely by its initial pair and a nonzero common shift. -/
def substitutionEquiv :
    ((G × G) × {t : G // t ≠ 0}) ≃
    {p : (G × G) × (G × G) //
      p.1 ≠ p.2 ∧ offset p.1.1 p.1.2 = offset p.2.1 p.2.2} where
  toFun p :=
    ⟨(p.1, (p.1.1 + p.2.val, p.1.2 + p.2.val)), by
      refine ⟨fun h => p.2.property ?_, (shift_invariant _ _ _).symm⟩
      have h1 : p.1.1 = p.1.1 + p.2.val := congrArg Prod.fst h
      exact add_left_cancel (h1.symm.trans (add_zero _).symm)⟩
  invFun p := (p.val.1, ⟨p.val.2.1 - p.val.1.1, by
    intro hz
    apply p.property.1
    have ha := (sub_eq_zero.mp hz).symm
    refine Prod.ext ha ?_
    have hb := p.property.2
    unfold offset at hb
    rw [ha] at hb
    exact sub_left_injective hb⟩)
  left_inv p := by
    refine Prod.ext rfl (Subtype.ext ?_)
    change p.1.1 + p.2.val - p.1.1 = p.2.val
    exact add_sub_cancel_left _ _
  right_inv p := by
    refine Subtype.ext (Prod.ext rfl (Prod.ext ?_ ?_))
    · exact add_sub_cancel _ _
    · change p.val.1.2 + (p.val.2.1 - p.val.1.1) = p.val.2.2
      obtain ⟨t, ha, hb⟩ := (same_offset _ _ _ _).mp p.property.2
      rw [ha, hb, add_sub_cancel_left]

/-- Forgetting the common reference admits K²(K−1) new ordered substitutions. -/
theorem substitution_count [Fintype G] [DecidableEq G] :
    Fintype.card {p : (G × G) × (G × G) //
      p.1 ≠ p.2 ∧ offset p.1.1 p.1.2 = offset p.2.1 p.2.2} =
      Fintype.card G ^ 2 * (Fintype.card G - 1) := by
  rw [← Fintype.card_congr (substitutionEquiv (G := G)), Fintype.card_prod,
    Fintype.card_prod, Fintype.card_subtype_compl (fun t : G => t = 0),
    Fintype.card_subtype_eq, pow_two]

end R2D195
