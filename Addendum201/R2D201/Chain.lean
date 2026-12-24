import Mathlib.Tactic

/-!
# Addendum 201.5. Reconstructing the cycle from nested column supports

Order the columns by strict inclusion, then identify the first and last ends
of this order by an additional comparison. The exceptional comparison of a
row is the one entering its first containing column.
-/

namespace R2D201.Chain

variable {I Q : Type}

def fault [DecidableEq I] [DecidableEq Q]
    (A : I → Finset Q) (σ : Equiv.Perm I) (d i : I) (q : Q) : Prop :=
  if i = d then (q ∈ A i ↔ q ∈ A (σ i)) else ¬(q ∈ A i ↔ q ∈ A (σ i))

private theorem sort_by_size [Fintype I] (f : I → ℕ) (hf : Function.Injective f) :
    ∃ e : I ≃ Fin (Fintype.card I), ∀ i j, (e i).val ≤ (e j).val ↔ f i ≤ f j := by
  let r := Equiv.ofInjective f hf
  letI : Fintype (Set.range f) := Fintype.ofEquiv I r
  let t := Fintype.orderIsoFinOfCardEq (Set.range f) (Fintype.card_congr r).symm
  refine ⟨r.trans t.symm.toEquiv, ?_⟩
  intro i j
  change t.symm (r i) ≤ t.symm (r j) ↔ _
  rw [t.symm.le_iff_le]
  rfl

private theorem cyclic_order [Fintype I] (n3 : 3 ≤ Fintype.card I)
    (e : I ≃ Fin (Fintype.card I)) :
    ∃ σ : Equiv.Perm I,
      (∀ i, σ i ≠ i) ∧ (∀ i, σ (σ i) ≠ i) ∧
      (∀ i j, ∃ k : ℕ, σ^[k] i = j) ∧
      (∀ i, (e (σ i)).val = if (e i).val + 1 = Fintype.card I then 0
                            else (e i).val + 1) := by
  haveI : NeZero (Fintype.card I) := ⟨by omega⟩
  let σ := e.trans ((Equiv.addRight 1).trans e.symm)
  have hstep (i : I) : e (σ i) = e i + 1 := by
    unfold σ
    rw [Equiv.trans_apply, Equiv.trans_apply, Equiv.apply_symm_apply]
    rfl
  have hval (i : I) : (e (σ i)).val =
      if (e i).val + 1 = Fintype.card I then 0 else (e i).val + 1 := by
    have ho : (1 : Fin (Fintype.card I)).val = 1 := by
      simpa using (Fin.val_natCast 1 (Fintype.card I)).trans
        (Nat.mod_eq_of_lt (by omega : 1 < Fintype.card I))
    rw [hstep, Fin.val_add, ho]
    split
    next he => rw [he, Nat.mod_self]
    next he =>
      have := (e i).isLt
      rw [Nat.mod_eq_of_lt (by omega)]
  have hi (i : I) (k : ℕ) : e (σ^[k] i) = e i + (k : Fin (Fintype.card I)) := by
    induction k with
    | zero => simp
    | succ k ih => rw [Function.iterate_succ_apply', hstep, ih, Nat.cast_succ, add_assoc]
  refine ⟨σ, ?_, ?_, ?_, hval⟩
  · intro i he
    have h := hval i
    rw [he] at h
    split at h <;> omega
  · intro i he
    have h := hval i
    have h' := hval (σ i)
    rw [he] at h'
    split at h <;> split at h' <;> omega
  · intro i j
    refine ⟨(e j - e i).val, e.injective ?_⟩
    rw [hi, Fin.cast_val_eq_self]
    abel

variable [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]

/-- Every proper step of the chain adds a nonempty layer. The last
comparison detects the common intersection. These are disjoint and exhaustive. -/
theorem chain_cycle (A : I → Finset Q) (n3 : 3 ≤ Fintype.card I)
    (inj : Function.Injective A) (nested : ∀ i j, A i ⊆ A j ∨ A j ⊆ A i)
    (full : ∃ i, A i = Finset.univ) (common : ∃ q, ∀ i, q ∈ A i) :
    ∃ (σ : Equiv.Perm I) (d : I), A d = Finset.univ ∧
      (∀ i, σ i ≠ i) ∧ (∀ i, σ (σ i) ≠ i) ∧
      (∀ i j, ∃ k : ℕ, σ^[k] i = j) ∧
      (∀ q, ∃! i, fault A σ d i q) ∧ (∀ i, ∃ q, fault A σ d i q) := by
  have hc (i j : I) : (A i).card ≤ (A j).card ↔ A i ⊆ A j := by
    refine ⟨fun h => ?_, Finset.card_le_card⟩
    rcases nested i j with he|he
    · exact he
    · rw [Finset.eq_of_subset_of_card_le he h]
  have hf : Function.Injective (fun i => (A i).card) := by
    intro i j he
    exact inj (Finset.Subset.antisymm ((hc i j).mp he.le) ((hc j i).mp he.ge))
  obtain ⟨e, he⟩ := sort_by_size _ hf
  obtain ⟨σ, hne, hne₂, horbit, hstep⟩ := cyclic_order n3 e
  obtain ⟨d, hd⟩ := full
  have order (i j : I) : (e i).val ≤ (e j).val ↔ A i ⊆ A j := (he i j).trans (hc i j)
  have top (i : I) : (e i).val ≤ (e d).val :=
    (order i d).mpr (by rw [hd]; exact Finset.subset_univ _)
  have wrap : (e (σ d)).val = 0 := by
    have := top (σ d)
    have h := hstep d
    split at h <;> omega
  have advance (i : I) (h : i ≠ d) : (e (σ i)).val = (e i).val + 1 := by
    rw [hstep, if_neg]
    intro heq
    have := top i
    have := (e d).isLt
    exact h (e.injective (Fin.val_injective (by omega)))
  have first (q : Q) (i : I) :
      fault A σ d i q ↔ q ∈ A (σ i) ∧ ∀ j, q ∈ A j → (e (σ i)).val ≤ (e j).val := by
    by_cases hi : i = d
    · subst i
      simp [fault, hd, wrap]
    · have ha := advance i hi
      have hs := (order i (σ i)).mp (by omega)
      simp only [fault, if_neg hi]
      constructor
      · intro h
        have hout : q ∉ A i := fun hx => h (iff_of_true hx (hs hx))
        have hin : q ∈ A (σ i) := by
          apply Decidable.byContradiction; intro hm
          exact h (iff_of_false hout hm)
        refine ⟨hin, fun j hj => ?_⟩
        apply Decidable.byContradiction; intro hn
        exact hout ((order j i).mp (by omega) hj)
      · rintro ⟨hin,hl⟩ heq
        have := hl i (heq.mpr hin)
        omega
  refine ⟨σ, d, hd, hne, hne₂, horbit, ?_, ?_⟩
  · intro q
    let S := Finset.univ.filter (fun j => q ∈ A j)
    have hm (j : I) : j ∈ S ↔ q ∈ A j := by simp [S]
    have hs : S.Nonempty := ⟨d, (hm _).mpr (by simp [hd])⟩
    obtain ⟨k,hk,hmin⟩ := Finset.exists_min_image S (fun j => (e j).val) hs
    refine ⟨σ.symm k, (first _ _).mpr ?_, ?_⟩
    · rw [Equiv.apply_symm_apply]
      exact ⟨(hm _).mp hk, fun j hj => hmin j ((hm _).mpr hj)⟩
    · intro i hi
      obtain ⟨hi₁,hi₂⟩ := (first _ _).mp hi
      apply σ.injective
      rw [Equiv.apply_symm_apply]
      exact e.injective (Fin.val_injective (le_antisymm (hi₂ k ((hm _).mp hk))
        (hmin _ ((hm _).mpr hi₁))))
  · intro i
    by_cases h : i = d
    · subst i
      obtain ⟨q,hq⟩ := common
      exact ⟨q, by simp [fault,hq]⟩
    · have ha := advance i h
      have hs : A i ⊂ A (σ i) :=
        ⟨(order _ _).mp (by omega), fun heq => by
          have := (order _ _).mpr heq
          omega⟩
      obtain ⟨q,hq,haq⟩ := Finset.exists_of_ssubset hs
      exact ⟨q, by simp [fault,h,hq,haq]⟩

end R2D201.Chain
