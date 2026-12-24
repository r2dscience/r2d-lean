import R2D201.Transport

/-!
# Addendum 201.4. Constructing the arcs from the retained marks

The list of retained cuts is an injection into the original cycle.
Each fine gap is assigned to the first retained cut encountered going
forward. This determines the cyclic successor on the new set.
-/

namespace R2D201.Transport.Contraction

variable {α β : Type*} {s : Equiv.Perm α}

/-- Every nonempty finite selection of distinct retained cuts admits a
contraction. The end of a projected arc is its first retained cut. -/
theorem of_selection [Finite β] [Nonempty β] (hs : Connected s)
    (r : β → α) (hr : Function.Injective r) :
    ∃ (v : Equiv.Perm β) (c : Contraction s v), c.cut = r ∧ Connected v := by
  classical
  let P (i : α) (m : ℕ) := ∃ j, s^[m] i = r j
  have exists_hit (i : α) : ∃ m, P i m := by
    obtain ⟨j⟩ := ‹Nonempty β›
    obtain ⟨m,hm⟩ := hs i (r j)
    exact ⟨m,j,hm⟩
  let N (i : α) := Nat.find (exists_hit i)
  have hit (i : α) : ∃ j, s^[N i] i = r j := Nat.find_spec (exists_hit i)
  let f (i : α) := Classical.choose (hit i)
  have at_hit (i : α) : s^[N i] i = r (f i) := Classical.choose_spec (hit i)
  have minimal (i : α) (m : ℕ) (h : P i m) : N i ≤ m := Nat.find_min' (exists_hit i) h
  have left (j : β) : f (r j) = j := by
    have hz : N (r j) = 0 := Nat.eq_zero_of_le_zero (minimal (r j) 0 ⟨j,rfl⟩)
    have he := at_hit (r j)
    rw [hz, Function.iterate_zero_apply] at he
    exact hr he.symm
  have inside (i : α) (h : r (f i) ≠ i) : f (s i) = f i := by
    have hit' := at_hit i
    have hpos : N i ≠ 0 := by
      intro hz
      rw [hz,Function.iterate_zero_apply] at hit'
      exact h hit'.symm
    obtain ⟨k,hk⟩ := Nat.exists_eq_succ_of_ne_zero hpos
    rw [hk, Function.iterate_succ_apply] at hit'
    have h1 : N (s i) ≤ k := minimal (s i) k ⟨f i,hit'⟩
    have h2 : N i ≤ (N (s i)).succ :=
      minimal i _ ⟨f (s i), by rw [Function.iterate_succ_apply, at_hit]⟩
    have h3 : N (s i) = k := by omega
    have h4 := at_hit (s i)
    rw [h3] at h4
    exact hr (h4.symm.trans hit')
  let g (j : β) := f (s (r j))
  have reach (i : α) (k : ℕ) : ∃ m : ℕ, g^[m] (f i) = f (s^[k] i) := by
    induction k with
    | zero => exact ⟨0,rfl⟩
    | succ k ih =>
      obtain ⟨m,hm⟩ := ih
      rw [Function.iterate_succ_apply']
      by_cases he : r (f (s^[k] i)) = s^[k] i
      · refine ⟨m+1, ?_⟩
        rw [Function.iterate_succ_apply', hm]
        exact congrArg (fun x => f (s x)) he
      · exact ⟨m, hm.trans (inside _ he).symm⟩
  have onto : Function.Surjective g := by
    intro j
    obtain ⟨k,hk⟩ := hs (s (r j)) (r j)
    obtain ⟨m,hm⟩ := reach (s (r j)) k
    rw [hk, left] at hm
    refine ⟨g^[m] j, ?_⟩
    rw [Function.Commute.self_iterate g m j]
    exact hm
  let v : Equiv.Perm β := Equiv.ofBijective g (Finite.surjective_iff_bijective.mp onto)
  let c : Contraction s v := ⟨f,r,left,fun _ => rfl,inside⟩
  exact ⟨v,c,rfl,c.projected_connected hs⟩

end R2D201.Transport.Contraction
