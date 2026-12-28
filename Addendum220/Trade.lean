/-
Copyright (c) 2026 Josh E. Baker. All rights reserved.

A label-free balanced change of two unordered agreements.
An edge is written as two endpoints in either order. Its two directed
readings represent one unordered pair. A list of endpoints counts one
incidence at each endpoint for each unordered pair.
-/
import Std

namespace R2D.Trade

variable {X : Type u}

/-- The same unordered pair, allowing either endpoint order. -/
def Edge (a b x y : X) : Prop :=
  (x = a ∧ y = b) ∨ (x = b ∧ y = a)

/-- The two displayed pairs, in either order, with either orientation. -/
def Matching (a b c d e f g h : X) : Prop :=
  (Edge a b e f ∧ Edge c d g h) ∨ (Edge a b g h ∧ Edge c d e f)

/-- Membership in the set of two gained unordered pairs. -/
def Joined (e f g h x y : X) : Prop :=
  Edge e f x y ∨ Edge g h x y

private theorem two {R : X → X → Prop} (rev : ∀ x y, R x y → R y x)
    {a b c d : X} (p : [a,b].Perm [c,d]) (h : R c d) : R a b := by
  have hc : c ∈ [a,b] := p.mem_iff.mpr (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hc
  rcases hc with rfl | rfl
  · have := List.perm_singleton.mp p.cons_inv
    simp at this
    exact this.symm ▸ h
  · have := List.perm_singleton.mp ((List.Perm.swap _ _ []).trans p).cons_inv
    simp at this
    exact this.symm ▸ rev _ _ h

private theorem three {R : X → X → Prop} (rev : ∀ x y, R x y → R y x)
    {x a b c f g h : X} (p : [a,b,c].Perm [f,g,h]) (hx : R x f) (hy : R g h) :
    (R x a ∧ R b c) ∨ (R x b ∧ R a c) ∨ (R x c ∧ R a b) := by
  have hf : f ∈ [a,b,c] := p.mem_iff.mpr (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hf
  rcases hf with rfl | rfl | rfl
  · exact .inl ⟨hx, two rev p.cons_inv hy⟩
  · exact .inr (.inl ⟨hx, two rev ((List.Perm.swap _ _ [_]).trans p).cons_inv hy⟩)
  · have q : [f,a,b].Perm [a,b,f] :=
      (List.Perm.swap a f [b]).trans ((List.Perm.swap b f []).cons a)
    exact .inr (.inr ⟨hx, two rev (q.trans p).cons_inv hy⟩)

theorem pairing_cases {R : X → X → Prop} (rev : ∀ x y, R x y → R y x)
    {a b c d e f g h : X} (p : [a,b,c,d].Perm [e,f,g,h]) (hx : R e f) (hy : R g h) :
    (R a b ∧ R c d) ∨ (R a c ∧ R b d) ∨ (R a d ∧ R b c) := by
  have he : e ∈ [a,b,c,d] := p.mem_iff.mpr (by simp)
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl | rfl | rfl
  · exact three rev p.cons_inv hx hy
  · have q : [e,a,c,d].Perm [a,e,c,d] := List.Perm.swap _ _ _
    rcases three rev (q.trans p).cons_inv hx hy with h' | h' | h'
    · exact .inl ⟨rev _ _ h'.1,h'.2⟩
    · exact .inr (.inr ⟨h'.2,h'.1⟩)
    · exact .inr (.inl ⟨h'.2,h'.1⟩)
  · have q : [e,a,b,d].Perm [a,b,e,d] :=
      (List.Perm.swap a e [b,d]).trans ((List.Perm.swap b e [d]).cons a)
    rcases three rev (q.trans p).cons_inv hx hy with h' | h' | h'
    · exact .inr (.inl ⟨rev _ _ h'.1,h'.2⟩)
    · exact .inr (.inr ⟨h'.2,rev _ _ h'.1⟩)
    · exact .inl ⟨h'.2,h'.1⟩
  · have q : [e,a,b,c].Perm [a,b,c,e] :=
      (List.Perm.swap a e [b,c]).trans (((List.Perm.swap b e [c]).trans
        ((List.Perm.swap c e []).cons b)).cons a)
    rcases three rev (q.trans p).cons_inv hx hy with h' | h' | h'
    · exact .inr (.inr ⟨rev _ _ h'.1,h'.2⟩)
    · exact .inr (.inl ⟨h'.2,rev _ _ h'.1⟩)
    · exact .inl ⟨h'.2,rev _ _ h'.1⟩

private theorem edge_flip {a b x y : X} (h : Edge a b x y) : Edge a b y x := by
  rcases h with ⟨p,q⟩ | ⟨p,q⟩
  · exact .inr ⟨q,p⟩
  · exact .inl ⟨q,p⟩

private theorem edge_symm {a b x y : X} (h : Edge a b x y) : Edge x y a b := by
  rcases h with ⟨p,q⟩ | ⟨p,q⟩
  · exact .inl ⟨p.symm,q.symm⟩
  · exact .inr ⟨q.symm,p.symm⟩

private theorem matching_of_joined {a b c d e f g h : X}
    (hac : a ≠ c) (had : a ≠ d)
    (h₁ : Joined e f g h a b) (h₂ : Joined e f g h c d) :
    Matching a b c d e f g h := by
  have clash : ∀ i j, Edge i j a b → Edge i j c d → False := by
    intro i j x y
    rcases x with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ <;> rcases y with ⟨p,q⟩ | ⟨p,q⟩
    · exact hac p.symm
    · exact had q.symm
    · exact had q.symm
    · exact hac p.symm
  rcases h₁ with p | p <;> rcases h₂ with q | q
  · exact False.elim (clash _ _ p q)
  · exact .inl ⟨edge_symm p, edge_symm q⟩
  · exact .inr ⟨edge_symm p, edge_symm q⟩
  · exact False.elim (clash _ _ p q)

/-- The losses are ab and cd. The gains are ef and gh.
    Balance at every point is the equality of the two multisets of
    endpoints. No gain is a loop or a recovery of either lost edge.
    No initial distinctness between the two lost pairs is assumed. -/
theorem two_losses {a b c d e f g h : X}
    (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f) (gh : g ≠ h)
    (lost₁ : ¬ Joined e f g h a b) (lost₂ : ¬ Joined e f g h c d)
    (balance : [a,b,c,d].Perm [e,f,g,h]) :
    [a,b,c,d].Nodup ∧
    (Matching a c b d e f g h ∨ Matching a d b c e f g h) := by
  let R := Joined e f g h
  have rev : ∀ x y, R x y → R y x := by
    intro x y r
    exact Or.imp edge_flip edge_flip r
  have nloop : ∀ x, ¬ R x x := by
    intro x r
    rcases r with (⟨p,q⟩ | ⟨p,q⟩) | (⟨p,q⟩ | ⟨p,q⟩)
    · exact ef (p.symm.trans q)
    · exact ef (q.symm.trans p)
    · exact gh (p.symm.trans q)
    · exact gh (q.symm.trans p)
  have re : R e f := .inl (.inl ⟨rfl,rfl⟩)
  have rg : R g h := .inr (.inl ⟨rfl,rfl⟩)
  have h₁ : ¬ R a b := lost₁
  have h₂ : ¬ R c d := lost₂
  rcases pairing_cases rev balance re rg with old | ⟨ac,bd⟩ | ⟨ad,bc⟩
  · exact False.elim (h₁ old.1)
  · have ac' : a ≠ c := by intro he; subst c; exact nloop _ ac
    have ad' : a ≠ d := by intro he; subst d; exact h₁ (rev _ _ bd)
    have bc' : b ≠ c := by intro he; subst c; exact h₁ ac
    have bd' : b ≠ d := by intro he; subst d; exact nloop _ bd
    exact ⟨by simp [ab,cd,ac',ad',bc',bd'], .inl (matching_of_joined ab ad' ac bd)⟩
  · have ac' : a ≠ c := by intro he; subst c; exact h₂ ad
    have ad' : a ≠ d := by intro he; subst d; exact nloop _ ad
    have bc' : b ≠ c := by intro he; subst c; exact nloop _ bc
    have bd' : b ≠ d := by intro he; subst d; exact h₁ ad
    exact ⟨by simp [ab,cd,ac',ad',bc',bd'], .inr (matching_of_joined ab ac' ad bc)⟩

/-- Equivalent statement in terms of local partner counts. -/
theorem two_losses_of_counts [DecidableEq X] {a b c d e f g h : X}
    (ab : a ≠ b) (cd : c ≠ d) (ef : e ≠ f) (gh : g ≠ h)
    (lost₁ : ¬ Joined e f g h a b) (lost₂ : ¬ Joined e f g h c d)
    (local_balance : ∀ x : X, [a,b,c,d].count x = [e,f,g,h].count x) :
    [a,b,c,d].Nodup ∧
    (Matching a c b d e f g h ∨ Matching a d b c e f g h) :=
  two_losses ab cd ef gh lost₁ lost₂ (List.perm_iff_count.mpr local_balance)

end R2D.Trade
