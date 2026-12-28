/-
R²D • Two reversible binary readings
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

namespace R2D.Triad

variable {α : Type}

/-- An answer suffices under a specified continuation if two identical
    answers still agree after the continuation. -/
def Sufficient (A : α → Bool) (f : α → α) : Prop :=
  ∀ x y, A x = A y → A (f x) = A (f y)

/-- A reversible continuation under which each answer separately suffices.
    No commutation law on the changes to the underlying domain is assumed. -/
structure Replacement (A B : α → Bool) where
  fwd : α → α
  bwd : α → α
  left : ∀ x, bwd (fwd x) = x
  right : ∀ x, fwd (bwd x) = x
  readA : Sufficient A fwd
  readB : Sufficient B fwd

def Transitive (A B : α → Bool) : Prop :=
  ∀ x y, ∃ g : Replacement A B, g.fwd x = y

def Varies (A : α → Bool) : Prop := ∃ x y, A x ≠ A y

/-- One nontrivial distinction lost by the first reading and retained
    by the second. In particular the second reading varies. -/
def Distinct (A B : α → Bool) : Prop :=
  ∃ x y, A x = A y ∧ B x ≠ B y

def agreement (A B : α → Bool) (x : α) : Bool := A x == B x

def change (A B : α → Bool) (x y : α) : Bool × Bool :=
  (A x != A y, B x != B y)

def Full (A B : α → Bool) : Prop := ∀ a b, ∃ x, A x = a ∧ B x = b

variable {A B : α → Bool}

theorem realizes_bit (h : Varies A) (a : Bool) : ∃ x, A x = a := by
  obtain ⟨x,y,hxy⟩ := h
  by_cases hx : A x = a
  · exact ⟨x,hx⟩
  · refine ⟨y,?_⟩
    rw [Bool.eq_not_of_ne (Ne.symm hxy), Bool.eq_not_of_ne hx, Bool.not_not]

/-- A surjective continuation cannot merge the two classes of a binary
    reading it respects. Thus sufficiency in the forward direction is enough. -/
theorem reflects {f r : α → α} (hr : ∀ x, f (r x) = x) (hs : Sufficient A f)
    (x y : α) : A (f x) = A (f y) ↔ A x = A y := by
  refine ⟨fun he => ?_, hs x y⟩
  by_cases hxy : A x = A y
  · exact hxy
  have all : ∀ z, A z = A (f x) := by
    intro z
    have h : A (f (r z)) = A (f x) := by
      by_cases hz : A (r z) = A x
      · exact hs _ _ hz
      · have hy : A (r z) = A y :=
          (Bool.eq_not_of_ne hz).trans (Bool.eq_not_of_ne (Ne.symm hxy)).symm
        exact (hs _ _ hy).trans he.symm
    rwa [hr] at h
  exact (all x).trans (all y).symm

/-- No joint table is assumed. Move the witness of distinctness to a
    chosen first answer. Its companion realizes the other second answer. -/
theorem full_square (ht : Transitive A B) (ha : Varies A)
    (hd : Distinct A B) : Full A B := by
  intro a b
  obtain ⟨x,y,hx,hy⟩ := hd
  obtain ⟨z,hz⟩ := realizes_bit ha a
  obtain ⟨g,hg⟩ := ht x z
  have hx' : A (g.fwd x) = a := by rw [hg,hz]
  have hy' : B (g.fwd y) ≠ B (g.fwd x) :=
    fun h => hy ((reflects g.right g.readB x y).mp h.symm)
  by_cases hb : B (g.fwd x) = b
  · exact ⟨g.fwd x,hx',hb⟩
  · refine ⟨g.fwd y,(g.readA x y hx).symm.trans hx',?_⟩
    rw [Bool.eq_not_of_ne hy',Bool.eq_not_of_ne hb,Bool.not_not]

/-- Both directions restrict to inverse maps on any two joint cells. -/
theorem cell_bijection (ht : Transitive A B) (hf : Full A B)
    (a b c d : Bool) :
    ∃ g : Replacement A B,
      (∀ x, A x = a ∧ B x = b → A (g.fwd x) = c ∧ B (g.fwd x) = d) ∧
      (∀ y, A y = c ∧ B y = d → A (g.bwd y) = a ∧ B (g.bwd y) = b) := by
  obtain ⟨u, rfl, rfl⟩ := hf a b
  obtain ⟨v, rfl, rfl⟩ := hf c d
  obtain ⟨g, rfl⟩ := ht u v
  refine ⟨g,?_,?_⟩
  · rintro x ⟨hx,hy⟩
    exact ⟨g.readA _ _ hx,g.readB _ _ hy⟩
  · rintro y ⟨hx,hy⟩
    exact ⟨(reflects g.right g.readA _ _).mp (by rw [g.right,hx]),
           (reflects g.right g.readB _ _).mp (by rw [g.right,hy])⟩

/-- The change signature of any reversible continuation is independent
    of the starting record. -/
theorem change_independent (g : Replacement A B) (x y : α) :
    change A B x (g.fwd x) = change A B y (g.fwd y) := by
  have aux (C : α → Bool) (hc : Sufficient C g.fwd) :
      (C x != C (g.fwd x)) = (C y != C (g.fwd y)) := by
    have h := reflects g.right hc x y
    revert h
    generalize C (g.fwd x) = p, C (g.fwd y) = q, C x = r, C y = s
    decide +revert
  exact Prod.ext (aux A g.readA) (aux B g.readB)

/-- Each of the four signatures, including no readable change, is realized
    by one reversible continuation working at every initial record. -/
theorem every_change (ht : Transitive A B) (ha : Varies A)
    (hd : Distinct A B) (p q : Bool) :
    ∃ g : Replacement A B, ∀ x, change A B x (g.fwd x) = (p,q) := by
  have hf := full_square ht ha hd
  obtain ⟨x,xa,xb⟩ := hf false false
  obtain ⟨y,ya,yb⟩ := hf p q
  obtain ⟨g,hg⟩ := ht x y
  refine ⟨g,fun z => ?_⟩
  rw [change_independent g z x, hg]
  simp [change,xa,xb,ya,yb]

/-- The three nonzero signatures, expressed by what each preserves. -/
theorem exactly_one_preserved (x y : α) (h : (A x,B x) ≠ (A y,B y)) :
    (A x = A y ∧ B x ≠ B y ∧ agreement A B x ≠ agreement A B y) ∨
    (A x ≠ A y ∧ B x = B y ∧ agreement A B x ≠ agreement A B y) ∨
    (A x ≠ A y ∧ B x ≠ B y ∧ agreement A B x = agreement A B y) := by
  unfold agreement
  revert h
  generalize A x = a, A y = b, B x = c, B y = d
  decide +revert

/-- A candidate third answer must distinguish both members of every row
    and both members of every column. No condition on duplicate records
    in a cell is assumed. -/
def Completes (A B C : α → Bool) : Prop :=
  ∀ x y, (A x = A y ∧ B x ≠ B y) ∨ (A x ≠ A y ∧ B x = B y) → C x ≠ C y

theorem agreement_completes : Completes A B (agreement A B) := by
  intro x y h
  unfold agreement
  revert h
  generalize A x = a, A y = b, B x = c, B y = d
  decide +revert

/-- With the complete square, the only binary completion is the agreement
    split, up to exchanging the names of its two answers. -/
theorem third_unique (hf : Full A B) {C : α → Bool} (hc : Completes A B C) :
    C = agreement A B ∨ C = fun x => !(agreement A B x) := by
  obtain ⟨u,au,bu⟩ := hf false false
  obtain ⟨v,av,bv⟩ := hf false true
  have huv : C v ≠ C u := hc v u (Or.inl ⟨av.trans au.symm,by simp [bv,bu]⟩)
  have point : ∀ x, C x = if agreement A B x then C u else !C u := by
    intro x
    cases ax : A x <;> cases bx : B x
    · have hx : C x ≠ C v := hc x v (Or.inl ⟨ax.trans av.symm,by simp [bx,bv]⟩)
      simp [agreement,ax,bx,Bool.eq_not_of_ne hx,Bool.eq_not_of_ne huv]
    · have hx : C x ≠ C u := hc x u (Or.inl ⟨ax.trans au.symm,by simp [bx,bu]⟩)
      simp [agreement,ax,bx,Bool.eq_not_of_ne hx]
    · have hx : C x ≠ C u := hc x u (Or.inr ⟨by simp [ax,au],bx.trans bu.symm⟩)
      simp [agreement,ax,bx,Bool.eq_not_of_ne hx]
    · have hx : C x ≠ C v := hc x v (Or.inr ⟨by simp [ax,av],bx.trans bv.symm⟩)
      simp [agreement,ax,bx,Bool.eq_not_of_ne hx,Bool.eq_not_of_ne huv]
  cases hu : C u
  · right
    funext x
    rw [point x,hu]
    cases agreement A B x <;> rfl
  · left
    funext x
    rw [point x,hu]
    cases agreement A B x <;> rfl

/-- The third reading is itself sufficient under every allowed continuation. -/
theorem agreement_sufficient (g : Replacement A B) :
    Sufficient (agreement A B) g.fwd := by
  intro x y h
  have p := change_independent g x y
  have impl (a b c d e f i j : Bool) :
      ((a != c,b != d) = (e != i,f != j)) →
      (a == b) = (e == f) → (c == d) = (i == j) := by
    decide +revert
  exact impl (A x) (B x) (A (g.fwd x)) (B (g.fwd x))
      (A y) (B y) (A (g.fwd y)) (B (g.fwd y)) p h

end R2D.Triad
