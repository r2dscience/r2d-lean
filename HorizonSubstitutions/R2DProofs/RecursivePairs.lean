import R2DProofs.HorizonRecovery

/-!
# A genuine two-to-one replacement at every finite depth

A lower entry consists of a mark and n local binary choices.
The owner declares which two entries represent the enclosing occurrence.
Both representatives occur in the same permitted tuple. Projection of the
tuple is a classification, not a history of a persistent microstate.
-/
set_option autoImplicit false
namespace R2D.Proofs.RecursivePairs
open R2D.PartI R2D.PartI.Carry
abbrev Level (n : ℕ) := Bool × (Fin n → Bool)
variable {n : ℕ}

/-- In the linked family the enclosing mark is opposite the local mark.
In the free family the first local choice fixes whether it is opposite. -/
def flip (l t x : Bool) : Bool := if l then !x else x != t

def up (l : Bool) (x : Level (n+1)) : Level n :=
  (flip l (x.2 0) x.1, fun i => x.2 i.succ)

def under (l : Bool) (e : Level n) (t : Bool) : Level (n+1) :=
  (flip l t e.1,Fin.cons t e.2)

private theorem inv : ∀ l t x, flip l t (flip l t x) = x := by decide

theorem return_up (l : Bool) (e : Level n) (t : Bool) : up l (under l e t) = e := by
  simp [up,under,inv]

theorem restore (l : Bool) (x : Level (n+1)) : under l (up l x) (x.2 0) = x := by
  apply Prod.ext
  · exact inv _ _ _
  · funext i
    cases i using Fin.cases <;> simp [under,up]

theorem different (l : Bool) (e : Level n) : under l e false ≠ under l e true := by
  intro k
  have h := congrArg (fun x : Level (n+1) => x.2 0) k
  simp [under] at h

theorem exactly_two (l : Bool) (e : Level n) (x : Level (n+1)) :
    up l x = e ↔ x = under l e false ∨ x = under l e true := by
  constructor
  · intro k
    have a := restore l x
    rw [k] at a
    cases h : x.2 0
    · rw [h] at a
      exact Or.inl a.symm
    · rw [h] at a
      exact Or.inr a.symm
  · rintro (rfl|rfl) <;> exact return_up _ _ _

def family (l : Bool) (n : ℕ) : Family (Level n) Bool (fun _ => Level (n+1)) :=
  fun e w => (∀ i, up l (w i) = e) ∧ w false ≠ w true

theorem admits (l : Bool) (e : Level n) : family l n e (under l e) :=
  ⟨return_up l e,different l e⟩

theorem genuine (l : Bool) (e : Level n) :
    ∃ r s : Reading (family l n), kappa r = e ∧ kappa s = e ∧
      r.peerEntry.2 ≠ s.peerEntry.2 := by
  exact ⟨⟨e,⟨false,under l e false⟩,representative (admits l e) false⟩,
    ⟨e,⟨true,under l e true⟩,representative (admits l e) true⟩,rfl,rfl,different l e⟩

def top (l : Bool) : (m : ℕ) → Level m → Bool
  | 0, x => x.1
  | m+1, x => top l m (up l x)

theorem expansion (l : Bool) (e : Level n) (t : Bool) :
    top l (n+1) (under l e t) = top l n e := by
  rw [top,return_up]

theorem reverse_mark (l : Bool) (m : ℕ) (x : Level m) :
    top l m (!x.1,x.2) = !(top l m x) := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have z : ∀ l t b, flip l t (!b) = !(flip l t b) := by decide
    rw [top,top]
    simp only [up,z]
    exact ih (up l x)

/-- Exactly one of the two starting marks with these choices produces e. -/
theorem one_mark (l : Bool) (e : Bool) (v : Fin n → Bool) :
    ∃! b : Bool, top l n (b,v) = e := by
  have k := reverse_mark l n (false,v)
  change top l n (true,v) = !(top l n (false,v)) at k
  cases h : top l n (false,v) <;> rw [h] at k <;> cases e
  · exact ⟨false,h,fun b hb => by cases b <;> simp_all⟩
  · exact ⟨true,k,fun b hb => by cases b <;> simp_all⟩
  · exact ⟨true,k,fun b hb => by cases b <;> simp_all⟩
  · exact ⟨false,h,fun b hb => by cases b <;> simp_all⟩

open scoped Classical in
theorem multiplicity (l : Bool) (m : ℕ) (e : Bool) :
    Nat.card {x : Level m // top l m x = e} = 2^m := by
  let f : {x : Level m // top l m x = e} → (Fin m → Bool) := fun x => x.val.2
  have inj : Function.Injective f := by
    rintro ⟨⟨i,v⟩,h⟩ ⟨⟨j,w⟩,k⟩ (a : v = w)
    subst w
    have := (one_mark l e v).unique h k
    subst j
    rfl
  have onto : Function.Surjective f := by
    intro v
    obtain ⟨i,h,_⟩ := one_mark l e v
    exact ⟨⟨(i,v),h⟩,rfl⟩
  rw [Nat.card_congr (Equiv.ofBijective f ⟨inj,onto⟩)]
  simp [Nat.card_eq_fintype_card,Fintype.card_fun]

theorem path_lost (l : Bool) (m : ℕ) : ¬ Determines (top l (m+1)) id := by
  intro h
  let e : Level m := (false,fun _ => false)
  exact different l e ((determines_iff _ _).mp h _ _
    ((expansion l e false).trans (expansion l e true).symm))

theorem linked (m : ℕ) (x y : Level m) :
    top true m x = top true m y ↔ x.1 = y.1 := by
  induction m with
  | zero => exact Iff.rfl
  | succ m ih =>
    rw [top,top,ih]
    simp [up,flip]

theorem free (m : ℕ) :
    ¬ Determines (top false (m+1)) Prod.fst ∧
    ¬ Determines (Prod.fst (β := Fin (m+1) → Bool)) (top false (m+1)) := by
  let e : Level m := (false,fun _ => false)
  let f : Level m := (true,fun _ => false)
  constructor
  · intro k
    exact Bool.false_ne_true ((determines_iff _ _).mp k _ _
      ((expansion false e false).trans (expansion false e true).symm))
  · intro k
    have z := (determines_iff _ _).mp k (under false e false) (under false f true) rfl
    rw [expansion, expansion] at z
    have h : top false m f = !(top false m e) := reverse_mark false m e
    rw [h] at z
    cases k0 : top false m e <;> simp [k0] at z

theorem both_directions (l : Bool) (m : ℕ) :
    (Determines (top l (m+1)) Prod.fst ↔ l = true) ∧
    (Determines Prod.fst (top l (m+1)) ↔ l = true) := by
  cases l
  · simp [(free m).1,(free m).2]
  · simp only [iff_true,determines_iff]
    exact ⟨fun x y => (linked _ x y).mp,fun x y => (linked _ x y).mpr⟩

end R2D.Proofs.RecursivePairs
