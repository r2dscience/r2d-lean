/-
R²D • What can be known without a lap count?
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import ReturnPeriod

namespace R2D.Ratio
open R2D.ReturnPeriod

/-- a positive ratio with its two whole counts, not necessarily reduced. -/
structure Pair where
  x : Nat
  y : Nat
  hx : 0 < x
  hy : 0 < y

def Same (p q : Pair) : Prop := p.y*q.x=q.y*p.x

theorem refl (p : Pair) : Same p p := rfl

theorem symm {p q : Pair} (e : Same p q) : Same q p := Eq.symm e

theorem trans {p q t : Pair} (h : Same p q) (k : Same q t) : Same p t := by
  unfold Same at *
  apply Nat.eq_of_mul_eq_mul_right q.hx
  calc
    p.y*t.x*q.x = p.y*q.x*t.x := by ac_rfl
    _ = q.y*p.x*t.x := by rw [h]
    _ = q.y*t.x*p.x := by ac_rfl
    _ = t.y*q.x*p.x := by rw [k]
    _ = t.y*p.x*q.x := by ac_rfl

theorem ratio_iff {H V : Type} (counts : H → Pair) (view : H → V) :
    (∃ f : V → Pair, ∀ h, Same (counts h) (f (view h))) ↔
    (∀ h j, view h=view j → Same (counts h) (counts j)) := by
  classical
  constructor
  · rintro ⟨f,hf⟩ i j e
    have g := hf i
    rw [e] at g
    exact trans g (symm (hf j))
  · intro g
    let f : V → Pair := fun v =>
      if h : ∃ i, view i=v then counts (Classical.choose h) else ⟨1,1,by decide,by decide⟩
    refine ⟨f,fun i => ?_⟩
    have e : ∃ h, view h=view i := ⟨i,rfl⟩
    dsimp only [f]
    rw [dif_pos e]
    exact g i _ (Classical.choose_spec e).symm

def copies (p : Pair) (k : Nat) (h : 0<k) : Pair :=
  ⟨k*p.x,k*p.y,Nat.mul_pos h p.hx,Nat.mul_pos h p.hy⟩

theorem ratio_kept (p : Pair) {k : Nat} (h : 0<k) : Same (copies p k h) p := by
  simp only [Same,copies]
  ac_rfl

theorem count_changed (p : Pair) {k : Nat} (h : 1<k) :
    (copies p k (by omega)).x ≠ p.x := by
  have e := Nat.mul_lt_mul_of_pos_right h p.hx
  rw [Nat.one_mul] at e
  exact Nat.ne_of_gt e

def pair : Pair := ⟨2,3,by decide,by decide⟩
theorem two_three : Same pair (copies pair 2 (by decide)) ∧
    pair.x ≠ (copies pair 2 (by decide)).x :=
  ⟨symm (ratio_kept pair _), Ne.symm (count_changed pair (by decide))⟩

/-- An additive natural-valued reading from a single repeated unit. -/
theorem repeat_unit {A : Type} {r : Nat → A} (t : A → Nat)
    (add : ∀ n m, t (r (n+m)) = t (r n)+t (r m)) (n : Nat) :
    t (r n)=n*t (r 1) := by
  induction n with
  | zero =>
    have e := add 0 0
    rw [Nat.zero_add] at e
    rw [Nat.zero_mul]
    omega
  | succ n h => rw [add,h,Nat.succ_mul]

theorem no_tally {A : Type} {r : Nat → A} (t : A → Nat)
    (add : ∀ n m, t (r (n+m)) = t (r n)+t (r m))
    {i j : Nat} (lt : i < j) (eq : r i = r j) (n : Nat) :
    t (r n)=0 := by
  have u := congrArg t eq
  rw [repeat_unit t add, repeat_unit t add j] at u
  by_cases e : t (r 1)=0
  · rw [repeat_unit t add n,e,Nat.mul_zero]
  · have g := Nat.mul_lt_mul_of_pos_right lt (show 0 < t (r 1) by omega)
    omega
end R2D.Ratio
