/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std
namespace R2D231

abbrev Case := Bool × Bool × Bool
def input (x : Case) := (x.1, x.2.1)
def required (x : Case) := x.1 ^^ x.2.1
def A (x : Case) := x.2
def B (x : Case) := required x
def C (x : Case) := (required x, x.2.2)

def Recovers {α : Type} (read : Case → α) (answer : Case → Bool) :=
  ∃ f : α → Bool, ∀ x, f (read x) = answer x

theorem initial : Recovers input required := ⟨fun t => t.1 ^^ t.2, fun _ => rfl⟩
theorem A_fails : ¬ Recovers A required := by
  rintro ⟨f,h⟩
  have t : false = true :=
    (h (false,false,false)).symm.trans (h (true,false,false))
  contradiction

theorem B_succeeds : Recovers B required := ⟨id, fun _ => rfl⟩
theorem C_succeeds : Recovers C required := ⟨Prod.fst, fun _ => rfl⟩
theorem control : Recovers A (fun _ => false) := ⟨fun _ => false, fun _ => rfl⟩

def cases8 : List Case := [false,true].flatMap fun s =>
  [false,true].flatMap fun i => [false,true].map fun j => (s,i,j)

def size {α : Type} [DecidableEq α] (read : Case → α) (y : α) :=
  cases8.countP (fun c => decide (read c = y))

theorem exhaustive : cases8.Nodup ∧ ∀ x : Case, x ∈ cases8 := by
  constructor
  · decide
  · rintro ⟨s,i,j⟩
    cases s <;> cases i <;> cases j <;> decide

theorem equal_groups (p q : Bool) :
    size input (p,q) = 2 ∧ size A (p,q) = 2 ∧ size B p = 4 ∧ size C (p,q) = 2 := by
  cases p <;> cases q <;> decide

def permitted (extend : Prop) (L v : Nat) :=
  (L=4 ∧ v=2 ∧ Recovers A required) ∨ (L=2 ∧ v=4 ∧ Recovers B required) ∨
  (extend ∧ L=4 ∧ v=2 ∧ Recovers C required)

theorem restricted {L v : Nat} : permitted False L v ↔ L=2 ∧ v=4 := by
  simp [permitted,A_fails,B_succeeds]

theorem extended {L v : Nat} : permitted True L v ↔ (L=2 ∧ v=4) ∨ (L=4 ∧ v=2) := by
  simp [permitted,A_fails,B_succeeds,C_succeeds]

theorem increase_forced (P : Prop) : (∀ L v, permitted P L v → 2 < v) ↔ ¬P := by
  constructor
  · intro h e
    exact Nat.lt_irrefl _ (h 4 2 (Or.inr (Or.inr ⟨e,rfl,rfl,C_succeeds⟩)))
  · intro h L v a
    rcases a with ⟨_,_,f⟩|⟨_,rfl,_⟩|⟨e,_⟩
    · exact (A_fails f).elim
    · decide
    · contradiction

abbrev Full (W : Type) := Bool × Bool × Bool × W
variable {W : Type}
def grow : Full W × Bool → Full (W × Bool)
  | ((s,i,j,w),a) => (s ^^ i,a,j,w,i)
def undoGrow : Full (W × Bool) → Full W × Bool
  | (d,a,j,w,i) => ((d ^^ i,i,j,w),a)
def exchange : Full W → Full W
  | (s,i,j,w) => (s ^^ i,j,i,w)
def undoExchange : Full W → Full W
  | (d,j,i,w) => (d ^^ i,i,j,w)

theorem grow_left (x : Full W × Bool) : undoGrow (grow x) = x := by
  rcases x with ⟨⟨s,i,j,w⟩,a⟩
  cases s <;> cases i <;> rfl
theorem grow_right (y : Full (W × Bool)) : grow (undoGrow y) = y := by
  rcases y with ⟨d,a,j,w,i⟩
  cases d <;> cases i <;> rfl
theorem exchange_left (x : Full W) : undoExchange (exchange x) = x := by
  rcases x with ⟨s,i,j,w⟩
  cases s <;> cases i <;> rfl
theorem exchange_right (y : Full W) : exchange (undoExchange y) = y := by
  rcases y with ⟨d,j,i,w⟩
  cases d <;> cases i <;> rfl

theorem renewal_counts (t : Nat) :
    4*(2*t)=2*(4*t) ∧ 4*(2*t)=8*t ∧ 2*(2*t)=4*t ∧ 8*(2*t)=2*(8*t) := by
  omega

end R2D231
