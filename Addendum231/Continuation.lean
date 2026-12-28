/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std
namespace R2D231.Continuation

/-- Pigeonhole principle for the first k+1 entries of a sequence. -/
theorem collision (k : Nat) (f : Nat → Nat) (b : ∀ i, f i < k) :
    ∃ i j, i < j ∧ j ≤ k ∧ f i = f j := by
  induction k generalizing f with
  | zero => exact (Nat.not_lt_zero _ (b 0)).elim
  | succ k ih =>
    by_cases e : ∃ r, r < k+1 ∧ f (r+1) = f 0
    · obtain ⟨r,lt,h⟩ := e
      exact ⟨0,r+1, by omega, by omega,h.symm⟩
    have kp : 0 < k := by
      have v := b 1
      have w := b 0
      have u : f 1 ≠ f 0 := fun z => e ⟨0,by omega,z⟩
      omega
    let g := fun r => if f (r+1) < f 0 then f (r+1) else f (r+1)-1
    have ne : ∀ r, r < k+1 → f (r+1) ≠ f 0 := fun r h eq => e ⟨r,h,eq⟩
    have small : ∀ r, g r < k := by
      intro r
      have := b (r+1)
      have := b 0
      unfold g
      split <;> omega
    obtain ⟨i,j,lt,le,eq⟩ := ih g small
    refine ⟨i+1,j+1,by omega,by omega,?_⟩
    have := ne i (by omega)
    have := ne j (by omega)
    unfold g at eq
    split at eq <;> split at eq <;> omega

/-- true marks a strict increase. false marks a unit factor.
Every edge used by a finite or infinite walk has the indicated effect. -/
structure System where
  edge : Nat → Nat → Bool → Prop
  start : Nat
  k : Nat
  bounded : ∀ x y b, edge x y b → x < k

structure Run (S : System) where
  state : Nat → Nat
  strict : Nat → Bool
  beginAt : state 0 = S.start
  step : ∀ i, S.edge (state i) (state (i+1)) (strict i)

variable {S : System}
def UnitCycle (S : System) : Prop :=
  ∃ (f : Nat → Nat) (g : Nat → Bool) (i j : Nat),
    f 0 = S.start ∧ i < j ∧ f i = f j ∧
    (∀ n, n < j → S.edge (f n) (f (n+1)) (g n)) ∧
    (∀ n, i ≤ n → n < j → g n = false)

theorem within_window (no : ¬ UnitCycle S) (r : Run S) (a : Nat) :
    ∃ n, a ≤ n ∧ n < a+S.k ∧ r.strict n = true := by
  obtain ⟨i,j,lt,le,e⟩ := collision S.k (fun t => r.state (a+t))
    (fun t => S.bounded _ _ _ (r.step (a+t)))
  apply Classical.byContradiction
  intro h
  apply no
  refine ⟨r.state,r.strict,a+i,a+j,r.beginAt,by omega,e,fun n _ => r.step n,?_⟩
  intro n lo hi
  cases g : r.strict n with
  | false => rfl
  | true => exact (h ⟨n,by omega,by omega,g⟩).elim

/-- Follow a prefix and restart the cycle whenever the last edge is used. -/
def index (i j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => let t := index i j n
           if t+1 = j then i else t+1

theorem index_bounds {i j : Nat} (lt : i < j) (n : Nat) :
    index i j n < j ∧ (index i j n = n ∨ i ≤ index i j n) := by
  induction n with
  | zero => show 0 < j ∧ (0 = 0 ∨ i ≤ 0); omega
  | succ n ih =>
    rw [index]
    split <;> omega

theorem repeat_cycle (h : UnitCycle S) :
    ∃ (r : Run S) (a : Nat), ∀ n, a ≤ n → r.strict n = false := by
  obtain ⟨f,g,i,j,h0,lt,eq,s,t⟩ := h
  have adj : ∀ n, f (index i j (n+1)) = f (index i j n+1) := by
    intro n
    rw [index]
    split
    · rename_i e
      rw [e,eq]
    · rfl
  have edge : ∀ n, S.edge (f (index i j n)) (f (index i j (n+1))) (g (index i j n)) := by
    intro n
    rw [adj]
    exact s _ (index_bounds lt n).1
  refine ⟨⟨fun n => f (index i j n),fun n => g (index i j n),h0,edge⟩,i,?_⟩
  intro n hn
  have b := index_bounds lt n
  exact t _ (by omega) b.1

theorem infinite_iff :
    (∀ (r : Run S) a, ∃ n, a ≤ n ∧ r.strict n = true) ↔ ¬ UnitCycle S := by
  constructor
  · intro h cy
    obtain ⟨r,a,h'⟩ := repeat_cycle cy
    obtain ⟨n,le,e⟩ := h r a
    have := h' n le
    simp [this] at e
  · intro no r a
    obtain ⟨n,le,_,e⟩ := within_window no r a
    exact ⟨n,le,e⟩

end R2D231.Continuation
