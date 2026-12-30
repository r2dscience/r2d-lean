import Std

/-!
# Addendum 248 — Formal passages and the scale of replacement

A passage is a word on one letter. Its letters are formal placeholders for one
repeatable replacement at a fixed comparison. No state is presumed occupied.
The answer function can distinguish failure of admissibility by a special value.
We prove the laws of substitution and their descent through contextual equality
directly on words, before taking any lengths.
-/

namespace R2D.Passages

abbrev Word := List Unit

/-- Replace each letter of the first passage by the whole second passage. -/
def subst : Word → Word → Word
  | [], _ => []
  | _ :: u, v => v ++ subst u v

theorem join_comm (u v : Word) : u ++ v = v ++ u := by
  have one (w : Word) : () :: w = w ++ [()] := by
    induction w with
    | nil => rfl
    | cons a w ih => cases a; exact congrArg (fun z => () :: z) ih
  induction u with
  | nil => simp
  | cons a u ih =>
    cases a
    rw [List.cons_append, ih, one (v ++ u), List.append_assoc, ← one]

theorem subst_unit_left (v : Word) : subst [()] v = v := by
  simp [subst]

theorem subst_unit_right (u : Word) : subst u [()] = u := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a; simp [subst, ih]

theorem subst_join_left (u v w : Word) :
    subst (u ++ v) w = subst u w ++ subst v w := by
  induction u with
  | nil => simp [subst]
  | cons a u ih => simp [subst, ih, List.append_assoc]

theorem subst_empty_right (u : Word) : subst u [] = [] := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [subst, ih]

theorem subst_join_right (u v w : Word) :
    subst u (v ++ w) = subst u v ++ subst u w := by
  induction u with
  | nil => rfl
  | cons a u ih =>
    simp only [subst, ih, List.append_assoc]
    rw [← List.append_assoc w, join_comm w (subst u v), List.append_assoc]

theorem subst_comm (u v : Word) : subst u v = subst v u := by
  induction u with
  | nil => exact (subst_empty_right v).symm
  | cons a u ih =>
    cases a
    change v ++ subst u v = subst v ([()] ++ u)
    rw [subst_join_right, subst_unit_right, ih]

theorem subst_assoc (u v w : Word) :
    subst (subst u v) w = subst u (subst v w) := by
  induction u with
  | nil => rfl
  | cons a u ih => simp [subst, subst_join_left, ih]

variable {α : Type} {answer : Word → α}

/-- Equality throughout all enclosing prefix and suffix tests. -/
def Same (answer : Word → α) (u v : Word) : Prop :=
  ∀ l r : Word, answer (l ++ u ++ r) = answer (l ++ v ++ r)

theorem same_refl (u : Word) : Same answer u u := fun _ _ => rfl

theorem same_symm {u v : Word} (h : Same answer u v) : Same answer v u :=
  fun l r => (h l r).symm

theorem same_trans {u v w : Word} (h : Same answer u v) (k : Same answer v w) :
    Same answer u w := fun l r => (h l r).trans (k l r)

theorem join_congr {u v u' v' : Word} (h : Same answer u u') (k : Same answer v v') :
    Same answer (u ++ v) (u' ++ v') := by
  intro l r
  calc
    _ = answer (l ++ (u' ++ v) ++ r) := by
      simpa only [List.append_assoc] using h l (v ++ r)
    _ = _ := by simpa only [List.append_assoc] using k (l ++ u') r

theorem subst_congr_right (u : Word) {v v' : Word} (h : Same answer v v') :
    Same answer (subst u v) (subst u v') := by
  induction u with
  | nil => exact same_refl []
  | cons _ u ih => exact join_congr h ih

theorem subst_congr {u v u' v' : Word} (h : Same answer u u') (k : Same answer v v') :
    Same answer (subst u v) (subst u' v') := by
  apply same_trans (subst_congr_right u k)
  rw [subst_comm u v', subst_comm u' v']
  exact subst_congr_right v' h

def contexts (answer : Word → α) : Setoid Word where
  r := Same answer
  iseqv := ⟨same_refl, same_symm, same_trans⟩

abbrev Classes (answer : Word → α) := Quotient (contexts answer)

def join (answer : Word → α) : Classes answer → Classes answer → Classes answer :=
  Quotient.lift₂ (fun u v : Word => Quotient.mk (contexts answer) (u ++ v))
    (fun _ _ _ _ h k => Quotient.sound (join_congr h k))

def scale (answer : Word → α) : Classes answer → Classes answer → Classes answer :=
  Quotient.lift₂ (fun u v : Word => Quotient.mk (contexts answer) (subst u v))
    (fun _ _ _ _ h k => Quotient.sound (subst_congr h k))

theorem classes_join_comm (x y : Classes answer) :
    join answer x y = join answer y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro u v
  exact congrArg (Quotient.mk (contexts answer)) (join_comm u v)

theorem classes_join_assoc (x y z : Classes answer) :
    join answer (join answer x y) z = join answer x (join answer y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro u v w
  exact congrArg (Quotient.mk (contexts answer)) (List.append_assoc u v w)

theorem classes_scale_comm (x y : Classes answer) :
    scale answer x y = scale answer y x := by
  refine Quotient.inductionOn₂ x y ?_
  intro u v
  exact congrArg (Quotient.mk (contexts answer)) (subst_comm u v)

theorem classes_scale_assoc (x y z : Classes answer) :
    scale answer (scale answer x y) z = scale answer x (scale answer y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro u v w
  exact congrArg (Quotient.mk (contexts answer)) (subst_assoc u v w)

theorem classes_distribute (x y z : Classes answer) :
    scale answer (join answer x y) z =
      join answer (scale answer x z) (scale answer y z) := by
  refine Quotient.inductionOn₃ x y z ?_
  intro u v w
  exact congrArg (Quotient.mk (contexts answer)) (subst_join_left u v w)

theorem length_join (u v : Word) : (u ++ v).length = u.length + v.length :=
  List.length_append

theorem length_subst (u v : Word) : (subst u v).length = u.length * v.length := by
  induction u with
  | nil => simp [subst]
  | cons a u ih => simp [subst, ih, Nat.succ_mul, Nat.add_comm]

/-! ## Reversible renewal of the comparison

We now use natural numbers for word lengths, independent of the multiplicity
of any subordinate state. Finite cover and cancellation are explicit hypotheses.
-/

def passage (n : Nat) : Word := List.replicate n ()

theorem passage_add (n k : Nat) : passage (n+k) = passage n ++ passage k := by
  induction n with
  | zero => simp [passage]
  | succ n ih => simp [Nat.succ_add, passage, List.replicate_succ] at ih ⊢

theorem word_eq_passage (u : Word) : passage u.length = u := by
  induction u with
  | nil => rfl
  | cons a u ih => cases a; simp [passage, List.replicate_succ] at ih ⊢; exact ih

theorem passage_mul (n k : Nat) : passage (n*k) = subst (passage n) (passage k) := by
  have h := word_eq_passage (subst (passage n) (passage k))
  rw [length_subst] at h
  simpa only [passage, List.length_replicate] using h

/-- The class of a formal string of n copies in the chosen enclosing comparison. -/
def atStep (answer : Word → α) (n : Nat) : Classes answer :=
  Quotient.mk (contexts answer) (passage n)

theorem atStep_iff {n k : Nat} :
    atStep answer n = atStep answer k ↔ Same answer (passage n) (passage k) :=
  ⟨fun h => Quotient.exact h, fun h => Quotient.sound h⟩

theorem atStep_add (answer : Word → α) (n k : Nat) :
    atStep answer (n+k) = join answer (atStep answer n) (atStep answer k) := by
  unfold atStep
  rw [passage_add]
  rfl

theorem atStep_mul (answer : Word → α) (n k : Nat) :
    atStep answer (n*k) = scale answer (atStep answer n) (atStep answer k) := by
  unfold atStep
  rw [passage_mul]
  rfl

theorem shift {n m : Nat} (h : atStep answer n = atStep answer m) (k : Nat) :
    atStep answer (n+k) = atStep answer (m+k) := by
  rw [atStep_add, atStep_add, h]

def Cancellable (answer : Word → α) : Prop :=
  ∀ i j, atStep answer (i+1) = atStep answer (j+1) → atStep answer i = atStep answer j

theorem cancel_block (h : Cancellable answer) (i j k : Nat)
    (he : atStep answer (i+k) = atStep answer (j+k)) : atStep answer i = atStep answer j := by
  induction k with
  | zero => exact he
  | succ k ih => exact ih (h (i+k) (j+k) he)

/-- A finite cover of an infinite list of terms forces a collision. -/
theorem cover_collision {β : Type} (cover : List β) (f : Nat → β)
    (hf : ∀ n, f n ∈ cover) : ∃ i j, i < j ∧ f i = f j := by
  induction cover generalizing f with
  | nil => have hh := hf 0; simp at hh
  | cons a rest ih =>
    by_cases ha : ∃ i, f i = a
    · obtain ⟨i, hi⟩ := ha
      by_cases hb : ∃ k, f (i+1+k) = a
      · obtain ⟨k, hk⟩ := hb
        exact ⟨i, i+1+k, by omega, hi.trans hk.symm⟩
      · have sub (k : Nat) : f (i+1+k) ∈ rest := by
          rcases List.mem_cons.mp (hf (i+1+k)) with e | h
          · exact False.elim (hb ⟨k, e⟩)
          · exact h
        obtain ⟨x,y,lt,e⟩ := ih (fun k => f (i+1+k)) sub
        exact ⟨i+1+x, i+1+y, by omega, e⟩
    · exact ih f (fun n => (List.mem_cons.mp (hf n)).resolve_left (fun e => ha ⟨n,e⟩))

structure LeastPeriod (answer : Word → α) (m : Nat) : Prop where
  pos : 0 < m
  back : atStep answer m = atStep answer 0
  least : ∀ k, 0 < k → k < m → atStep answer k ≠ atStep answer 0

theorem leastPeriod_of_return {n : Nat} (hn : 0 < n)
    (h : atStep answer n = atStep answer 0) : ∃ m, LeastPeriod answer m := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h' : ∃ k, 0 < k ∧ k < n ∧ atStep answer k = atStep answer 0
    · obtain ⟨k, pos, lt, back⟩ := h'
      exact ih k lt pos back
    · exact ⟨n, hn, h, fun k pos lt back => h' ⟨k, pos, lt, back⟩⟩

theorem finite_reversible_period (cover : List (Classes answer))
    (hf : ∀ n, atStep answer n ∈ cover) (h : Cancellable answer) :
    ∃ m, LeastPeriod answer m := by
  obtain ⟨i,j,lt,e⟩ := cover_collision cover (atStep answer) hf
  have eq : atStep answer ((j-i)+i) = atStep answer (0+i) := by
    rw [Nat.sub_add_cancel (by omega), Nat.zero_add, e]
  exact leastPeriod_of_return (n := j-i) (by omega) (cancel_block h (j-i) 0 i eq)

theorem return_reduces {m : Nat} (h : LeastPeriod answer m) (n : Nat) :
    atStep answer n = atStep answer (n % m) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases lt : n < m
    · rw [Nat.mod_eq_of_lt lt]
    · have le : n ≥ m := by omega
      have eq := shift h.back (n-m)
      rw [Nat.add_sub_of_le le, Nat.zero_add] at eq
      have pos := h.pos
      rw [Nat.mod_eq_sub_mod le]
      exact eq.trans (ih (n-m) (by omega))

theorem separate_early {m : Nat} (h : LeastPeriod answer m) {i j : Nat}
    (lt : i < j) (hj : j < m) : atStep answer i ≠ atStep answer j := by
  intro e
  have back := shift e (m-j)
  rw [Nat.add_sub_of_le (by omega : j ≤ m), h.back] at back
  exact h.least (i+(m-j)) (by omega) (by omega) back

theorem period_iff_mod {m : Nat} (h : LeastPeriod answer m) (i j : Nat) :
    atStep answer i = atStep answer j ↔ i % m = j % m := by
  rw [return_reduces h i, return_reduces h j]
  constructor
  · intro he
    have hi := Nat.mod_lt i h.pos
    have hj := Nat.mod_lt j h.pos
    rcases Nat.lt_trichotomy (i % m) (j % m) with lt | eq | gt
    · exact False.elim (separate_early h lt hj he)
    · exact eq
    · exact False.elim (separate_early h gt hi he.symm)
  · intro e; rw [e]

theorem inverse_at_last {m : Nat} (h : LeastPeriod answer m) :
    join answer (atStep answer 1) (atStep answer (m-1)) = atStep answer 0 ∧
    join answer (atStep answer (m-1)) (atStep answer 1) = atStep answer 0 := by
  have pos := h.pos
  rw [← atStep_add, ← atStep_add, show 1+(m-1) = m by omega, show m-1+1 = m by omega]
  exact ⟨h.back,h.back⟩

theorem distinct_inverse_iff {m : Nat} (h : LeastPeriod answer m) :
    atStep answer 1 ≠ atStep answer (m-1) ↔ 2 < m := by
  have pos := h.pos
  rw [Ne, period_iff_mod h]
  by_cases small : m = 1
  · subst m; decide
  · rw [Nat.mod_eq_of_lt (by omega : 1 < m), Nat.mod_eq_of_lt (by omega : m-1 < m)]
    omega

end R2D.Passages
