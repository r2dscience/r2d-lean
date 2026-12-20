import R2DPartI.StableReading
import Mathlib.Tactic.Ring

/-!
# Occupancy recovered from simultaneous substitutions

The enclosure supplies a number b of admissible alternatives for each
occupied place, apart from leaving it unchanged. For this comparison
it admits all independent products and distinguishes assignments.
It reports only how many joint choices replace exactly k places. There
is no order among the changes and no observation of the selected places.

The theorem identifies the multiset of local counts. Occupancy by class
is then determined precisely up to merging classes with equal b.
-/

set_option autoImplicit false
namespace R2D.PartI.SimultaneousChoices

/-- Disjoint alternatives: leave the first place alone, or use one
of its b replacements and choose one fewer among the remaining places. -/
def choices : List ℕ → ℕ → ℕ
  | _, 0 => 1
  | [], _+1 => 0
  | b::bs, k+1 => choices bs (k+1) + b * choices bs k

theorem none (bs : List ℕ) : choices bs 0 = 1 := by cases bs <;> rfl

theorem zero_above (bs : List ℕ) {k : ℕ} (gt : bs.length < k) : choices bs k = 0 := by
  induction bs generalizing k with
  | nil => cases k <;> simp_all [choices]
  | cons b bs ih =>
    rw [List.length_cons] at gt
    cases k with
    | zero => omega
    | succ k =>
      rw [choices, ih (k := k+1) (by omega), ih (k := k) (by omega), mul_zero, add_zero]

theorem all_places (bs : List ℕ) : choices bs bs.length = bs.prod := by
  induction bs with
  | nil => rfl
  | cons b bs ih =>
    rw [List.length_cons, choices, zero_above _ (by omega), ih, zero_add, List.prod_cons]

theorem single (bs : List ℕ) : choices bs 1 = bs.sum := by
  induction bs with
  | nil => rfl
  | cons b bs ih => rw [choices, none, ih, mul_one, add_comm, List.sum_cons]

theorem permuted {xs ys : List ℕ} (p : xs.Perm ys) (k : ℕ) :
    choices xs k = choices ys k := by
  induction p generalizing k with
  | nil => rfl
  | cons b _ ih =>
    cases k with
    | zero => rfl
    | succ k => rw [choices, choices, ih, ih]
  | swap x y l =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => simp only [choices, none]; ring
      | succ k => simp only [choices]; ring
  | trans _ _ ih jh => exact (ih k).trans (jh k)

/-- Signed integers appear only in this algebraic verification.
All input counts and all admissible families have natural sizes. -/
def evaluate (f : ℕ → ℕ) (z : ℤ) : ℕ → ℤ
  | 0 => f 0
  | n+1 => z * evaluate f z n + f (n+1)

theorem expand (b : ℕ) (bs : List ℕ) (z : ℤ) (n : ℕ) :
    evaluate (choices (b::bs)) z (n+1) =
      (z+b) * evaluate (choices bs) z n + choices bs (n+1) := by
  induction n with
  | zero => simp only [evaluate, choices, none, Nat.cast_add, Nat.cast_mul, Nat.cast_one]; ring
  | succ n ih =>
    rw [evaluate, ih, evaluate, choices]
    push_cast
    ring

theorem root (bs : List ℕ) (a : ℕ) :
    evaluate (choices bs) (-(a : ℤ)) bs.length = 0 ↔ a ∈ bs := by
  induction bs with
  | nil => simp [evaluate, none]
  | cons b bs ih =>
    rw [List.length_cons, expand, zero_above _ (by omega), Nat.cast_zero, add_zero,
      mul_eq_zero, ih, List.mem_cons]
    simp only [neg_add_eq_zero, Nat.cast_inj]

theorem cancel (a : ℕ) {xs ys : List ℕ}
    (eq : ∀ k, choices (a::xs) k = choices (a::ys) k) (k : ℕ) :
    choices xs k = choices ys k := by
  induction k with
  | zero => rw [none, none]
  | succ k ih =>
    have e := eq (k+1)
    rw [choices, choices, ih] at e
    exact Nat.add_right_cancel e

/-- Recover one capacity, cancel that place, and proceed on the
remaining counts. The common total number of places is required when
a place has no available alternative. -/
theorem recover {xs ys : List ℕ} (len : xs.length = ys.length)
    (eq : ∀ k, choices xs k = choices ys k) : xs.Perm ys := by
  induction xs generalizing ys with
  | nil => rw [List.eq_nil_of_length_eq_zero len.symm]
  | cons a xs ih =>
    have mem : a ∈ ys := by
      apply (root ys a).mp
      rw [← len, ← funext eq]
      exact (root (a::xs) a).mpr List.mem_cons_self
    have perm := List.perm_cons_erase mem
    refine (List.Perm.cons a (ih ?_ (cancel a (fun k => (eq k).trans (permuted perm k))))).trans
      perm.symm
    rw [List.length_erase_of_mem mem, ← len]
    simp

theorem complete {xs ys : List ℕ} (len : xs.length = ys.length) :
    (∀ k, 1 ≤ k → k ≤ xs.length → choices xs k = choices ys k) ↔ xs.Perm ys := by
  refine ⟨fun h => recover len ?_, fun p k _ _ => permuted p k⟩
  intro k
  by_cases z : k = 0
  · subst k; rw [none, none]
  by_cases bound : k ≤ xs.length
  · exact h _ (by omega) bound
  rw [zero_above xs (by omega), zero_above ys (by omega)]

theorem occupancy {M : Type} [DecidableEq M] (b : M → ℕ) (sep : Function.Injective b)
    {xs ys : List M} (len : xs.length = ys.length) :
    (∀ k, 1 ≤ k → k ≤ xs.length → choices (xs.map b) k = choices (ys.map b) k) ↔
      ∀ i, xs.count i = ys.count i := by
  have eq : (xs.map b).length = (ys.map b).length := by simpa using len
  rw [← List.perm_iff_count]
  constructor
  · intro h
    have p := (complete eq).mp (by simpa using h)
    apply List.perm_iff_count.mpr
    intro i
    rw [← List.count_map_of_injective xs b sep i,
        ← List.count_map_of_injective ys b sep i, p.count_eq]
  · intro p k _ _
    exact permuted (p.map b) k

/-- With indistinguishable branching, even all orders together can
fail for two positive classes at fixed total. -/
theorem collision {M : Type} (b : M → ℕ) {x y : M} (ne : x ≠ y) (eq : b x = b y) :
    (∀ k, choices ([x,x,y].map b) k = choices ([x,y,y].map b) k) ∧
      ¬ [x,x,y].Perm [x,y,y] := by
  classical
  constructor
  · intro k; simp [eq]
  · intro p
    have h := p.count_eq x
    simp [List.count_cons, ne, Ne.symm ne] at h

/-- Even with all classes represented, the first and last counts may
agree. The two-place comparison then detects a distinction. -/
theorem middle :
    let a := [1,2,6,9,1,6,6]
    let b := [1,2,6,9,2,2,9]
    choices a 1 = 31 ∧ choices b 1 = 31 ∧
    choices a 7 = 3888 ∧ choices b 7 = 3888 ∧
    choices a 2 = 383 ∧ choices b 2 = 375 := by decide +kernel

end R2D.PartI.SimultaneousChoices
