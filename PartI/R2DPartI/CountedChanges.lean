import R2DPartI.MajorityDepth

/-!
# From configurations of actual places to counts of permitted comparisons

A configuration is a classification of simultaneous places. The class
called B is the minority (represented here by false). Only the family of
permitted local substitutions is used to count further comparisons.
There is no assumption about which substitutions occur or how often.
-/

set_option autoImplicit false
namespace R2D.PartI.CountedChanges
open Finset MajorityDepth

variable {N m : ℕ}

abbrev Pattern (n : ℕ) := Fin n → Bool

def minority (p : Pattern N) : ℕ := (univ.filter fun i => p i = false).card

def change (p : Pattern N) (j : Fin N) : Pattern N :=
  fun i => if i = j then !p i else p i

theorem changed (p : Pattern N) (j : Fin N) :
    minority (change p j) = if p j = false then minority p - 1 else minority p + 1 := by
  have hj : j ∈ (univ : Finset (Fin N)) := mem_univ j
  have common :
      ∑ i ∈ univ.erase j, (if change p j i = false then 1 else 0 : ℕ) =
      ∑ i ∈ univ.erase j, (if p i = false then 1 else 0 : ℕ) := by
    apply sum_congr rfl
    intro i hi
    simp [change, (mem_erase.mp hi).1]
  unfold minority
  rw [card_filter, card_filter, ← add_sum_erase _ _ hj, ← add_sum_erase _ _ hj, common]
  cases h : p j <;> simp [change, h]
  omega

/-- Sum over the actually occupied sites of the given configuration. -/
def continuations (m : ℕ) : ℕ → Pattern N → ℕ
  | 0, p => if 1 ≤ minority p ∧ minority p ≤ m then 1 else 0
  | d+1, p => if 1 ≤ minority p ∧ minority p ≤ m then
      ∑ j, continuations m d (change p j)
    else 0

private theorem complement (p : Pattern N) :
    (univ.filter fun i => ¬ p i = false).card = N - minority p := by
  have h : minority p + (univ.filter fun i => ¬ p i = false).card = N := by
    rw [minority, card_filter, card_filter, ← sum_add_distrib]
    have e (i : Fin N) :
        (if p i = false then 1 else 0 : ℕ) + (if ¬ p i = false then 1 else 0 : ℕ) = 1 := by
      split <;> simp_all
    simp only [e, sum_const, card_univ, Fintype.card_fin]
    simp
  omega

/-- The recursion on the number of B places follows from the rule on
configurations. No permutation between actual configurations is needed. -/
theorem recurrence (p : Pattern N) (d m : ℕ) :
    continuations m d p = ways N m d (minority p) := by
  induction d generalizing p with
  | zero => rfl
  | succ d ih =>
    rw [continuations, ways]
    split
    · have e (j : Fin N) : continuations m d (change p j) =
          if p j = false then ways N m d (minority p - 1) else ways N m d (minority p + 1) := by
        rw [ih, changed]
        split <;> rfl
      simp only [e, sum_ite, sum_const, complement]
      rfl
    · rfl

/-- Identifies the occupancy profile, which leaves the locations open. -/
theorem iff_equal (p q : Pattern N) (majority : 2*m < N)
    (hp : 1 ≤ minority p ∧ minority p ≤ m) (hq : 1 ≤ minority q ∧ minority q ≤ m) :
    (∀ d, 1 ≤ d → d ≤ m/2 → continuations m d p = continuations m d q) ↔
      minority p = minority q := by
  simp only [recurrence]
  exact identifies majority hp hq

/-- Every minority count used in the sharpness argument is realizable. -/
def initial (N k : ℕ) : Pattern N := fun i => decide (k ≤ i.val)

theorem realize {k : ℕ} (h : k ≤ N) : minority (initial N k) = k := by
  have sub : univ.filter (fun i => initial N k i = false) =
      univ.image (fun j : Fin k => (⟨j.val, lt_of_lt_of_le j.isLt h⟩ : Fin N)) := by
    ext i
    rw [mem_filter, mem_image, and_iff_right (mem_univ _)]
    simp only [initial, decide_eq_false_iff_not, not_le]
    constructor
    · intro u
      exact ⟨⟨i.val,u⟩,mem_univ _,rfl⟩
    · rintro ⟨j, _, rfl⟩
      exact j.isLt
  rw [minority, sub, card_image_of_injective _ (by
    intro i j e
    exact Fin.ext (congrArg (fun z : Fin N => z.val) e)), card_univ, Fintype.card_fin]

/-- A physical assignment of places attains each unresolved pair. -/
theorem insufficient (h : 2*m < N) {d : ℕ} (short : d < m/2) :
    ∃ p q : Pattern N, 1 ≤ minority p ∧ minority p < minority q ∧ minority q ≤ m ∧
      ∀ e ≤ d, continuations m e p = continuations m e q := by
  obtain ⟨i,j,hi,lt,hj,rest⟩ := sharp (N := N) (by omega) short
  refine ⟨initial N i, initial N j, ?_⟩
  simpa only [recurrence, realize (N := N) (k := i) (by omega),
    realize (N := N) (k := j) (by omega)] using
    (show 1 ≤ i ∧ i < j ∧ j ≤ m ∧ ∀ e ≤ d, ways N m e i = ways N m e j from
      ⟨hi,lt,hj,rest⟩)

end R2D.PartI.CountedChanges
