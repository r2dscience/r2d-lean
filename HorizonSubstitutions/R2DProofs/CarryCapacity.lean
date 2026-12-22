import R2DPartI.Boundary
import R2DPartI.Carry
import Mathlib.Data.Set.Finite.Range
import Mathlib.SetTheory.Cardinal.Finite

/-!
# When successive carries inherit a finite bound

A read determined by the preceding read cannot split any of its fibers.
A different construction admits a new pair of peers at each level.
The same local rule loses the individual choices at every pair, while the
number of attained joint labels grows. These are comparisons of complete
tuples, with no path or time evolution assigned to an individual microstate.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.CarryCapacity
open R2D.PartI R2D.PartI.Carry

variable {X : Type} {Y : ℕ → Type}

/-- No finiteness of X, and no common alphabet, is needed. -/
theorem inherited (p : (n : ℕ) → X → Y n)
    (step : ∀ n, Determines (p n) (p (n+1))) (h : Finite (Set.range (p 0)))
    (n : ℕ) :
    Determines (p 0) (p n) ∧ Finite (Set.range (p n)) ∧
    Nat.card (Set.range (p n)) ≤ Nat.card (Set.range (p 0)) := by
  have carry : Determines (p 0) (p n) := by
    apply (determines_iff _ _).mpr
    intro x y e
    induction n with
    | zero => exact e
    | succ i ih => exact (determines_iff _ _).mp (step i) x y ih
  refine ⟨carry, ?_⟩
  obtain ⟨d, hd⟩ := carry
  have mem (z : Set.range (p 0)) : d z ∈ Set.range (p n) := by
    rcases z with ⟨_, x, rfl⟩
    exact ⟨x, (hd x).symm⟩
  let f : Set.range (p 0) → Set.range (p n) := fun z => ⟨d z, mem z⟩
  have onto : Function.Surjective f := by
    rintro ⟨_, x, rfl⟩
    exact ⟨Set.rangeFactorization (p 0) x, Subtype.ext (hd x)⟩
  exact ⟨Finite.of_surjective f onto, Nat.card_le_card_of_surjective f onto⟩

abbrev Marks (n : ℕ) := Fin n → Bool
abbrev Joint (n : ℕ) := Marks n × Marks n

/-- A mark at each position records whether the two peers disagree. -/
def merge (n : ℕ) (w : Joint n) : Marks n := fun i => w.1 i != w.2 i

def enclosing (n : ℕ) := Boundary.unrestricted (merge n)

def extend {n : ℕ} (a b : Bool) (w : Joint n) : Joint (n+1) :=
  (Fin.cons a w.1, Fin.cons b w.2)

/-- The old result and a fresh comparison determine the new result. -/
theorem recursion {n : ℕ} (a b : Bool) (w : Joint n) :
    merge (n+1) (extend a b w) = Fin.cons (a != b) (merge n w) := by
  funext i
  cases i using Fin.cases <;> simp [merge, extend]

theorem fresh_split (n : ℕ) :
    ¬ Determines (fun w : Joint n × Bool × Bool => merge n w.1)
      (fun w => merge (n+1) (extend w.2.1 w.2.2 w.1)) := by
  intro h
  let z : Joint n := (fun _ => false, fun _ => false)
  have e := (determines_iff _ _).mp h (z,false,false) (z,false,true) rfl
  exact Bool.false_ne_true (congrFun e 0)

/-- One free peer per pair indexes the complete fiber exactly. -/
def fiber {n : ℕ} (z : Marks n) : Marks n ≃ {w : Joint n // merge n w = z} where
  toFun u := ⟨(u, fun i => u i != z i), by
    funext i
    change (u i != (u i != z i)) = z i
    cases u i <;> simp⟩
  invFun w := w.val.1
  left_inv _ := rfl
  right_inv w := by
    apply Subtype.ext
    refine Prod.ext rfl ?_
    funext i
    change (w.val.1 i != z i) = w.val.2 i
    rw [← congrFun w.property i]
    unfold merge
    cases w.val.1 i <;> simp

private theorem fiber_card {A B : Type} [Fintype A] (f : A → B) (b : B) :
    fiberCount f b = Nat.card {x : A // f x = b} := Nat.card_eq_fintype_card.symm

theorem multiplicity {n : ℕ} (z : Marks n) : (enclosing n).W z = 2 ^ n := by
  rw [enclosing, Boundary.unrestricted_W, fiber_card,
    Nat.card_congr (fiber z).symm, Nat.card_eq_fintype_card]
  simp [Marks, Fintype.card_fun]

theorem no_recovery (n : ℕ) : ¬ Determines (merge (n+1)) id := by
  intro h
  let e := fiber (n := n+1) (fun _ => false)
  let x := e (fun _ => false)
  let y := e (fun _ => true)
  have eq := (determines_iff _ _).mp h x.val y.val (x.property.trans y.property.symm)
  exact Bool.false_ne_true (congrFun (congrArg Prod.fst eq) 0)

theorem attained (n : ℕ) : Nat.card (Set.range (merge n)) = 2 ^ n := by
  have onto : Function.Surjective (merge n) := fun z =>
    let w := fiber z (fun _ => false)
    ⟨w.val, w.property⟩
  rw [Set.range_eq_univ.mpr onto, Nat.card_congr (Equiv.Set.univ _),
    Nat.card_eq_fintype_card]
  simp [Marks, Fintype.card_fun]

/-- Arbitrarily large finite joint capacities, even at positive levels
where every output has multiple complete realizations. -/
theorem unbounded (K : ℕ) : ∃ n : ℕ, K < Nat.card (Set.range (merge n)) ∧
    (∀ z, 2 ≤ (enclosing n).W z) ∧ ¬ Determines (merge n) id := by
  refine ⟨K+1, ?_, ?_, no_recovery K⟩
  · rw [attained]
    exact lt_trans (Nat.lt_succ_self K) Nat.lt_two_pow_self
  · intro z
    rw [multiplicity]
    exact le_trans (Nat.succ_le_succ (Nat.succ_pos K)) Nat.lt_two_pow_self

end R2D.Proofs.CarryCapacity
