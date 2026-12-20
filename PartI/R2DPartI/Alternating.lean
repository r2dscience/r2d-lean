import R2DPartI.Boundary
import R2DPartI.Convergence

/-!
# Exhaustive exchange and unequal native multiplicities

One boundary admits two alternatives in readable class H and four in L.
A separate enclosing comparison admits all exchanges across the split
in both directions. Its incidence tags distinguish the compatible pair
and the source class. Only the readable class passes from one exchange
to the next. Each incidence contributes one visit at its source, avoiding
a second count of the closing cut.

This tests a proposed deduction of proportional occurrence from complete
coverage. The uniform condition below quantifies over all admitted long
records. Part I §3.4 leaves physical resolution and its tolerance open.
See also Addenda 151 §§151.5–7 and 152 §§152.4–5.
-/

set_option autoImplicit false

namespace R2D.PartI.Alternating
open ReplacementBalance ReturnCriterion Convergence

/-- True denotes H, false denotes L. The two letters name readable
classes here, independently of the opposed-leg comparison of P3. -/
def owner : Boundary (Fin 2 ⊕ Fin 4) Bool :=
  Boundary.unrestricted (Sum.elim (fun _ => true) (fun _ => false))

private def highFiber : owner.Fiber true ≃ Fin 2 where
  toFun x := match x with
    | ⟨⟨.inl i, _⟩, _⟩ => i
    | ⟨⟨.inr _, _⟩, h⟩ => False.elim (Bool.false_ne_true h)
  invFun i := ⟨⟨.inl i, trivial⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨i | i, _⟩, h⟩
    · rfl
    · exact False.elim (Bool.false_ne_true h)
  right_inv _ := rfl

private def lowFiber : owner.Fiber false ≃ Fin 4 where
  toFun x := match x with
    | ⟨⟨.inl _, _⟩, h⟩ => False.elim (Bool.false_ne_true h.symm)
    | ⟨⟨.inr j, _⟩, _⟩ => j
  invFun j := ⟨⟨.inr j, trivial⟩, rfl⟩
  left_inv := by
    rintro ⟨⟨i | i, _⟩, h⟩
    · exact False.elim (Bool.false_ne_true h.symm)
    · rfl
  right_inv _ := rfl

private theorem card_by_equiv {X : Type} (f : Fintype X) {n : ℕ} (e : X ≃ Fin n) :
    @Fintype.card X f = n := by
  letI := f
  exact (Fintype.card_congr e).trans (Fintype.card_fin n)

theorem native_counts : owner.W true = 2 ∧ owner.W false = 4 := by
  constructor <;> unfold Boundary.W fiberCount <;> apply card_by_equiv
  · exact highFiber
  · exact lowFiber

/-- Each directed exchange has its own enclosing tag. -/
structure Tag where
  fromH : Bool
  high : Fin 2
  low : Fin 4
  deriving DecidableEq

def Step (a : Bool) (e : Tag) (b : Bool) : Prop :=
  a = e.fromH ∧ b = !e.fromH

def visitH (e : Tag) : ℕ := if e.fromH then 1 else 0
def visitL (e : Tag) : ℕ := if e.fromH then 0 else 1

theorem count_once (xs : List Tag) :
    total visitH xs + total visitL xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons t xs ih =>
    simp only [total, List.map_cons, List.sum_cons, List.length_cons] at ih ⊢
    unfold visitH visitL at *
    cases t.fromH <;> simp <;> omega

/-- The imbalance of visits depends only on the readable endpoints. -/
theorem closed_equal {a : Bool} {xs : List Tag} (p : Admitted Step a xs a) :
    total visitH xs = total visitL xs := by
  have h := balance_on_return 1 1 visitH visitL (fun b => if b then 1 else 0)
    (by
      rintro _ e _ ⟨rfl, rfl⟩
      cases he : e.fromH <;> simp [gap, visitH, visitL, he]) p
  simp only [gap, Nat.cast_one, one_mul] at h
  omega

/-- All finite families of closed records balance, including any exhaustive
enumeration with a length bound. Different records may start at different cuts. -/
theorem family_equal {I : Type} (s : Finset I) (start : I → Bool)
    (records : I → List Tag)
    (p : ∀ i ∈ s, Admitted Step (start i) (records i) (start i)) :
    (∑ i ∈ s, total visitH (records i)) = ∑ i ∈ s, total visitL (records i) :=
  Finset.sum_congr rfl fun i hi => closed_equal (p i hi)

/-- The exact error for any positive equal visit totals, including a pooled
family. The occurrence ratio is one and the native ratio is two. -/
theorem log_error {h l : ℕ} (pos : 0 < h) (same : h = l) :
    |Real.log ((l : ℝ) / h) - Real.log ((owner.W false : ℝ) / owner.W true)| =
      Real.log 2 := by
  rw [← same, div_self (Nat.cast_pos.mpr pos : (0 : ℝ) < h).ne', Real.log_one,
    native_counts.1, native_counts.2, zero_sub, abs_neg]
  norm_num
  exact (Real.log_pos (by norm_num : (1 : ℝ) < 2)).le

/-- An explicit complete record, with every directed pair represented. -/
def tour : List Tag :=
  [⟨true,0,0⟩, ⟨false,1,0⟩, ⟨true,1,1⟩, ⟨false,0,1⟩,
   ⟨true,0,2⟩, ⟨false,1,2⟩, ⟨true,1,3⟩, ⟨false,0,3⟩,
   ⟨true,0,1⟩, ⟨false,1,1⟩, ⟨true,1,0⟩, ⟨false,0,0⟩,
   ⟨true,0,3⟩, ⟨false,1,3⟩, ⟨true,1,2⟩, ⟨false,0,2⟩]

theorem tour_closed : Admitted Step true tour true := by
  unfold tour
  repeat' refine .cons ⟨rfl, rfl⟩ ?_
  exact .nil _

theorem exhaustive (e : Tag) : tour.count e = 1 := by
  rcases e with ⟨a, i, j⟩
  revert a i j
  decide +kernel

theorem tour_counts :
    tour.length = 16 ∧ total visitH tour = 8 ∧ total visitL tour = 8 := by
  decide +kernel

theorem replication (n : ℕ) :
    let xs := (List.replicate n tour).flatten
    Admitted Step true xs true ∧ total visitH xs = n * 8 ∧ total visitL xs = n * 8 ∧
      ∀ e : Tag, xs.count e = n := by
  dsimp only
  refine ⟨repeat_return tour_closed n, ?_, ?_, ?_⟩
  · rw [total_repeat, tour_counts.2.1]
  · rw [total_repeat, tour_counts.2.2]
  · intro e
    induction n with
    | zero => simp
    | succ n ih =>
      rw [List.replicate_succ, List.flatten_cons, List.count_append, exhaustive, ih, Nat.add_comm]

/-- Any requested lower bound can be exceeded for *each* admissible
incidence, with the same positive log error on the whole closed record. -/
theorem arbitrarily_large (N : ℕ) :
    ∃ xs, Admitted Step true xs true ∧ N < xs.length ∧ (∀ e : Tag, N < xs.count e) ∧
      |Real.log ((total visitL xs : ℝ) / total visitH xs) -
        Real.log ((owner.W false : ℝ) / owner.W true)| = Real.log 2 := by
  obtain ⟨p, h, l, counts⟩ := replication (N + 1)
  refine ⟨_, p, ?_, fun e => ?_, log_error ?_ (h.trans l.symm)⟩
  · rw [← count_once, h, l]
    omega
  · rw [counts]
    exact Nat.lt_succ_self N
  · rw [h]
    omega

/-- The strong universal form of P1 fails even though every directed
alternative pair can recur arbitrarily often in a complete record. -/
theorem not_uniform : ¬ UniformP1 (owner.W true) (owner.W false) visitH visitL Step := by
  rw [native_counts.1, native_counts.2]
  intro h
  have b := balanced_of_uniform 2 4 visitH visitL (by decide) (by decide) h
    true tour tour_closed
  rw [discrepancy, tour_counts.2.1, tour_counts.2.2] at b
  exact (by decide : gap 2 4 8 8 ≠ 0) b

end R2D.PartI.Alternating
