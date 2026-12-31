import R2D.Exchange

/-!
# What the two separate rows leave undetermined

Lists enumerate possible assignments. To read lengths as numbers of distinct
assignments use duplicate-free lists, as in the four-place example.
All identities for products below also hold as weighted counts if entries recur.
-/

namespace R2D.Geometry.Multiplicity

open R2D.Geometry.Exchange

def pairs (xs : List α) (ys : List β) : List (α × β) :=
  xs.flatMap fun x => ys.map fun y => (x, y)

def copies (xs : List α) : List (α × α) := xs.map fun x => (x, x)

theorem total_pairs (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    change ((ys.map fun y => (a, y)) ++ pairs xs ys).length = _
    rw [List.length_append, List.length_map, ih, List.length_cons,
      Nat.add_mul, Nat.one_mul, Nat.add_comm]

/-- The product rule requires that *every* pair be allowed. -/
theorem joint_counts (xs : List α) (ys : List β) (p : α → Bool) (q : β → Bool) :
    (pairs xs ys).countP (fun z => p z.1 && q z.2) =
      xs.countP p * ys.countP q := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    change ((ys.map fun y => (a, y)) ++ pairs xs ys).countP _ = _
    rw [List.countP_append, ih, List.countP_map, List.countP_cons, Nat.add_mul]
    cases hp : p a <;> simp [Function.comp_def, hp, Nat.add_comm]

/-- An exact copy must satisfy both tests on the very same assignment. -/
theorem copy_counts (xs : List α) (p q : α → Bool) :
    (copies xs).countP (fun z => p z.1 && q z.2) =
      xs.countP (fun a => p a && q a) := by
  rw [copies, List.countP_map]; rfl

/-- Equal fractional weights after cross multiplication for either projection.
For the probability interpretation assume the list is nonempty. -/
theorem same_marginals (xs : List α) (p : α → Bool) :
    ((pairs xs xs).countP (fun z => p z.1) * (copies xs).length =
      (copies xs).countP (fun z => p z.1) * (pairs xs xs).length) ∧
    ((pairs xs xs).countP (fun z => p z.2) * (copies xs).length =
      (copies xs).countP (fun z => p z.2) * (pairs xs xs).length) := by
  have l := joint_counts xs xs p (fun _ => true)
  have r := joint_counts xs xs (fun _ => true) p
  simp only [Bool.and_true, Bool.true_and, List.countP_true] at l r
  rw [l, r, total_pairs]
  simp only [copies, List.countP_map, List.length_map, Function.comp_def]
  constructor <;> ac_rfl

def bits := [false, true]

def rows : List Pattern :=
  bits.flatMap fun a => bits.flatMap fun b =>
    bits.flatMap fun c => bits.map fun d => ⟨a,b,c,d⟩

theorem row_space (x : Pattern) :
    rows.Nodup ∧ rows.length = 16 ∧ x ∈ rows := by
  rcases x with ⟨a,b,c,d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

def atCount (n : Nat) (x : Pattern) : Bool := filled x == n

def column (n : Nat) : Nat := rows.countP (atCount n)

theorem five_stacks :
    [0,1,2,3,4].map column = [1,4,6,4,1] ∧
    rows.filter (atCount 2) = arrangements := by decide

/-- Square of the peak-normalized area for m = 2.
The two factors of column 2 and the squared spacing denominator are retained. -/
theorem area_squared_four_places :
    0 < 2 * (column 2)^2 ∧ 9 * rows.length^2 = 32 * (2 * (column 2)^2) := by
  decide

def joint (L : List (Pattern × Pattern)) (a b : Nat) : Nat :=
  L.countP fun z => atCount a z.1 && atCount b z.2

theorem independent_center :
    (pairs rows rows).length = 256 ∧ joint (pairs rows rows) 2 2 = 36 := by
  unfold joint
  rw [total_pairs, joint_counts]
  decide

theorem copy_center :
    (copies rows).length = 16 ∧ joint (copies rows) 2 2 = 6 := by decide

theorem copy_diagonal (a b : Nat) (h : a ≠ b) :
    joint (copies rows) a b = 0 := by
  unfold joint
  rw [copy_counts, List.countP_eq_zero]
  intro x _
  simp only [atCount, Bool.and_eq_true, beq_iff_eq]
  exact fun e => h (e.1.symm.trans e.2)

theorem same_projections_different_support :
    joint (pairs rows rows) 1 2 = 24 ∧ joint (copies rows) 1 2 = 0 := by
  constructor
  · unfold joint; rw [joint_counts]; decide
  · exact copy_diagonal 1 2 (by decide)

/-- A repeated sample can have any length, even zero.
All entries have the same enclosing count, independently of the six possibilities. -/
theorem repeat_one_picture (n : Nat) :
    (List.replicate n p1010).length = n ∧
    (List.replicate n p1010).countP (atCount 2) = n ∧ column 2 = 6 := by
  rw [List.length_replicate, List.countP_replicate,
      if_pos (show atCount 2 p1010 = true by decide)]
  exact ⟨rfl, rfl, by decide⟩

end R2D.Geometry.Multiplicity
