import Std

/-!
# Common comparisons of carried counts

The first part uses an abstract operation and a strict relation stable on
both sides. The second part treats finite count profiles under all positive
integer weights. Neither part assigns physical time to a count.
-/

namespace R2D197

section Comparison

variable {α : Type} {join : α → α → α} {before : α → α → Prop}

/-- Stability under adding the same background on either side. -/
structure StableComparison (join : α → α → α) (before : α → α → Prop) : Prop where
  trans : ∀ {a b c}, before a b → before b c → before a c
  asymm : ∀ {a b}, before a b → ¬ before b a
  left : ∀ {a b}, before a b → ∀ c, before (join c a) (join c b)
  right : ∀ {a b}, before a b → ∀ c, before (join a c) (join b c)

/-- Two strict comparisons survive joint addition. -/
theorem join_strict (h : StableComparison join before) {a b c d : α}
    (hab : before a b) (hcd : before c d) : before (join a c) (join b d) :=
  h.trans (h.right hab c) (h.left hcd b)

/-- The middle reading lies strictly between the endpoints whenever
both comparisons with it are strict. No global totality is required. -/
theorem midpoint_between (h : StableComparison join before) {x y z : α}
    (balance : join x z = join y y)
    (xy : before x y ∨ before y x) (yz : before y z ∨ before z y) :
    (before x y ∧ before y z) ∨ (before z y ∧ before y x) := by
  rcases xy with a | a <;> rcases yz with b | b
  · exact Or.inl ⟨a, b⟩
  · have bad := join_strict h a b
    rw [balance] at bad
    exact (h.asymm bad bad).elim
  · have bad := join_strict h a b
    rw [balance] at bad
    exact (h.asymm bad bad).elim
  · exact Or.inr ⟨b, a⟩

/-- Aggregate one side of a list of proposed strict comparisons.
Repeated pairs encode integer multiplicities. -/
def aggregate (join : α → α → α) (base : α) (side : α × α → α)
    (pairs : List (α × α)) : α :=
  pairs.foldr (fun p rest => join (side p) rest) base

/-- A nonempty family of forward comparisons cannot cancel.
Both aggregates use the same base and parenthesization. -/
theorem no_forward_cancellation (h : StableComparison join before) (base : α)
    (pairs : List (α × α)) (hne : pairs ≠ [])
    (forward : ∀ p ∈ pairs, before p.1 p.2) :
    aggregate join base Prod.fst pairs ≠ aggregate join base Prod.snd pairs := by
  have step : before (aggregate join base Prod.fst pairs)
      (aggregate join base Prod.snd pairs) := by
    induction pairs with
    | nil => exact (hne rfl).elim
    | cons p tail ih =>
      have first := forward p (List.mem_cons_self ..)
      by_cases empty : tail = []
      · subst tail
        exact h.right first base
      · exact join_strict h first (ih empty (fun q hq => forward q (List.mem_cons_of_mem _ hq)))
  intro eq
  rw [eq] at step
  exact h.asymm step step

end Comparison

section PositiveWeights

variable {ι : Type}

/-- The same weight at a given label is used in every profile. -/
def score (labels : List ι) (w x : ι → Nat) : Nat :=
  labels.foldr (fun i rest => w i * x i + rest) 0

theorem score_mono (labels : List ι) (w : ι → Nat) {x y : ι → Nat}
    (le : ∀ i, x i ≤ y i) : score labels w x ≤ score labels w y := by
  induction labels with
  | nil => exact Nat.le_refl _
  | cons a _ ih => exact Nat.add_le_add (Nat.mul_le_mul_left _ (le a)) ih

theorem score_strict (labels : List ι) (w : ι → Nat) {x y : ι → Nat}
    (pos : ∀ i, 0 < w i) (le : ∀ i, x i ≤ y i)
    (i : ι) (hi : i ∈ labels) (lt : x i < y i) : score labels w x < score labels w y := by
  induction labels with
  | nil => simp at hi
  | cons a rest ih =>
    rcases List.mem_cons.mp hi with rfl | hm
    · exact Nat.add_lt_add_of_lt_of_le (Nat.mul_lt_mul_of_pos_left lt (pos _))
        (score_mono rest w le)
    · exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (le a)) (ih hm)

/-- Enlarge one weight by n. -/
def emphasize [DecidableEq ι] (i : ι) (n : Nat) (j : ι) : Nat :=
  if j = i then n+1 else 1

theorem score_emphasize [DecidableEq ι] (labels : List ι) (nd : labels.Nodup)
    (x : ι → Nat) (i : ι) (n : Nat) :
    score labels (emphasize i n) x =
      score labels (fun _ => 1) x + if i ∈ labels then n * x i else 0 := by
  induction labels with
  | nil => simp [score]
  | cons a rest ih =>
    obtain ⟨ha,hr⟩ := List.nodup_cons.mp nd
    change emphasize i n a * x a + score rest (emphasize i n) x =
      1 * x a + score rest (fun _ => 1) x + _
    rw [ih hr]
    by_cases h : a = i
    · subst a
      simp [emphasize, ha, Nat.succ_mul, Nat.add_comm, Nat.add_left_comm, Nat.add_assoc]
    · simp [emphasize, h, Ne.symm h, Nat.add_assoc]

/-- In a finite profile, strict precedence for EVERY positive integer
weight is equivalent to componentwise dominance with a strict coordinate.
The quantifier over all weights is essential. -/
theorem all_positive_scores_iff [DecidableEq ι] (labels : List ι) (nd : labels.Nodup)
    (cover : ∀ i, i ∈ labels) (x y : ι → Nat) :
    (∀ w : ι → Nat, (∀ i, 0 < w i) → score labels w x < score labels w y) ↔
    (∀ i, x i ≤ y i) ∧ ∃ i, x i < y i := by
  constructor
  · intro all
    constructor
    · intro i
      apply Nat.le_of_not_gt
      intro bad
      let n := score labels (fun _ => 1) y
      have h := all (emphasize i n) (by intro j; unfold emphasize; split <;> omega)
      rw [score_emphasize labels nd, score_emphasize labels nd, if_pos (cover i),
          if_pos (cover i)] at h
      have bound := Nat.mul_le_mul_left n (show y i + 1 ≤ x i from bad)
      rw [Nat.mul_succ] at bound
      change score labels (fun _ => 1) x + n * x i < n + n * y i at h
      omega
    · apply Classical.byContradiction
      intro no
      have rev : ∀ i, y i ≤ x i := fun i => Nat.le_of_not_gt (fun hi => no ⟨i,hi⟩)
      exact Nat.not_lt_of_le (score_mono labels (fun _ => 1) rev)
        (all _ (fun _ => Nat.zero_lt_one))
  · rintro ⟨le, i, lt⟩ w pos
    exact score_strict labels w pos le i (cover i) lt

end PositiveWeights

end R2D197
