import Std

/-!
A finite plan asks a question at a branch and finishes at a stop.
We count answer slots even when the two continuation plans coincide.
A terminal word records the answers on a single path, with false for 0
and true for 1. There is no assumption of a distribution on these words.
-/
namespace R2D.Addendum260.Tree

inductive Plan where
  | stop
  | branch (left right : Plan)

open Plan

def localCount : Plan → Nat
  | stop => 0
  | branch _ _ => 2

def leaves : Plan → Nat
  | stop => 1
  | branch l r => leaves l + leaves r

def splits : Plan → Nat
  | stop => 0
  | branch l r => splits l + splits r + 1

def height : Plan → Nat
  | stop => 0
  | branch l r => max (height l) (height r) + 1

def words : Plan → List (List Bool)
  | stop => [[]]
  | branch l r => (words l).map (false :: ·) ++ (words r).map (true :: ·)

theorem two_at_every_split (l r : Plan) : localCount (branch l r) = 2 := rfl

theorem leaf_sum (l r : Plan) : leaves (branch l r) = leaves l + leaves r := rfl

theorem leaves_eq_splits_add_one (t : Plan) : leaves t = splits t + 1 := by
  induction t with
  | stop => rfl
  | branch l r hl hr => simp only [leaves, splits, hl, hr]; omega

theorem word_count (t : Plan) : (words t).length = leaves t := by
  induction t with
  | stop => rfl
  | branch l r hl hr => simp [words, leaves, hl, hr]

/-- A pair of distinct terminal records cannot extend one another. -/
def Incomparable (a b : List Bool) : Prop :=
  ¬ List.IsPrefix a b ∧ ¬ List.IsPrefix b a

theorem prefix_free (t : Plan) : (words t).Pairwise Incomparable := by
  induction t with
  | stop => simp [words]
  | branch l r hl hr =>
    rw [words, List.pairwise_append, List.pairwise_map, List.pairwise_map]
    refine ⟨hl.imp ?_, hr.imp ?_, ?_⟩
    · intro a b h
      simpa [Incomparable, List.cons_prefix_cons] using h
    · intro a b h
      simpa [Incomparable, List.cons_prefix_cons] using h
    · intro a ha b hb
      obtain ⟨u, _, rfl⟩ := List.mem_map.mp ha
      obtain ⟨v, _, rfl⟩ := List.mem_map.mp hb
      simp [Incomparable, List.cons_prefix_cons]

theorem no_duplicates (t : Plan) : (words t).Nodup := by
  apply (prefix_free t).imp
  intro a b h e
  subst b
  exact h.1 (List.prefix_refl a)

theorem leaves_le_pow (t : Plan) (d : Nat) (h : height t ≤ d) : leaves t ≤ 2 ^ d := by
  induction t generalizing d with
  | stop => exact Nat.pow_pos (by decide)
  | branch l r hl hr =>
    cases d with
    | zero => simp [height] at h
    | succ d =>
      have hh := Nat.max_le.mp (Nat.succ_le_succ_iff.mp h)
      have bl := hl d hh.1
      have br := hr d hh.2
      rw [leaf_sum, Nat.pow_succ]
      omega

theorem full_branch_iff (l r : Plan) (d : Nat) :
    (∀ w ∈ words (branch l r), w.length = d + 1) ↔
    (∀ w ∈ words l, w.length = d) ∧ (∀ w ∈ words r, w.length = d) := by
  rw [words, List.forall_mem_append]
  simp [List.forall_mem_map]

/-- The usual power of two is reached exactly when every record has length d. -/
theorem maximal_iff_all_words_length (t : Plan) (d : Nat) (h : height t ≤ d) :
    leaves t = 2 ^ d ↔ ∀ w ∈ words t, w.length = d := by
  induction t generalizing d with
  | stop =>
    cases d with
    | zero => simp [leaves, words]
    | succ d =>
      have pos : 0 < 2 ^ d := Nat.pow_pos (by decide)
      simp [leaves, words, Nat.pow_succ]
      omega
  | branch l r hl hr =>
    cases d with
    | zero => simp [height] at h
    | succ d =>
      have hh := Nat.max_le.mp (Nat.succ_le_succ_iff.mp h)
      have bl := leaves_le_pow l d hh.1
      have br := leaves_le_pow r d hh.2
      rw [full_branch_iff, ← hl d hh.1, ← hr d hh.2, leaf_sum, Nat.pow_succ]
      omega

/-- In Figure 260.1 the next question is displayed under detached (0)
and then under bent (1). The register copies a chosen answer. -/
def figure : Plan := branch (branch stop (branch stop stop)) stop

theorem figure_words :
    words figure = [[false, false], [false, true, false], [false, true, true], [true]] := rfl

theorem figure_counts :
    height figure = 3 ∧ splits figure = 3 ∧ leaves figure = 4 ∧
      leaves figure < 2 ^ height figure := by decide

theorem figure_split_sizes :
    leaves (branch stop (branch stop stop)) = 3 ∧ leaves stop = 1 ∧
      leaves (branch stop stop) = 2 := by decide

/-- A different plan asks a binary question after each nonterminal answer. -/
def complete : Nat → Plan
  | 0 => stop
  | d+1 => branch (complete d) (complete d)

theorem complete_counts (d : Nat) : height (complete d) = d ∧ leaves (complete d) = 2 ^ d := by
  induction d with
  | zero => exact ⟨rfl, rfl⟩
  | succ d ih =>
    simp [complete, height, leaves, ih.1, ih.2, Nat.pow_succ, Nat.mul_two]

theorem four_versus_eight :
    height figure = height (complete 3) ∧ localCount figure = localCount (complete 3) ∧
    leaves figure = 4 ∧ leaves (complete 3) = 8 := by decide

end R2D.Addendum260.Tree
