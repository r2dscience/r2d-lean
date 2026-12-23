import R2D187.Nests

/-!
# From wake separation to separation at every finite depth

The inputs here are topological. Establishing them for a particular system
of parameter rays, roots and components is a separate geometric problem.
-/

namespace R2D187

section WakeSeparation

variable {X : Type} [TopologicalSpace X]

/-- One wake suffices to separate two children. The first lies in its closure.
The second is connected, lies in the ambient locus `M`, and meets the parent
closure at a different root. -/
theorem disjoint_of_wake {M H A B W : Set X} {p q : X}
    (hW : IsOpen W) (hA : A ⊆ closure W) (hB : B ⊆ M) (hconn : IsPreconnected B)
    (outside : Disjoint W (closure H)) (hp : p ∈ closure H)
    (hq : q ∈ B ∩ closure H) (attach : B ∩ closure H ⊆ {q})
    (boundary : M ∩ frontier W ⊆ {p}) (ne : p ≠ q) : Disjoint A B := by
  have noFrontier : Disjoint B (frontier W) := by
    rw [Set.disjoint_left]
    intro x hx hF
    have eq : x = p := boundary ⟨hB hx, hF⟩
    subst x
    exact ne (attach ⟨hx, hp⟩)
  have cover : B ⊆ W ∪ (closure W)ᶜ := by
    intro x hx
    by_cases hw : x ∈ W
    · exact Or.inl hw
    right
    intro hcl
    exact Set.disjoint_left.mp noFrontier hx ⟨hcl, fun hi => hw (interior_subset hi)⟩
  have rootOutside : q ∈ (closure W)ᶜ := by
    rcases cover hq.1 with h | h
    · exact (Set.disjoint_left.mp outside h hq.2).elim
    · exact h
  have sep : Disjoint W (closure W)ᶜ :=
    Set.disjoint_left.mpr fun _ hw hh => hh (subset_closure hw)
  have sub := hconn.subset_right_of_subset_union hW isClosed_closure.isOpen_compl
    sep cover ⟨q, hq.1, rootOutside⟩
  exact Set.disjoint_left.mpr fun _ ha hb => sub hb (hA ha)

/-- Data for a child `C` of the parent `H` in the locus `M`, with wake `W`
and attachment root `p`. None of these inputs states sibling separation. -/
structure Wake (M H C W : Set X) (p : X) : Prop where
  opened : IsOpen W
  inside : C ⊆ closure W
  ambient : C ⊆ M
  connected : IsPreconnected C
  outside : Disjoint W (closure H)
  root : p ∈ C ∩ closure H
  attach : C ∩ closure H ⊆ {p}
  boundary : M ∩ frontier W ⊆ {p}

/-- Children with distinct roots on the same parent are disjoint. -/
theorem Wake.disjoint {M H A B U V : Set X} {p q : X}
    (hA : Wake M H A U p) (hB : Wake M H B V q) (ne : p ≠ q) : Disjoint A B :=
  disjoint_of_wake hA.opened hA.inside hB.ambient hB.connected hA.outside
    hA.root.2 hB.root hB.attach hA.boundary ne

end WakeSeparation

namespace Nest

variable {A : ℕ → Type} {X : Type}

/-- If two prefixes differ, either they already differed at the previous
depth or the two current cells are siblings with different choices. -/
theorem apart_of_siblings (cell : (∀ i, A i) → ℕ → Set X)
    (nested : ∀ a n, cell a (n+1) ⊆ cell a n)
    (siblings : ∀ {a b n}, Agree n a b → a n ≠ b n →
      Disjoint (cell a (n+1)) (cell b (n+1)))
    {a b : ∀ i, A i} {n : ℕ} (hne : ¬ Agree n a b) : Disjoint (cell a n) (cell b n) := by
  induction n with
  | zero => exact (hne (fun _ hi => (Nat.not_lt_zero _ hi).elim)).elim
  | succ n ih =>
    by_cases h : Agree n a b
    · apply siblings h
      intro e
      apply hne
      intro i hi
      rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
      · exact h i hlt
      · exact e
    · exact (ih h).mono (nested a n) (nested b n)

variable [MetricSpace X]

/-- It suffices to check disjointness for distinct children of a single parent. -/
def ofSiblings (cell : (∀ i, A i) → ℕ → Set X)
    (byPrefix : ∀ {a b n}, Agree n a b → cell a n = cell b n)
    (nested : ∀ a n, cell a (n+1) ⊆ cell a n)
    (compact : ∀ a n, IsCompact (cell a n))
    (nonempty : ∀ a n, (cell a n).Nonempty)
    (siblings : ∀ {a b n}, Agree n a b → a n ≠ b n →
      Disjoint (cell a (n+1)) (cell b (n+1))) : Nest A X :=
  ⟨cell, byPrefix, nested, compact, nonempty,
    fun h => apart_of_siblings cell nested siblings h⟩

/-- Construct the nest from local wake data and distinct attachment roots.
The parent `H` and both wakes can vary with the sibling pair. -/
def ofWakes (M : Set X) (cell : (∀ i, A i) → ℕ → Set X)
    (byPrefix : ∀ {a b n}, Agree n a b → cell a n = cell b n)
    (nested : ∀ a n, cell a (n+1) ⊆ cell a n)
    (compact : ∀ a n, IsCompact (cell a n))
    (nonempty : ∀ a n, (cell a n).Nonempty)
    (wakes : ∀ {a b n}, Agree n a b → a n ≠ b n →
      ∃ H U V p q, Wake M H (cell a (n+1)) U p ∧
        Wake M H (cell b (n+1)) V q ∧ p ≠ q) : Nest A X := by
  refine ofSiblings cell byPrefix nested compact nonempty ?_
  intro a b n h ne
  obtain ⟨H, U, V, p, q, ha, hb, hpq⟩ := wakes h ne
  exact ha.disjoint hb hpq

end Nest
end R2D187
