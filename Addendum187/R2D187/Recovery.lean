import R2D187.Nests
import R2D187.Rotations
import Mathlib.Data.Real.Cardinality

/-!
# Which points survive an incomplete rotation record?

An address comprises relative choices in the successive parent copies. Fixing
the schedule fixes every period. A candidate is an actual member of every
cell of a compatible branch, not just a name for a branch. Compactness gives
one witness on every branch. Only the reverse direction uses shrinking.
-/

namespace R2D187

open Cardinal

abbrev Address (q : ℕ → ℕ) := (i : ℕ) → Rotation (q i)
abbrev Family (q : ℕ → ℕ) (X : Type) [MetricSpace X] := Nest (fun i => Rotation (q i)) X

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X]

/-- The entries of a record that may vary. All other entries agree with `a`. -/
def Matches (a : Address q) (U : Set ℕ) (b : Address q) : Prop :=
  ∀ i, i ∉ U → b i = a i

/-- All compatible parameters, including all points of a possibly nonsingleton intersection. -/
def Candidates (N : Family q X) (a : Address q) (U : Set ℕ) : Set X :=
  {x | ∃ b : Address q, Matches a U b ∧ ∀ n, x ∈ N.cell b n}

/-- A choice of one reduced rotation at each missing position. -/
abbrev Choices (q : ℕ → ℕ) (U : Set ℕ) := (i : U) → Rotation (q i.val)

noncomputable def fill (a : Address q) (U : Set ℕ) (v : Choices q U) : Address q :=
  fun i => by
    classical
    exact if h : i ∈ U then v ⟨i,h⟩ else a i

theorem fill_matches (a : Address q) (U : Set ℕ) (v : Choices q U) :
    Matches a U (fill a U v) := by
  intro i hi
  simp [fill, hi]

theorem fill_at (a : Address q) (U : Set ℕ) (v : Choices q U) (i : U) :
    fill a U v i.val = v i := by
  simp [fill, i.property]

theorem fill_injective (a : Address q) (U : Set ℕ) : Function.Injective (fill a U) := by
  intro u v e
  funext i
  rw [← fill_at a U u i, ← fill_at a U v i, e]

theorem fill_restrict (a : Address q) (U : Set ℕ) {b : Address q} (h : Matches a U b) :
    fill a U (fun i => b i.val) = b := by
  funext i
  by_cases hi : i ∈ U
  · exact fill_at a U (fun i => b i.val) ⟨i, hi⟩
  · exact ((fill_matches a U _ i hi).trans (h i hi).symm)

variable (N : Family q X) (a : Address q)

/-- No shrinking assumption. One distinct witness for every possible completion. -/
noncomputable def witnesses (U : Set ℕ) : Choices q U ↪ Candidates N a U where
  toFun v := ⟨N.point (fill a U v), fill a U v, fill_matches a U v, N.point_mem _⟩
  inj' := fun _ _ h => fill_injective a U (N.point_injective (congrArg Subtype.val h))

/-- Shrinking makes the witnesses exhaustive. -/
theorem witnesses_onto (hs : N.Shrinks) (U : Set ℕ) :
    Function.Surjective (witnesses N a U) := by
  rintro ⟨x, b, hb, hx⟩
  refine ⟨fun i => b i.val, Subtype.ext ?_⟩
  change N.point (fill a U (fun i => b i.val)) = x
  rw [fill_restrict a U hb]
  exact (N.unique hs b hx).symm

noncomputable def completionEquiv (hs : N.Shrinks) (U : Set ℕ) :
    Choices q U ≃ Candidates N a U :=
  Equiv.ofBijective (witnesses N a U)
    ⟨(witnesses N a U).injective, witnesses_onto N a hs U⟩

/-- An exact finite product for any finite collection of missing positions. -/
theorem finite_omissions (hs : N.Shrinks) (s : Finset ℕ) :
    Nat.card (Candidates N a (s : Set ℕ)) = ∏ j ∈ s, Nat.totient (q j) := by
  classical
  rw [← Nat.card_congr (completionEquiv N a hs (s : Set ℕ))]
  change Nat.card ((i : s) → Rotation (q i.val)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, ← Finset.prod_coe_sort s (fun j => (q j).totient)]
  exact Finset.prod_congr rfl fun i _ => card_rotation _

/-- A lower bound on the actual set of points, valid also for infinite intersections
of positive diameter. A cardinal bound avoids the zero convention of Nat.card. -/
theorem one_omission_lower (j : ℕ) :
    (Nat.totient (q j) : Cardinal) ≤ #(Candidates N a {j}) := by
  let e : Rotation (q j) → Choices q {j} := fun r i =>
    Function.update a j r i.val
  have he : Function.Injective e := by
    intro r t h
    have h' := congrFun h (⟨j, rfl⟩ : ({j} : Set ℕ))
    simpa [e] using h'
  rw [← card_rotation, ← mk_fintype]
  exact mk_le_of_injective ((witnesses N a {j}).injective.comp he)

/-- Corollary 187.3. Only position j is omitted, with all later relative turns kept. -/
theorem corollary187_3 (hs : N.Shrinks) (j : ℕ) :
    Nat.card (Candidates N a {j}) = Nat.totient (q j) := by
  simpa using finite_omissions N a hs {j}

theorem omit_two (hs : N.Shrinks) {j : ℕ} (h : q j = 2) :
    ∃! x, x ∈ Candidates N a {j} := by
  have c := corollary187_3 N a hs j
  rw [h, Nat.totient_two, Nat.card_eq_one_iff_unique] at c
  obtain ⟨unique, ⟨x⟩⟩ := c
  exact ⟨x.val, x.property, fun y hy => congrArg Subtype.val (unique.elim ⟨y, hy⟩ x)⟩

theorem omit_five_lower {j : ℕ} (h : q j = 5) :
    4 ≤ #(Candidates N a {j}) := by
  have c := one_omission_lower N a j
  rw [h, show Nat.totient 5 = 4 by decide, Nat.cast_ofNat] at c
  exact c

theorem omit_five (hs : N.Shrinks) {j : ℕ} (h : q j = 5) :
    Nat.card (Candidates N a {j}) = 4 := by
  rw [corollary187_3 N a hs, h, Nat.totient_prime (by decide : Nat.Prime 5)]

/-- Among satellite denominators, only 2 allows recovery after one omission. -/
theorem one_omission_unique_iff (hs : N.Shrinks) (j : ℕ) (hj : 2 ≤ q j) :
    Nat.card (Candidates N a {j}) = 1 ↔ q j = 2 := by
  rw [corollary187_3 N a hs, Nat.totient_eq_one_iff]
  omega

end R2D187
