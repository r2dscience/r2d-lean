import Mathlib.Combinatorics.Hall.Finite
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Finset.Lattice.Fold

/-!
R²D Addendum 194 — Deniable Computation.
Finite count statements, not a cryptographic security proof.
Hall's theorem is imported from Mathlib, with its standard attribution.
-/
set_option linter.unusedSectionVars false

namespace R2D194
open Finset Function

section Replacement
variable {X Y : Type*} [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y]

/-- Permitted target set for a subset of originals. -/
def neighbors (E : X → Finset Y) (S : Finset X) : Finset Y := S.biUnion E

def deficit (E : X → Finset Y) : ℕ :=
  (univ : Finset X).powerset.sup (fun S => S.card - (neighbors E S).card)

theorem deficit_le_iff (E : X → Finset Y) (d : ℕ) :
    deficit E ≤ d ↔ ∀ S : Finset X, S.card ≤ (neighbors E S).card + d := by
  unfold deficit
  constructor
  · intro h S
    have hs : S ∈ (univ : Finset X).powerset := mem_powerset.mpr (subset_univ S)
    have hh : S.card - (neighbors E S).card ≤ d :=
      le_trans (Finset.le_sup (f := fun S : Finset X => S.card - (neighbors E S).card) hs) h
    omega
  · intro h
    apply Finset.sup_le
    intro S _
    have := h S
    omega

theorem hall_exact (E : X → Finset Y) (hcard : Fintype.card X = Fintype.card Y) :
    (∀ S : Finset X, S.card ≤ (neighbors E S).card) ↔
      ∃ f : X → Y, Bijective f ∧ ∀ x, f x ∈ E x := by
  change (∀ S : Finset X, S.card ≤ (S.biUnion E).card) ↔ _
  rw [all_card_le_biUnion_card_iff_existsInjective']
  constructor
  · rintro ⟨f, hi, he⟩
    exact ⟨f, (Fintype.bijective_iff_injective_and_card f).2 ⟨hi, hcard⟩, he⟩
  · rintro ⟨f, hf, he⟩
    exact ⟨f, hf.1, he⟩

theorem deficit_zero_iff (E : X → Finset Y) (hcard : Fintype.card X = Fintype.card Y) :
    deficit E = 0 ↔ ∃ f : X → Y, Bijective f ∧ ∀ x, f x ∈ E x := by
  rw [← Nat.le_zero, deficit_le_iff]
  simpa using hall_exact E hcard

def leftEmb (d : ℕ) : Y ↪ Y ⊕ Fin d := ⟨Sum.inl, Sum.inl_injective⟩
def rightEmb (d : ℕ) : Fin d ↪ Y ⊕ Fin d := ⟨Sum.inr, Sum.inr_injective⟩

def padded (E : X → Finset Y) (d : ℕ) (x : X) : Finset (Y ⊕ Fin d) :=
  (E x).map (leftEmb d) ∪ (univ : Finset (Fin d)).map (rightEmb d)

theorem padded_neighbors (E : X → Finset Y) (d : ℕ) (S : Finset X) (hS : S.Nonempty) :
    neighbors (padded E d) S =
      (neighbors E S).map (leftEmb d) ∪ (univ : Finset (Fin d)).map (rightEmb d) := by
  ext z
  obtain ⟨a, ha⟩ := hS
  cases z with
  | inl y =>
      simp [neighbors, padded, mem_biUnion, leftEmb, rightEmb]
  | inr i =>
      simp [neighbors, padded, mem_biUnion, leftEmb, rightEmb, ha]
      exact ⟨a, ha⟩

theorem padded_card (E : X → Finset Y) (d : ℕ) (S : Finset X) (hS : S.Nonempty) :
    (neighbors (padded E d) S).card = (neighbors E S).card + d := by
  rw [padded_neighbors E d S hS, card_union_of_disjoint]
  · simp
  · apply disjoint_left.mpr
    intro z hz hz'
    rcases mem_map.mp hz with ⟨y, _, hy⟩
    rcases mem_map.mp hz' with ⟨i, _, hi⟩
    rw [← hy] at hi
    cases hi

/-- Exactly d exception labels suffice iff d is at least the largest Hall deficit. -/
theorem exception_budget_iff (E : X → Finset Y) (d : ℕ) :
    deficit E ≤ d ↔
      ∃ f : X → Y ⊕ Fin d, Injective f ∧ ∀ x, f x ∈ padded E d x := by
  rw [deficit_le_iff]
  have hh := all_card_le_biUnion_card_iff_existsInjective' (padded E d)
  rw [← hh]
  constructor
  · intro h S
    by_cases hS : S.Nonempty
    · change S.card ≤ (neighbors (padded E d) S).card
      rw [padded_card E d S hS]
      exact h S
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      simp [he]
  · intro h S
    by_cases hS : S.Nonempty
    · rw [← padded_card E d S hS]
      exact h S
    · have he : S = ∅ := not_nonempty_iff_eq_empty.mp hS
      simp [he]

theorem optimal_exception_budget (E : X → Finset Y) :
    (∃ f : X → Y ⊕ Fin (deficit E), Injective f ∧
      ∀ x, f x ∈ padded E (deficit E) x) ∧
    ∀ d < deficit E, ¬ ∃ f : X → Y ⊕ Fin d, Injective f ∧
      ∀ x, f x ∈ padded E d x := by
  constructor
  · exact (exception_budget_iff E _).mp (le_refl _)
  · intro d hd h
    exact (Nat.not_le_of_lt hd) ((exception_budget_iff E d).mpr h)

theorem deficit_le_size (E : X → Finset Y) : deficit E ≤ Fintype.card X := by
  rw [deficit_le_iff]
  intro S
  have h : S.card ≤ Fintype.card X := by
    simpa using card_le_card (subset_univ S)
  omega

/-- An admitted real target cannot be an exception label. -/
theorem inl_admitted_iff (E : X → Finset Y) (d : ℕ) (x : X) (y : Y) :
    Sum.inl y ∈ padded E d x ↔ y ∈ E x := by
  simp [padded, leftEmb, rightEmb]

/-- The unnormalized event-count lower bound, even allowing an explicit failure symbol. -/
theorem event_deficit_bound (E : X → Finset Y) (S : Finset X)
    (f : X → Option Y) (hadm : ∀ x y, f x = some y → y ∈ E x) :
    S.card - (neighbors E S).card ≤
      ((univ : Finset X).filter (fun x =>
        f x = none ∨ ∃ y ∈ neighbors E S, f x = some y)).card -
        (neighbors E S).card := by
  have hsub : S ⊆ (univ : Finset X).filter (fun x =>
        f x = none ∨ ∃ y ∈ neighbors E S, f x = some y) := by
    intro x hx
    simp only [mem_filter, mem_univ, true_and]
    cases hf : f x with
    | none => exact Or.inl rfl
    | some y =>
        exact Or.inr ⟨y, mem_biUnion.mpr ⟨x, hx, hadm x y hf⟩, rfl⟩
  have := card_le_card hsub
  omega

/-- Partial injective replacement cannot exceed N minus the deficit. -/
theorem partial_matching_upper (E : X → Finset Y) (S : Finset X)
    (f : S → Y) (hi : Injective f) (ha : ∀ x : S, f x ∈ E x.val) :
    S.card ≤ Fintype.card X - deficit E := by
  have hd : deficit E ≤ Fintype.card X - S.card := by
    rw [deficit_le_iff]
    intro A
    let g : (S ∩ A : Finset X) → (neighbors E A : Finset Y) := fun x =>
      ⟨f ⟨x.val, (mem_inter.mp x.property).1⟩,
       mem_biUnion.mpr ⟨x.val, (mem_inter.mp x.property).2, ha _⟩⟩
    have hg : Injective g := by
      intro x y h
      apply Subtype.eq
      have hh := hi (congrArg Subtype.val h)
      exact congrArg (fun z : S => z.val) hh
    have hcard := Finset.card_le_card_of_injective hg
    have hsub : A ⊆ (S ∩ A) ∪ (univ \ S) := by
      intro x hx
      by_cases hs : x ∈ S
      · exact mem_union.mpr (Or.inl (mem_inter.mpr ⟨hs,hx⟩))
      · exact mem_union.mpr (Or.inr (mem_sdiff.mpr ⟨mem_univ _,hs⟩))
    have hc := le_trans (card_le_card hsub) (card_union_le _ _)
    rw [card_sdiff (subset_univ S), card_univ] at hc
    omega
  have hS : S.card ≤ Fintype.card X := card_le_univ _
  omega

/-- Attainment by removing exception labels from an optimal padded matching. -/
theorem optimal_partial_matching (E : X → Finset Y) :
    ∃ (S : Finset X) (f : S → Y), Injective f ∧
      (∀ x : S, f x ∈ E x.val) ∧ S.card = Fintype.card X - deficit E := by
  classical
  obtain ⟨f, hf, ha⟩ := (optimal_exception_budget E).1
  let S : Finset X := univ.filter (fun x => ∃ y : Y, f x = Sum.inl y)
  have hreal (x : S) : ∃ y : Y, f x.val = Sum.inl y :=
    (mem_filter.mp x.property).2
  let g : S → Y := fun x => Classical.choose (hreal x)
  have hspec (x : S) : f x.val = Sum.inl (g x) := Classical.choose_spec (hreal x)
  have hgi : Injective g := by
    intro x y h
    apply Subtype.eq
    apply hf
    rw [hspec x, hspec y, h]
  have hga (x : S) : g x ∈ E x.val := by
    have hx := ha x.val
    rw [hspec x] at hx
    exact (inl_admitted_iff E _ _ _).mp hx
  have hupper := partial_matching_upper E S g hgi hga
  let Bad : Finset X := univ.filter (fun x => ¬ ∃ y : Y, f x = Sum.inl y)
  have hbad : Bad.card ≤ deficit E := by
    let Tgt : Finset (Y ⊕ Fin (deficit E)) :=
      (univ : Finset (Fin (deficit E))).map (rightEmb _)
    have hm : ∀ x ∈ Bad, f x ∈ Tgt := by
      intro x hx
      have hnot := (mem_filter.mp hx).2
      cases hfx : f x with
      | inl y => exact False.elim (hnot ⟨y,hfx⟩)
      | inr j => exact mem_map.mpr ⟨j,mem_univ _,rfl⟩
    have h := card_le_card_of_injOn f hm hf.injOn
    simpa [Tgt] using h
  have hpartition : S.card + Bad.card = Fintype.card X := by
    simpa [S,Bad] using
      (filter_card_add_filter_neg_card_eq_card (s := (univ : Finset X))
        (fun x => ∃ y : Y, f x = Sum.inl y))
  exact ⟨S,g,hgi,hga,by omega⟩

/-- All genuine target views reachable under a deterministic account. -/
noncomputable def visible (f : X → Option Y) : Finset Y := by
  classical
  exact univ.filter (fun y => ∃ x, f x = some y)

theorem mem_visible (f : X → Option Y) (y : Y) :
    y ∈ visible f ↔ ∃ x, f x = some y := by
  classical
  simp [visible]

/-- The number of genuinely reached targets is bounded by maximum matching size. -/
theorem visible_upper (E : X → Finset Y) (f : X → Option Y)
    (ha : ∀ x y, f x = some y → y ∈ E x) :
    (visible f).card ≤ Fintype.card X - deficit E := by
  classical
  have hw (y : visible f) : ∃ x, f x = some y.val :=
    (mem_visible f _).mp y.property
  let g : visible f → X := fun y => Classical.choose (hw y)
  have hspec (y : visible f) : f (g y) = some y.val := Classical.choose_spec (hw y)
  have hgi : Injective g := by
    intro y z h
    apply Subtype.eq
    have hh := hspec y
    rw [h, hspec z] at hh
    exact (Option.some.inj hh).symm
  let S : Finset X := (univ : Finset (visible f)).image g
  have hs : S.card = (visible f).card := by
    simp [S, card_image_of_injective _ hgi]
  have hx (x : S) : ∃ y : visible f, g y = x.val := by
    obtain ⟨y,_,hy⟩ := mem_image.mp x.property
    exact ⟨y,hy⟩
  let r : S → Y := fun x => (Classical.choose (hx x)).val
  have hfx (x : S) : f x.val = some (r x) := by
    have he := Classical.choose_spec (hx x)
    have hh := hspec (Classical.choose (hx x))
    rw [he] at hh
    exact hh
  have hri : Injective r := by
    intro x y h
    apply Subtype.eq
    have hh : Classical.choose (hx x) = Classical.choose (hx y) := Subtype.eq h
    rw [← Classical.choose_spec (hx x), ← Classical.choose_spec (hx y), hh]
  have hb := partial_matching_upper E S r hri (fun x => ha _ _ (hfx x))
  omega

/-- Maximum support overlap is achieved without needing to send failures
    for originals with a nonempty continuation. -/
theorem visible_attainment (E : X → Finset Y) :
    ∃ f : X → Option Y,
      (∀ x y, f x = some y → y ∈ E x) ∧
      (∀ x, f x = none → E x = ∅) ∧
      (visible f).card = Fintype.card X - deficit E := by
  classical
  obtain ⟨S,g,hgi,hga,hcard⟩ := optimal_partial_matching E
  let f : X → Option Y := fun x =>
    if hx : x ∈ S then some (g ⟨x,hx⟩)
    else if he : (E x).Nonempty then some (Classical.choose he) else none
  have ha (x : X) (y : Y) : f x = some y → y ∈ E x := by
    intro h
    unfold f at h
    split at h
    · rename_i hx
      rw [← Option.some.inj h]
      exact hga ⟨x,hx⟩
    · split at h
      · rename_i he
        rw [← Option.some.inj h]
        exact Classical.choose_spec he
      · contradiction
  have hfail (x : X) : f x = none → E x = ∅ := by
    intro h
    unfold f at h
    split at h
    · contradiction
    · split at h
      · contradiction
      · exact not_nonempty_iff_eq_empty.mp (by assumption)
  have hbase : S.card ≤ (visible f).card := by
    let inc : S → (visible f) := fun x =>
      ⟨g x, (mem_visible f _).mpr ⟨x.val, by simp [f,x.property]⟩⟩
    exact card_le_card_of_injective (f := inc) (fun x y h =>
      hgi (congrArg (fun z : visible f => z.val) h))
  have hup := visible_upper E f ha
  exact ⟨f,ha,hfail,by omega⟩

/-- For equal uniform domains, N - visible.card is N times the total
    variation distance from the uniform target, including failure.
    This theorem formalizes its exact optimum in unnormalized counts. -/
theorem optimal_view_count_gap (E : X → Finset Y) :
    (∀ f : X → Option Y, (∀ x y, f x = some y → y ∈ E x) →
      deficit E ≤ Fintype.card X - (visible f).card) ∧
    (∃ f : X → Option Y, (∀ x y, f x = some y → y ∈ E x) ∧
      (∀ x, f x = none → E x = ∅) ∧
      Fintype.card X - (visible f).card = deficit E) := by
  constructor
  · intro f hf
    have h := visible_upper E f hf
    have hd := deficit_le_size E
    omega
  · obtain ⟨f, hf, he, h⟩ := visible_attainment E
    have hd := deficit_le_size E
    exact ⟨f,hf,he,by omega⟩

end Replacement

section Directed
variable {X : Type*} [Fintype X] [DecidableEq X] [Nonempty X]

/-- A total strictly advancing map on a nonempty finite native domain is impossible. -/
theorem no_total_strict_advance (rank : X → ℕ) (f : X → X) :
    ¬ ∀ x, rank x < rank (f x) := by
  intro h
  let M := (univ : Finset X).sup rank
  let x : X := Classical.choice inferInstance
  have grow : ∀ n : ℕ, n ≤ rank (f^[n] x) := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
        rw [Function.iterate_succ_apply']
        have := h (f^[n] x)
        omega
  have hmax : rank (f^[M+1] x) ≤ M := le_sup (mem_univ _)
  have hg := grow (M+1)
  omega

/-- A k-step continuation on the directed counter is exactly x+k < N. -/
theorem counter_success_card (N k : ℕ) :
    ((range N).filter (fun x => x + k < N)).card = N - k := by
  have hset : (range N).filter (fun x => x + k < N) = range (N-k) := by
    ext x
    simp only [mem_filter, mem_range]
    omega
  rw [hset, card_range]

theorem counter_failure_card (N k : ℕ) :
    ((range N).filter (fun x => ¬ x + k < N)).card = min k N := by
  have hset : (range N).filter (fun x => ¬ x + k < N) = range N \ range (N-k) := by
    ext x
    simp only [mem_filter, mem_range, mem_sdiff]
    omega
  rw [hset, card_sdiff]
  · simp only [card_range]
    omega
  · intro x hx
    simp only [mem_range] at *
    omega

theorem one_exception_binary (n : ℕ) :
    ((range (2^n)).filter (fun x => ¬ x + 1 < 2^n)).card = 1 := by
  rw [counter_failure_card]
  have : 0 < 2^n := Nat.pow_pos (by decide)
  omega

theorem min_add_bound (k a b : ℕ) : min k (a+b) ≤ min k a + min k b := by omega

theorem chain_failure_bound (k : ℕ) (lengths : List ℕ) :
    min k lengths.sum ≤ (lengths.map (min k)).sum := by
  induction lengths with
  | nil => simp
  | cons a l ih =>
      simp only [List.sum_cons, List.map_cons]
      exact le_trans (min_add_bound k a l.sum) (Nat.add_le_add_left ih _)
end Directed

section Joint
variable {B : Type*} {X X' Y Y' : B → Type*}

/-- The common retained distinction is never replaced. -/
def jointEquiv (f : ∀ b, X b ≃ X' b) (g : ∀ b, Y b ≃ Y' b) :
    (Σ b, X b × Y b) ≃ (Σ b, X' b × Y' b) where
  toFun z := ⟨z.1, f z.1 z.2.1, g z.1 z.2.2⟩
  invFun z := ⟨z.1, (f z.1).symm z.2.1, (g z.1).symm z.2.2⟩
  left_inv := by rintro ⟨b,x,y⟩; simp
  right_inv := by rintro ⟨b,x,y⟩; simp

theorem joint_retains_label (f : ∀ b, X b ≃ X' b) (g : ∀ b, Y b ≃ Y' b)
    (z : Σ b, X b × Y b) :
    (jointEquiv f g z).1 = z.1 := rfl

theorem joint_card [Fintype (Σ b, X b × Y b)] [Fintype (Σ b, X' b × Y' b)]
    (f : ∀ b, X b ≃ X' b) (g : ∀ b, Y b ≃ Y' b) :
    Fintype.card (Σ b, X b × Y b) = Fintype.card (Σ b, X' b × Y' b) :=
  Fintype.card_congr (jointEquiv f g)

def parityRelation (b : Bool) (p : Bool × Bool) : Prop := (p.1 ^^ p.2) = b

theorem same_left_projection (b x : Bool) : ∃ y, parityRelation b (x,y) := by
  cases b <;> cases x <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

theorem same_right_projection (b y : Bool) : ∃ x, parityRelation b (x,y) := by
  cases b <;> cases y <;> first | exact ⟨false, rfl⟩ | exact ⟨true, rfl⟩

theorem parity_disjoint (p : Bool × Bool) :
    ¬ (parityRelation false p ∧ parityRelation true p) := by
  rintro ⟨h0,h1⟩
  unfold parityRelation at *
  rw [h0] at h1
  contradiction
end Joint

section Recovery
variable {T A B M : Type*}

/-- Exact product admissibility at a public transcript and decoding correctness. -/
theorem correct_transcripts_disjoint
    (a : T → M → A → Prop) (b : T → B → Prop) (decode : T → B → M)
    (correct : ∀ t m x y, a t m x → b t y → decode t y = m)
    (t : T) (m₀ m₁ : M)
    (h₀ : ∃ x y, a t m₀ x ∧ b t y)
    (h₁ : ∃ x y, a t m₁ x ∧ b t y) : m₀ = m₁ := by
  obtain ⟨x₀,y₀,ha₀,hb₀⟩ := h₀
  obtain ⟨x₁,_,ha₁,_⟩ := h₁
  exact (correct t m₀ x₀ y₀ ha₀ hb₀).symm.trans (correct t m₁ x₁ y₀ ha₁ hb₀)

/-- Conditional correctness error gives a count bound for any common decoder score.
    Scores are scaled integer weights from 0 to K. -/
theorem conditional_test_bound (p q r K : ℕ) (hr : r ≤ K) :
    ((q : ℤ) - (p : ℤ)) * (r : ℤ) ≤
      ((q-p : ℕ) : ℤ) * (K : ℤ) := by
  by_cases h : p ≤ q
  · rw [Int.ofNat_sub h]
    exact Int.mul_le_mul_of_nonneg_left (Int.ofNat_le.mpr hr) (by omega)
  · have h' : q-p = 0 := by omega
    rw [h']
    have hz : ((0 : ℕ) : ℤ) * (K : ℤ) = 0 := by simp
    rw [hz]
    exact Int.mul_nonpos_of_nonpos_of_nonneg (by omega) (by omega)

/-- Summed error inequality in scaled integer counts, with common conditional score. -/
theorem recovery_error_count_bound [DecidableEq T] (s : Finset T)
    (p q r : T → ℕ) (K e₀ e₁ : ℕ)
    (hr : ∀ t ∈ s, r t ≤ K)
    (hlo : (∑ t ∈ s, (q t : ℤ) * (r t : ℤ)) -
      (∑ t ∈ s, (p t : ℤ) * (r t : ℤ)) ≥ (e₀ : ℤ) - (e₁ : ℤ)) :
    (e₀ : ℤ) - (e₁ : ℤ) ≤ (∑ t ∈ s, ((q t - p t : ℕ) : ℤ)) * (K : ℤ) := by
  have hb : (∑ t ∈ s, (q t : ℤ) * (r t : ℤ)) -
      (∑ t ∈ s, (p t : ℤ) * (r t : ℤ)) ≤
      (∑ t ∈ s, ((q t - p t : ℕ) : ℤ)) * (K : ℤ) := by
    clear hlo
    induction s using Finset.induction_on with
    | empty => simp
    | @insert t s ht ih =>
      have he := conditional_test_bound (p t) (q t) (r t) K (hr t (mem_insert_self _ _))
      have hi := ih (fun x hx => hr x (mem_insert_of_mem hx))
      simp only [sum_insert ht, Int.add_mul, Int.sub_mul] at *
      omega
  omega

end Recovery
end R2D194
