import R2DPartI.Inherited
import R2D187.Continuum

/-!
# The finite replacement system of an actual nest

A finer history is counted once. Forgetting its final turns assigns it to
a coarser label. We check both conventions of Part I: carrying the original
multiplicities and counting each coarser label once. No metric estimates
are needed. The labels are in bijection with the distinct occupied cells,
and prefix replacement gives exactly their containment relation.
-/

namespace Resolution.Counts

open R2D187 R2D.PartI R2D.PartI.Inherited

abbrev Word (q : ℕ → ℕ) (n : ℕ) := (i : Fin n) → Rotation (q i.val)

variable (q : ℕ → ℕ) {n m k : ℕ}

/-- Count histories with the same initial segment as one earlier label. -/
def restrict (h : n ≤ m) (u : Word q m) : Word q n :=
  fun i => u (Fin.castLE h i)

theorem restrict_comp (h : n ≤ m) (g : m ≤ k) :
    restrict q h ∘ restrict q g = restrict q (h.trans g) := rfl

theorem restrict_onto (hv : ∀ i, 2 ≤ q i) (h : n ≤ m) :
    Function.Surjective (restrict q h) := by
  intro w
  refine ⟨fun i => completePrefix hv n w i.val, ?_⟩
  funext i
  exact completePrefix_at hv n w i

/-- Each parent receives precisely one history for each admissible last turn. -/
def lastEquiv (w : Word q n) :
    {u : Word q (n+1) // restrict q (Nat.le_succ n) u = w} ≃ Rotation (q n) where
  toFun u := u.val (Fin.last n)
  invFun r := ⟨Fin.snoc (α := fun i : Fin (n+1) => Rotation (q i.val)) w r,
    Fin.init_snoc (α := fun i : Fin (n+1) => Rotation (q i.val)) r w⟩
  left_inv := by
    rintro ⟨u, hu⟩
    apply Subtype.ext
    change Fin.snoc (α := fun i : Fin (n+1) => Rotation (q i.val)) w (u (Fin.last n)) = u
    rw [← hu]
    exact Fin.snoc_init_self u
  right_inv r := Fin.snoc_last (α := fun i : Fin (n+1) => Rotation (q i.val)) r w

theorem fiber_as_card {A B : Type} [Fintype A] (f : A → B) (y : B) :
    fiberCount f y = Nat.card {x // f x = y} := by
  classical
  exact Nat.card_eq_fintype_card.symm

theorem one_step (w : Word q n) :
    fiberCount (restrict q (Nat.le_succ n)) w = Nat.totient (q n) := by
  rw [fiber_as_card, Nat.card_congr (lastEquiv q w), Nat.card_eq_fintype_card, card_rotation]

/-- Every earlier label has the same multiplicity across any finite number
of replacements. The conversion factor counts all omitted suffixes. -/
theorem multiplicity (h : n ≤ m) (w : Word q n) :
    fiberCount (restrict q h) w = ∏ j ∈ Finset.Ico n m, Nat.totient (q j) := by
  induction m, h using Nat.le_induction with
  | base =>
    change fiberCount id w = _
    simp [singleton_count]
  | succ m h ih =>
    change fiberCount (restrict q h ∘ restrict q (Nat.le_succ m)) w = _
    rw [common_count _ _ (one_step q) w, ih, Finset.prod_Ico_succ_top h, Nat.mul_comm]

/-- Counting each coarser label once preserves the relative counts of
every surviving partition in the exact sense of Part I. -/
theorem preserves_every (h : n ≤ m) :
    ∀ (T : Type) (read : Word q n → T), Preserves (restrict q h) read :=
  (every_iff _).mpr ⟨_, multiplicity q h⟩

/-- With inherited units, aggregation through the intermediate level
agrees with direct aggregation for every original weight profile. -/
theorem weighted_composition (h : n ≤ m) (g : m ≤ k) (weights : Word q k → ℕ)
    (w : Word q n) :
    push (restrict q h) (push (restrict q g) weights) w =
      push (restrict q (h.trans g)) weights w :=
  push_comp _ _ _ _

theorem inherited_composition (h : n ≤ m) (g : m ≤ k) (w : Word q n) :
    push (restrict q h) (fiberCount (restrict q g)) w =
      fiberCount (restrict q (h.trans g)) w :=
  inherited_count _ _ _

section Geometry

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X]
variable (N : Family q X) (hv : ∀ i, 2 ≤ q i)

/-- Attach to a finite word its occupied cell. The remaining choices in
the completion have no effect on this cell. -/
def represented (n : ℕ) (w : Word q n) : Set X :=
  N.cell (completePrefix hv n w) n

theorem represented_at (n : ℕ) (a : Address q) :
    represented N hv n (fun i => a i.val) = N.cell a n := by
  apply N.prefix
  intro i hi
  exact completePrefix_at hv n (fun j => a j.val) ⟨i,hi⟩

theorem represented_subset_iff (h : n ≤ m) (u : Word q m) (v : Word q n) :
    represented N hv m u ⊆ represented N hv n v ↔ restrict q h u = v := by
  have nested : N.cell (completePrefix hv m u) m ⊆ N.cell (completePrefix hv m u) n :=
    antitone_nat_of_succ_le (N.nested _) h
  constructor
  · intro sub
    obtain ⟨x, hx⟩ := N.nonempty (completePrefix hv m u) m
    have agree := N.agree_of_mem (nested hx) (sub hx)
    funext i
    exact (completePrefix_at hv m u (Fin.castLE h i)).symm.trans
      ((agree i.val i.isLt).trans (completePrefix_at hv n v i))
  · rintro rfl
    have agree : Agree n (completePrefix hv m u) (completePrefix hv n (restrict q h u)) := by
      intro i hi
      exact (completePrefix_at hv m u ⟨i, lt_of_lt_of_le hi h⟩).trans
        (completePrefix_at hv n (restrict q h u) ⟨i, hi⟩).symm
    exact nested.trans (N.prefix agree).subset

/-- Each finite label represents one occupied cell and every occupied
cell at the specified depth occurs exactly once. -/
noncomputable def cellEquiv (n : ℕ) :
    Word q n ≃ Set.range (fun a => N.cell a n) := by
  refine Equiv.ofBijective (fun w => ⟨represented N hv n w, completePrefix hv n w, rfl⟩) ?_
  constructor
  · intro u v e
    exact (represented_subset_iff N hv le_rfl u v).mp (congrArg Subtype.val e).subset
  · rintro ⟨_, a, rfl⟩
    exact ⟨fun i => a i.val, Subtype.ext (represented_at N hv n a)⟩

theorem subset_iff (h : n ≤ m) (u : Word q m) (v : Word q n) :
    (cellEquiv N hv m u).val ⊆ (cellEquiv N hv n v).val ↔ restrict q h u = v :=
  represented_subset_iff N hv h u v

include hv in
/-- The conversion factor also counts the distinct actual subcells contained
in any occupied cell, independently of every diameter in the model. -/
theorem subcell_count (h : n ≤ m) (C : Set.range (fun a => N.cell a n)) :
    Nat.card {D : Set.range (fun a => N.cell a m) // D.val ⊆ C.val} =
      ∏ j ∈ Finset.Ico n m, Nat.totient (q j) := by
  obtain ⟨v, rfl⟩ := (cellEquiv N hv n).surjective C
  rw [← multiplicity q h v, fiber_as_card]
  symm
  apply Nat.card_congr
  exact Equiv.subtypeEquiv (cellEquiv N hv m) (fun u => (subset_iff N hv h u v).symm)

end Geometry

end Resolution.Counts
