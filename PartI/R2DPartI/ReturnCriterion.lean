import R2DPartI.ReplacementBalance

/-!
# A criterion for universal balance on completed returns

The cut contains every distinction needed to decide which block can
follow. A return here is any admitted finite record ending at its initial
cut. If the enclosure imposes other conditions, they must be included in
the choice of cuts and steps. No persistent microstate trajectory enters.

On strongly connected cuts, all returns balance if and only if edge gaps
are differences of integer cut values. For finitely many cuts this is
also equivalent to bounded discrepancy on all admitted records.
-/

set_option autoImplicit false

namespace R2D.PartI.ReturnCriterion
open ReplacementBalance

variable {B Q : Type} {step : Q → B → Q → Prop} {x y z : Q} {xs ys : List B}
  (Wi Wk : ℕ) (di dk : B → ℕ)

/-- All admitted suffixes may follow a record at the same readable cut. -/
theorem join (p : Admitted step x xs y) (q : Admitted step y ys z) :
    Admitted step x (xs ++ ys) z := by
  induction p with
  | nil => exact q
  | cons e _ ih => exact .cons e (ih q)

/-- Both the empty record and any finite concatenation are allowed. -/
theorem repeat_return (p : Admitted step x xs x) (n : ℕ) :
    Admitted step x (List.replicate n xs).flatten x := by
  induction n with
  | zero => exact .nil _
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons]
    exact join p ih

def discrepancy (bs : List B) : ℤ := gap Wi Wk (total di bs) (total dk bs)

theorem discrepancy_append (as bs : List B) :
    discrepancy Wi Wk di dk (as ++ bs) =
      discrepancy Wi Wk di dk as + discrepancy Wi Wk di dk bs := by
  simp only [discrepancy, gap_sum, List.map_append, List.sum_append]

/-- The gap grows linearly with the number of copies, including when
the repeated unit consists of several different blocks. -/
theorem repeated_gap (bs : List B) (n : ℕ) :
    discrepancy Wi Wk di dk (List.replicate n bs).flatten =
      (n : ℤ) * discrepancy Wi Wk di dk bs := by
  induction n with
  | zero => simp [discrepancy, total, gap]
  | succ n ih =>
    rw [List.replicate_succ, List.flatten_cons, discrepancy_append, ih]
    push_cast
    ring

theorem unbounded_of_unbalanced (p : Admitted step x xs x)
    (hne : discrepancy Wi Wk di dk xs ≠ 0) (M : ℤ) :
    ∃ bs, Admitted step x bs x ∧ M < |discrepancy Wi Wk di dk bs| := by
  refine ⟨_, repeat_return p (M.natAbs + 1), ?_⟩
  rw [repeated_gap, abs_mul]
  have h : (1 : ℤ) ≤ |discrepancy Wi Wk di dk xs| := by
    have hp := abs_pos.mpr hne
    omega
  have hm : M < |((M.natAbs + 1 : ℕ) : ℤ)| := by
    exact lt_of_lt_of_le (by omega) (le_abs_self _)
  exact hm.trans_le (le_mul_of_one_le_right (abs_nonneg _) h)

/-- Reachability is directed. Paths back may differ from the outward ones. -/
def Connected (s : Q → B → Q → Prop) : Prop :=
  ∀ a c, ∃ bs, Admitted s a bs c

def Balanced (s : Q → B → Q → Prop) : Prop :=
  ∀ a bs, Admitted s a bs a → discrepancy Wi Wk di dk bs = 0

/-- A common allowed continuation back to the origin suffices to compare
two outward records, even without global connectivity. -/
theorem same_gap (bal : Balanced Wi Wk di dk step)
    (p : Admitted step x xs y) (q : Admitted step x ys y)
    {bs : List B} (back : Admitted step y bs x) :
    discrepancy Wi Wk di dk xs = discrepancy Wi Wk di dk ys := by
  have h := (bal x _ (join p back)).trans (bal x _ (join q back)).symm
  rw [discrepancy_append, discrepancy_append] at h
  exact add_right_cancel h

/-- The forward proof chooses one admitted record from a reference cut to
each cut. Its discrepancy is independent of that choice by same_gap. -/
theorem balanced_iff_potential (conn : Connected step) :
    Balanced Wi Wk di dk step ↔
      ∃ φ : Q → ℤ, ∀ a b c, step a b c → gap Wi Wk (di b) (dk b) = φ c - φ a := by
  constructor
  · intro bal
    cases isEmpty_or_nonempty Q with
    | inl empty =>
      exact ⟨fun _ => 0, fun a => (empty.false a).elim⟩
    | inr inhabited =>
      obtain ⟨o⟩ := inhabited
      let path := fun a => Classical.choose (conn o a)
      have ok : ∀ a, Admitted step o (path a) a := fun a => Classical.choose_spec (conn o a)
      refine ⟨fun a => discrepancy Wi Wk di dk (path a), ?_⟩
      intro a b c edge
      obtain ⟨_, back⟩ := conn c o
      have h := same_gap Wi Wk di dk bal
        (join (ok a) (.cons edge (.nil c))) (ok c) back
      rw [discrepancy_append] at h
      have unitGap : discrepancy Wi Wk di dk [b] = gap Wi Wk (di b) (dk b) := by
        simp [discrepancy, total]
      rw [unitGap] at h
      exact eq_sub_iff_add_eq.mpr ((add_comm _ _).trans h)
  · rintro ⟨φ, h⟩ a bs p
    exact balance_on_return Wi Wk di dk φ h p

/-- For finite strongly connected cut sets, an arbitrarily large
discrepancy is possible precisely when some return fails balance.
This concerns absolute cross-product error. The earlier log bound
additionally needs positive native and realized counts. -/
theorem balanced_iff_bounded [Fintype Q] (conn : Connected step) :
    Balanced Wi Wk di dk step ↔
      ∃ M : ℤ, ∀ a bs c, Admitted step a bs c →
        |discrepancy Wi Wk di dk bs| ≤ M := by
  constructor
  · intro bal
    obtain ⟨φ, h⟩ := (balanced_iff_potential Wi Wk di dk conn).mp bal
    let R := ∑ a, |φ a|
    have bounds : ∀ a, -R ≤ φ a ∧ φ a ≤ R := by
      intro a
      apply abs_le.mp
      exact Finset.single_le_sum (f := fun b => |φ b|) (fun _ _ => abs_nonneg _)
        (Finset.mem_univ a)
    exact ⟨R - (-R), fun _ _ _ p => bounded_gap Wi Wk di dk φ h p bounds⟩
  · rintro ⟨M, bound⟩ a bs p
    by_contra h
    obtain ⟨zs, hz, large⟩ := unbounded_of_unbalanced Wi Wk di dk p h M
    exact not_le_of_lt large (bound a zs a hz)

end R2D.PartI.ReturnCriterion
