import R2DPartI.SharedEnclosure

/-!
# Which blocks survive if the boundary reads only the net reversal?

The output below is a list of carried effects. Deleting two equal
effects preserves every endpoint parity. It may destroy the internal
compatibility of the passage. No deletion of a physical realization
or admissibility of the shorter history is inferred. This distinction
is essential when the enclosing comparison retains intermediate cuts.
-/

set_option autoImplicit false
namespace R2D.PartI.NetReduction

variable {M : Type} [DecidableEq M]

def SameEffect (u v : List M) : Prop := ∀ m, u.count m % 2 = v.count m % 2

def Reduced (u : List M) : Prop :=
  ∀ v, v.Sublist u → SameEffect v u → v = u

theorem cancel_pair {u : List M} {m : M} (repeated : 2 ≤ u.count m) :
    let v := (u.erase m).erase m
    v.Sublist u ∧ SameEffect v u ∧ v ≠ u := by
  have one : m ∈ u := List.count_pos_iff.mp (by omega)
  have two : m ∈ u.erase m := List.count_pos_iff.mp (by rw [List.count_erase_self]; omega)
  refine ⟨List.erase_sublist.trans List.erase_sublist, ?_, ?_⟩
  · intro a
    by_cases e : a = m
    · rw [e, List.count_erase_self, List.count_erase_self]
      omega
    · rw [List.count_erase_of_ne e, List.count_erase_of_ne e]
  · intro eq
    have h := congrArg List.length eq
    rw [List.length_erase_of_mem two, List.length_erase_of_mem one] at h
    have := List.count_le_length (a := m) (l := u)
    omega

/-- No numerical bound on the number of blocks is assumed. -/
theorem reduced_iff {u : List M} : Reduced u ↔ u.Nodup := by
  constructor
  · intro red
    apply List.nodup_iff_count_le_one.mpr
    intro m
    by_contra! h
    obtain ⟨sub,eq,ne⟩ := cancel_pair (u := u) (m := m) (by omega)
    exact ne (red _ sub eq)
  · intro nd v sub eq
    apply sub.eq_of_length
    apply List.Perm.length_eq
    apply List.perm_iff_count.mpr
    intro m
    have := List.nodup_iff_count_le_one.mp nd m
    have := sub.count_le m
    specialize eq m
    omega

theorem determined {u required : List M} (nd : required.Nodup)
    (effect : SameEffect u required) : Reduced u ↔ u.Perm required := by
  rw [reduced_iff]
  exact ⟨fun d => List.perm_iff_count.mpr (fun m => by
    have a := List.nodup_iff_count_le_one.mp d m
    have b := List.nodup_iff_count_le_one.mp nd m
    specialize effect m
    omega), fun e => e.nodup_iff.mpr nd⟩

/-- Endpoint reduction and symmetry of possibilities suffice together
for P1 in the resulting count domain. No actual frequencies enter. -/
theorem proportional {X : Type} {possible : List X} {label : X → M}
    {required : List M} (nd : required.Nodup)
    {actual : List (List M)} (nonempty : actual ≠ [])
    (whole : ∀ row ∈ actual, SameEffect row required)
    (red : ∀ row ∈ actual, Reduced row)
    (symm : SharedEnclosure.Exchangeable possible label required)
    {i k : M} (hi : i ∈ required) (hk : k ∈ required) (pos : 0 < (possible.map label).count i) :
    Realization.Proportional (Real.log ((actual.flatten.count k : ℝ) / actual.flatten.count i))
      (Real.log (((possible.map label).count k : ℝ) / (possible.map label).count i)) 0 :=
  SharedEnclosure.p1 nd actual nonempty
    (fun row h => (determined nd (whole row h)).mp (red row h)) symm hi hk pos

/-- A later whole with the same endpoint effect still gives a separate
set of occurrences. Reduction is relative to the chosen whole. -/
theorem two_wholes (m : M) :
    Reduced [m] ∧ SameEffect ([m] ++ [m]) [] ∧ ¬ Reduced ([m] ++ [m]) := by
  refine ⟨reduced_iff.mpr (List.nodup_singleton m), ?_, by simp [reduced_iff]⟩
  intro t
  by_cases h : m = t <;> simp [List.count_cons, h, beq_iff_eq]

end R2D.PartI.NetReduction
