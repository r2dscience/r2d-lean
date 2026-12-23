import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Card

/-!
# Coupling an m-element class to an M-element label

A relabeling of the mM positions preserves their uniform count. The bounds
are integer inequalities and hold without divisibility assumptions.
-/

namespace R2D189.Coupling

open Finset

/-- Number the input pairs by M * j + u, then divide the same interval
into M blocks of m consecutive positions. -/
def rearrange (m M : ℕ) : Fin m × Fin M ≃ Fin M × Fin m :=
  finProdFinEquiv.trans ((finCongr (Nat.mul_comm m M)).trans finProdFinEquiv.symm)

/-- The output label is the new block index. -/
def rank {m M : ℕ} (j : Fin m) (u : Fin M) : Fin M :=
  (rearrange m M (j, u)).1

theorem rank_val {m M : ℕ} (j : Fin m) (u : Fin M) :
    (rank j u).val = (M * j.val + u.val) / m := by
  rw [Nat.add_comm]
  rfl

/-- Each output label occurs exactly m times. -/
theorem fiber_card (m M : ℕ) (r : Fin M) :
    (univ.filter fun p : Fin m × Fin M => rank p.1 p.2 = r).card = m := by
  let e := rearrange m M
  have target : (univ : Finset (Fin m)).card = m := by simp
  refine Eq.trans ?_ target
  refine card_bij (fun p _ => (e p).2) (fun _ _ => mem_univ _) ?_ ?_
  · intro p hp q hq eq
    apply e.injective
    exact Prod.ext ((show (e p).1 = r from (mem_filter.mp hp).2).trans
      (show (e q).1 = r from (mem_filter.mp hq).2).symm) eq
  · intro k _
    refine ⟨e.symm (r, k), ?_, ?_⟩
    · refine mem_filter.mpr ⟨mem_univ _, ?_⟩
      change (e (e.symm (r, k))).1 = r
      rw [e.apply_symm_apply]
    · exact congrArg Prod.snd (e.apply_symm_apply (r, k))

/-- For fixed j the output labels are contained in a short interval
starting at floor(M * j / m). -/
theorem rank_range {m M : ℕ} (j : Fin m) (u : Fin M) :
    M * j.val / m ≤ (rank j u).val ∧
      (rank j u).val < M * j.val / m + (M / m + 2) := by
  rw [rank_val]
  refine ⟨Nat.div_le_div_right (Nat.le_add_right _ _), ?_⟩
  have hu : u.val / m ≤ M / m := Nat.div_le_div_right u.isLt.le
  rw [Nat.add_div (Nat.lt_of_le_of_lt (Nat.zero_le _) j.isLt)]
  split <;> omega

theorem forward_bound (m M : ℕ) (j : Fin m) :
    (univ.image (rank (M := M) j)).card ≤ M / m + 2 := by
  let k := M * j.val / m
  let offset := fun r : Fin M => r.val - k
  have interval (r : Fin M) (hr : r ∈ univ.image (rank j)) :
      k ≤ r.val ∧ r.val < k + (M / m + 2) := by
    obtain ⟨u, _, rfl⟩ := mem_image.mp hr
    exact rank_range j u
  refine le_trans (card_le_card_of_injOn (t := range (M / m + 2)) offset ?_ ?_)
    (card_range _).le
  · intro r hr
    have h := interval r hr
    apply mem_range.mpr
    unfold offset
    omega
  · intro r hr s hs eq
    have h := interval r hr
    have g := interval s hs
    unfold offset at eq
    exact Fin.ext (by omega)

/-- Every class compatible with r is obtained by running the relabeling
backwards on one of the m positions over r. -/
theorem backward_subset (m M : ℕ) (r : Fin M) :
    (univ.filter fun j : Fin m => ∃ u, rank j u = r) ⊆
      univ.image (rank (M := m) r) := by
  intro j hj
  obtain ⟨u, hu⟩ := (mem_filter.mp hj).2
  refine mem_image.mpr ⟨(rearrange m M (j, u)).2, mem_univ _, ?_⟩
  rw [← hu]
  change (rearrange M m (rearrange m M (j, u))).1 = j
  have rev : rearrange M m = (rearrange m M).symm := by
    ext p
    · rfl
    · rfl
  rw [rev, Equiv.symm_apply_apply]

theorem backward_bound (m M : ℕ) (r : Fin M) :
    (univ.filter fun j : Fin m => ∃ u, rank j u = r).card ≤ m / M + 2 :=
  le_trans (card_le_card (backward_subset m M r)) (forward_bound M m r)

theorem forward_bound_mul (m M : ℕ) (j : Fin m) :
    (univ.image (rank (M := M) j)).card * m ≤ M + 2 * m := by
  have le := Nat.mul_le_mul_right m (forward_bound m M j)
  rw [Nat.add_mul] at le
  exact le_trans le (Nat.add_le_add_right (Nat.div_mul_le_self M m) _)

theorem backward_bound_mul (m M : ℕ) (r : Fin M) :
    (univ.filter fun j : Fin m => ∃ u, rank j u = r).card * M ≤ m + 2 * M := by
  have le := Nat.mul_le_mul_right M (backward_bound m M r)
  rw [Nat.add_mul] at le
  exact le_trans le (Nat.add_le_add_right (Nat.div_mul_le_self m M) _)

end R2D189.Coupling
