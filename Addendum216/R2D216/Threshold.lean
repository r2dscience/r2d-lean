import R2D216.Adaptive
import R2D214.Cycles
import R2D214.Matching

/-!
# Adaptive questions about the variable row in Addendum 214

The oracle uses existence of a legal completion, with no witness exposed.
Its classical truth value specifies the answer, not a computational algorithm.
Each query may select a different subset and supply different marked words.
-/
namespace R2D216
open R2D214 R2D214.Wholes
open scoped Classical
set_option autoImplicit false

structure Request (ms : Marks) (k : Nat) where
  mask : List Bool
  xs : Row
  length_ok : mask.length = ms.length
  within : mask.count true ≤ k
  legal : Fits (chooseSlots true mask ms) xs

noncomputable def free (ms : Marks) (k : Nat) (q : Request ms k) : Bool :=
  decide (∃ ys, Fits ms ys ∧ chooseSlots true q.mask ys = q.xs)

noncomputable def paired (ms : Marks) (k : Nat) (q : Request ms k) : Bool :=
  decide (PairedExtension ms q.mask q.xs)

variable {ms : Marks} {m k : Nat}

theorem free_yes (q : Request ms k) : free ms k q = true :=
  decide_eq_true (free_extension plus_one q.length_ok q.legal)

theorem equal_through_half (len : ms.length = 2*m) (hk : k ≤ m)
    (q : Request ms k) : free ms k q = paired ms k q := by
  rw [free_yes]
  have a := q.within
  exact (decide_eq_true (extend_half available_partner plus_one q.length_ok
    (by omega) (by omega) q.legal)).symm

theorem no_adaptive_gain (len : ms.length = 2*m) (hk : k ≤ m)
    (s : Observer (Request ms k)) (n : Nat) :
    run (free ms k) s n [] = run (paired ms k) s n [] :=
  same_run (equal_through_half len hk) s n []

/-- Write the same Q at every chosen position, rotating it to the mark. -/
def repeatsQ (ss : Marks) : Row := ss.map (cut qq)

theorem q_record (ss : Marks) :
    Fits ss (repeatsQ ss) ∧ drift (repeatsQ ss) = (ss.length : Int) := by
  induction ss with
  | nil => exact ⟨trivial,rfl⟩
  | cons s ss ih =>
    obtain ⟨cert, d⟩ := (witnesses s (all_states s)).2.2
    refine ⟨⟨certified cert,ih.1⟩,?_⟩
    have h := ih.2
    simp only [drift,repeatsQ,List.map_cons,List.sum_cons,List.length_cons] at h ⊢
    omega

/-- The same explicit witness works at any specified set of more than
half the positions, for arbitrary required starting marks. -/
theorem q_separates {mask : List Bool} (len : mask.length = ms.length)
    (width : mask.count true ≤ k) (big : ms.length < 2 * mask.count true) :
    ∃ q : Request ms k, q.mask = mask ∧
      q.xs = repeatsQ (chooseSlots true mask ms) ∧
      free ms k q = true ∧ paired ms k q = false := by
  obtain ⟨legal,d⟩ := q_record (chooseSlots true mask ms)
  let q : Request ms k := ⟨mask,_,len,width,legal⟩
  refine ⟨q,rfl,rfl,free_yes q,?_⟩
  apply decide_eq_false
  change ¬ PairedExtension ms mask (repeatsQ (chooseSlots true mask ms))
  rintro ⟨ys,hf,eq,hp⟩
  have h := partial_bound bounded len hf
  rw [eq,d,(slot_lengths len).1,paired_drift cancels hf hp] at h
  omega

theorem width_witness (len : ms.length = 2*m) (pos : 0 < m) (hk : m < k) :
    ∃ q : Request ms k, q.mask.count true = m+1 ∧
      q.xs = repeatsQ (chooseSlots true q.mask ms) ∧
      free ms k q = true ∧ paired ms k q = false := by
  let mask := List.replicate (m+1) true ++ List.replicate (m-1) false
  have size : mask.length = ms.length := by
    simp only [mask,List.length_append,List.length_replicate]
    omega
  have width : mask.count true = m+1 := by simp [mask,List.count_replicate]
  obtain ⟨q,eq,e,hf,hp⟩ := q_separates (k := k) size (by omega) (by omega)
  exact ⟨q,eq ▸ width,by rw [eq,e],hf,hp⟩

/-- Some finite adaptive procedure separates the two rules exactly
when the capacity reaches m+1. A single question then suffices. -/
theorem threshold (len : ms.length = 2*m) (pos : 0 < m) :
    Resolves (free ms k) (paired ms k) ↔ m+1 ≤ k := by
  rw [resolves_iff]
  constructor
  · rintro ⟨q,ne⟩
    exact Nat.lt_of_not_le (fun h => ne (equal_through_half len h q))
  · intro hk
    obtain ⟨q,_,_,hf,hp⟩ := width_witness len pos hk
    exact ⟨q,by rw [hf,hp]; decide⟩

theorem first_box :
    Resolves (free marks k) (paired marks k) ↔ 117 ≤ k :=
  threshold (m := 116) marks_size (by decide)

end R2D216
