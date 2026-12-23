import R2D187.Recovery
import Mathlib.Analysis.Complex.Basic

/-!
# Addendum 187, §§187.4–187.5

Real cardinality for every finite prefix. The lower bound needs infinitely
many genuine alternative choices. The planar upper bound holds before
shrinking. The branch-count upper bound works in any metric space once
individual nests shrink.
-/

namespace R2D187

open Cardinal

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X]

/-- No finite initial part exhausts the levels that admit both signs. -/
theorem infinitely_many_signs (hu : ∀ m, ∃ i, m < q i) (k : ℕ) :
    {i | k ≤ i ∧ 2 < q i}.Infinite := by
  apply Set.infinite_of_forall_exists_gt
  intro n
  let m := max n k
  obtain ⟨i, hi⟩ := hu (max 2 ((Finset.range (m+1)).sup q))
  have hmi : m < i := by
    by_contra! h
    have h' : q i ≤ (Finset.range (m+1)).sup q :=
      Finset.le_sup (Finset.mem_range.mpr (Nat.lt_succ_of_le h))
    exact (not_le_of_gt hi) (h'.trans (le_max_right _ _))
  exact ⟨i, ⟨(le_max_right n k).trans hmi.le, lt_of_le_of_lt (le_max_left _ _) hi⟩,
    lt_of_le_of_lt (le_max_left n k) hmi⟩

/-- Every binary sequence may be encoded on omitted levels with at least two turns. -/
theorem choices_lower (U : Set ℕ) (hU : {i | i ∈ U ∧ 2 < q i}.Infinite)
    (a : Address q) : 𝔠 ≤ #(Choices q U) := by
  classical
  let I := {i | i ∈ U ∧ 2 < q i}
  let f := hU.natEmbedding I
  let pos : ℕ → ℕ := fun k => (f k).val
  have hi : Function.Injective pos := fun _ _ e => f.injective (Subtype.ext e)
  let bits (w : ℕ → Bool) := Function.extend pos w (fun _ => false)
  let encode : (ℕ → Bool) → Choices q U := fun w i =>
    if h : 2 < q i.val then signRotation h (bits w i.val) else a i.val
  have inj : Function.Injective encode := by
    intro w z e
    funext k
    have hp : pos k ∈ U ∧ 2 < q (pos k) := (f k).property
    have hk := congrFun e (⟨pos k, hp.1⟩ : U)
    change (if h : 2 < q (pos k) then signRotation h (bits w (pos k)) else a (pos k)) =
      (if h : 2 < q (pos k) then signRotation h (bits z (pos k)) else a (pos k)) at hk
    rw [dif_pos hp.2, dif_pos hp.2] at hk
    have he := signRotation_injective hp.2 hk
    simpa only [bits, hi.extend_apply] using he
  have hb := mk_le_of_injective inj
  rwa [← power_def, mk_bool, mk_nat, two_power_aleph0] at hb

/-- A natural number at every level is already enough to specify an address. -/
theorem address_upper (q : ℕ → ℕ) : #(Address q) ≤ 𝔠 := by
  let f : Address q → (ℕ → ℕ) := fun a i => (a i).val.val
  have h : Function.Injective f := by
    intro a b he
    funext i
    exact Subtype.ext (Fin.ext (congrFun he i))
  have h' := mk_le_of_injective h
  rwa [← power_def, mk_nat, aleph0_power_aleph0] at h'

variable (N : Family q X) (a : Address q)

/-- The set of all points that realize the period schedule and first k turns. -/
def AtPrefix (k : ℕ) : Set X := {x | ∃ b : Address q, Agree k b a ∧ ∀ n, x ∈ N.cell b n}

theorem atPrefix_eq (k : ℕ) : AtPrefix N a k = Candidates N a (Set.Ici k) := by
  ext x
  simp only [AtPrefix, Candidates, Agree, Matches, Set.mem_setOf_eq, Set.mem_Ici, not_le]

/-- A continuum lower bound in any ambient space without the shrinking theorem. -/
theorem prefix_lower (hu : ∀ m, ∃ i, m < q i) (k : ℕ) : 𝔠 ≤ #(AtPrefix N a k) := by
  rw [atPrefix_eq]
  exact (choices_lower _ (infinitely_many_signs hu k) a).trans
    (mk_le_of_injective (witnesses N a (Set.Ici k)).injective)

/-- Planar form of Theorem 187.1. Even the exact cardinality of the set of
possible parameters after a finite prefix does not require shrinking. -/
theorem planar_continuum (P : Family q ℂ) (hu : ∀ m, ∃ i, m < q i) (k : ℕ) :
    #(AtPrefix P a k) = #ℝ := by
  rw [mk_real]
  refine le_antisymm ?_ (prefix_lower P a hu k)
  let f : AtPrefix P a k → ℝ × ℝ := fun x => (x.val.re, x.val.im)
  have inj : Function.Injective f := by
    intro x y h
    exact Subtype.ext (Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h))
  have h := mk_le_of_injective inj
  simpa only [mk_prod, lift_id, mk_real, continuum_mul_self] using h

/-- A different upper bound works even for ambient spaces larger than the plane. -/
theorem prefix_continuum (hs : N.Shrinks) (hu : ∀ m, ∃ i, m < q i) (k : ℕ) :
    #(AtPrefix N a k) = #ℝ := by
  rw [mk_real]
  refine le_antisymm ?_ (prefix_lower N a hu k)
  have h : AtPrefix N a k ⊆ Set.range N.point := by
    rintro x ⟨b, _, hb⟩
    exact ⟨b, (N.unique hs b hb).symm⟩
  exact (mk_le_mk_of_subset h).trans (mk_range_le.trans (address_upper q))

/-- Every legal finite list extends. One can always take the turn 1/q afterwards. -/
def completePrefix (hv : ∀ i, 2 ≤ q i) (k : ℕ) (p : (i : Fin k) → Rotation (q i)) :
    Address q :=
  fun i => if hi : i < k then p ⟨i,hi⟩ else unitRotation (hv i)

theorem completePrefix_at (hv : ∀ i, 2 ≤ q i) (k : ℕ)
    (p : (i : Fin k) → Rotation (q i)) (i : Fin k) :
    completePrefix hv k p i.val = p i := by
  simp [completePrefix, i.isLt]

/-- Theorem 187.1 with an arbitrary legal finite prefix supplied as a tuple. -/
theorem theorem187_1 (hv : ∀ i, 2 ≤ q i) (hu : ∀ m, ∃ i, m < q i) (hs : N.Shrinks)
    (k : ℕ) (p : (i : Fin k) → Rotation (q i)) :
    #{x : X | ∃ b : Address q, (∀ i : Fin k, b i.val = p i) ∧ ∀ n, x ∈ N.cell b n} = #ℝ ∧
    ∀ b : Address q, ∃! x : X, ∀ n, x ∈ N.cell b n := by
  constructor
  · have e : {x : X | ∃ b : Address q, (∀ i : Fin k, b i.val = p i) ∧ ∀ n, x ∈ N.cell b n} =
        AtPrefix N (completePrefix hv k p) k := by
      ext x
      apply exists_congr
      intro b
      apply and_congr_left'
      exact ⟨fun h i hi => (h ⟨i,hi⟩).trans (completePrefix_at hv k p ⟨i,hi⟩).symm,
        fun h i => (h i.val i.isLt).trans (completePrefix_at hv k p i)⟩
    rw [e]
    exact prefix_continuum N _ hs hu k
  · intro b
    exact ⟨N.point b, N.point_mem b, fun _ hx => N.unique hs b hx⟩

end R2D187
