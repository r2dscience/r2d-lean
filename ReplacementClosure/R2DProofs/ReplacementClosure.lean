import R2DProofs.CompatibleLimits
import R2DProofs.NativeContexts

/-!
# Conditions equivalent to a finite adequate classification

All comparisons here refer to the same declared family of continuation
tests. The finite classification can be obtained from those tests.
It need not be an earlier native label.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.ReplacementClosure
open R2D.PartI CountedContext RefinementLimit CompatibleLimits
variable {X A M : Type} (r : X → M) (E : Counter A X)

def Adequate :=
  ∃ K, ∃ p : X → Fin K, Stable r E (fun x y => p x = p y)

theorem capacity_of_adequate {K : ℕ} {p : X → Fin K}
    (h : Stable r E (fun x y => p x = p y)) :
    JointCapacity.CommonDomain (answer r E) K :=
  ⟨p,fun n => (Carry.determines_iff _ _).mpr fun x y k =>
    (answer_eq r E _ _ _).mpr (required r E h n x y k)⟩

theorem stops (h : Adequate r E) : Exhaustion.Exhausts (answer r E) := by
  obtain ⟨_,_,t⟩ := h
  exact Exhaustion.stops _ (capacity_of_adequate _ _ t)

variable (finite : ∀ n, Finite (Level r E n))
include finite

theorem constructs {n : ℕ} (h : Settled r E n) :
    ∃ K, ∃ p : X → Fin K, Stable r E (fun x y => p x = p y) ∧
      ∀ x y, p x = p y ↔ Full r E x y := by
  letI := @Fintype.ofFinite _ (finite n)
  let f := Fintype.equivFin (Level r E n)
  let p := f ∘ mark r E n
  have e : (fun x y => p x = p y) = same r E n := by
    funext x y
    exact propext (f.injective.eq_iff.trans (mark_eq r E n x y))
  refine ⟨_,p,?_,?_⟩
  · rw [e]
    exact (stable_iff _ _ _).mpr h
  · intro x y
    exact Iff.of_eq (congrFun (congrFun (e.trans ((complete_iff _ _ _).mp h)) x) y)

theorem adequate_iff :
    Adequate r E ↔ Exhaustion.Exhausts (answer r E) := by
  refine ⟨stops r E,fun k => ?_⟩
  obtain ⟨n,h⟩ := (exhaustion_iff r E).mp k
  obtain ⟨K,p,s,_⟩ := constructs r E finite h
  exact ⟨K,p,s⟩

theorem closure_iff :
    Adequate r E ↔ Individual r E ∧ Realizes r E := by
  rw [adequate_iff r E finite,exhaustion_iff,criterion r E finite]

theorem counts_iff :
    letI : ∀ n, Fintype (Level r E n) := fun n => @Fintype.ofFinite _ (finite n)
    Adequate r E ↔ ConservedSplits.Conserved (forget r E) := by
  letI : ∀ n, Fintype (Level r E n) := fun n => @Fintype.ofFinite _ (finite n)
  exact (adequate_iff r E finite).trans (conservation r E).symm

omit finite in
/-- On a fixed finite native domain the original unit assignments
regroup exactly at every depth, with no invented weights. -/
theorem native_weights [Fintype X] (n : ℕ) :
    Inherited.push (forget r E n) (fiberCount (mark r E (n+1))) =
      fiberCount (mark r E n) := by
  funext z
  have e : forget r E n ∘ mark r E (n+1) = mark r E n :=
    funext (projects r E n)
  rw [Inherited.inherited_count,e]

omit finite in
/-- In particular, every fixed finite domain closes under all its
declared counted comparisons. -/
theorem finite_domain [Fintype X] : Adequate r E := by
  letI : ∀ n, Fintype (Level r E n) := fun n => Fintype.ofFinite _
  have h (n : ℕ) : Fintype.card (Level r E n) ≤ Fintype.card X :=
    Fintype.card_le_of_surjective _ (reaches r E n)
  obtain ⟨k,p,s,_⟩ := constructs _ _ (fun n => by infer_instance) (deadline r E _ h)
  exact ⟨k,p,s⟩

end R2D.Proofs.ReplacementClosure
