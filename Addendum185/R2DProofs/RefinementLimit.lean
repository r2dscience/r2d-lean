import R2DProofs.LocalComparisons
import R2DProofs.ConservedSplits

/-!
# A common integer count for the successive comparison classes

Every label is attained. The projection only forgets the distinctions
of the last refinement. The theorem relates integer counts on these
nested classes to the stopping criterion for the actual continuation
tests. It assigns no fixed weight to an occurrence at a new boundary.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.RefinementLimit
open CountedContext ConservedSplits
variable {X M A : Type} (r : X → M) (E : Counter A X)

abbrev Level (n : ℕ) : Type := ↥(Set.range (answer r E n))

def mark (n : ℕ) (x : X) : Level r E n := ⟨answer r E n x,x,rfl⟩

theorem mark_eq (n : ℕ) (x y : X) :
    mark r E n x = mark r E n y ↔ same r E n x y :=
  Subtype.ext_iff.trans (answer_eq r E n x y)

theorem reaches (n : ℕ) : Function.Surjective (mark r E n) := by
  rintro ⟨_,x,rfl⟩
  exact ⟨x,rfl⟩

def forget (n : ℕ) (z : Level r E (n+1)) : Level r E n :=
  mark r E n (Classical.choose z.property)

theorem projects (n : ℕ) (x : X) :
    forget r E n (mark r E (n+1) x) = mark r E n x := by
  apply (mark_eq r E n _ _).mpr
  exact ((answer_eq r E (n+1) _ x).mp
    (Classical.choose_spec (mark r E (n+1) x).property)).1

theorem onto (n : ℕ) : Function.Surjective (forget r E n) := by
  intro z
  obtain ⟨x,rfl⟩ := reaches r E n z
  exact ⟨_,projects r E n x⟩

theorem injective_iff (n : ℕ) : Function.Injective (forget r E n) ↔ Settled r E n := by
  constructor
  · intro h
    funext x y
    apply propext
    refine ⟨fun e => e.1,fun e => (mark_eq r E _ _ _).mp (h ?_)⟩
    rw [projects,projects]
    exact (mark_eq r E _ _ _).mpr e
  · intro h u v e
    obtain ⟨x,rfl⟩ := reaches r E _ u
    obtain ⟨y,rfl⟩ := reaches r E _ v
    rw [projects,projects] at e
    rw [mark_eq, show same r E (n+1) = same r E n from h]
    exact (mark_eq r E _ _ _).mp e

theorem later {n m : ℕ} (h : Settled r E n) (k : n ≤ m) : Settled r E m := by
  funext x y
  apply propext
  refine ⟨fun e => e.1, fun e => ?_⟩
  have v := earlier r E k e
  rw [(complete_iff r E n).mp h] at v
  exact v (m+1)

theorem stops_iff : Settles (forget r E) ↔ Exhaustion.Exhausts (answer r E) := by
  rw [exhaustion_iff]
  exact ⟨fun ⟨n,h⟩ => ⟨n,(injective_iff r E n).mp (h n le_rfl)⟩,
    fun ⟨n,h⟩ => ⟨n,fun m k => (injective_iff r E m).mpr (later r E h k)⟩⟩

variable [levels : ∀ n, Fintype (Level r E n)]

theorem conservation : Conserved (forget r E) ↔ Exhaustion.Exhausts (answer r E) :=
  (conserved_iff _ (onto r E)).trans (stops_iff r E)

theorem finite_reading :
    (∃ K, JointCapacity.CommonDomain (answer r E) K) ↔ Conserved (forget r E) := by
  rw [conservation,Exhaustion.criterion]
  exact and_iff_right fun i => @Finite.of_fintype _ (levels i)

/-- Every strict refinement creates at least one more class. -/
theorem before_stop (n : ℕ) (h : ¬ Settled r E n) :
    Fintype.card (Level r E 0) + n + 1 ≤ Fintype.card (Level r E (n+1)) := by
  have g := growth _ (onto r E) n (fun k => h ((injective_iff r E n).mp k))
  induction n with
  | zero => simpa using g
  | succ n ih =>
    have k : ¬ Settled r E n := fun a => h (later r E a (by omega))
    have t := ih k (growth _ (onto r E) n (fun i => k ((injective_iff r E n).mp i)))
    omega

/-- Given a common bound K on attained classes and m classes initially,
at most K-m exhaustive rounds are needed. -/
theorem deadline (K : ℕ) (h : ∀ n, Fintype.card (Level r E n) ≤ K) :
    Settled r E (K - Fintype.card (Level r E 0)) := by
  by_contra k
  have e := (before_stop r E _ k).trans (h _)
  omega

theorem budget (w : (n : ℕ) → Level r E n → ℕ) (pos : ∀ n x, 0 < w n x)
    (keep : ∀ n, R2D.PartI.Inherited.push (forget r E n) (w (n+1)) = w n) :
    Settled r E ((∑ x, w 0 x) - Fintype.card (Level r E 0)) :=
  deadline r E _ (bound _ w pos keep)

end R2D.Proofs.RefinementLimit
