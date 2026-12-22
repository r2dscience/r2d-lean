import R2DPartI.StableReading
import R2DProofs.Exhaustion

/-!
# Counted continuations in a specified comparison domain

X indexes positions in possible complete comparisons. The extension
operator assigns a count to a permitted context and test. The finite
Part I counted sum is a special case. This operator is not kappa.
Agreement of all tested counts includes permission when zero means
absence. The contexts and their admissibility are fixed throughout.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.CountedContext
open R2D.PartI
variable {X A M : Type}
abbrev Counter (A X : Type) := A → (X → ℕ) → X → ℕ
abbrev Test (R : X → X → Prop) (f : X → ℕ) := StableReading.Respects R f
variable (r : X → M) (E : Counter A X)

def refine (R : X → X → Prop) (x y : X) :=
  R x y ∧ ∀ a f, Test R f → E a f x = E a f y

def same : ℕ → X → X → Prop
  | 0 => fun x y => r x = r y
  | n+1 => refine E (same n)

def Full (x y : X) := ∀ n, same r E n x y

def Stable (R : X → X → Prop) :=
  Equivalence R ∧ (∀ x y, R x y → r x = r y) ∧
    ∀ a f, Test R f → Test R (E a f)

def Settled (n : ℕ) := same r E (n+1) = same r E n

/-- Exact agreement with the published finite counted refinements. -/
theorem partI [Fintype X] (w : A → X → X → ℕ) (n : ℕ) :
    same r (StableReading.extend w) n = StableReading.same r w n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [same,ih]
    rfl

theorem equiv (n : ℕ) : Equivalence (same r E n) := by
  induction n with
  | zero => exact ⟨fun _ => rfl,fun h => Eq.symm h,fun h k => Eq.trans h k⟩
  | succ n ih =>
    refine ⟨fun x => ⟨ih.refl x,fun _ _ _ => rfl⟩,?_,?_⟩
    · exact fun e => ⟨ih.symm e.1,fun a f t => (e.2 a f t).symm⟩
    · exact fun e d => ⟨ih.trans e.1 d.1,fun a f t => (e.2 a f t).trans (d.2 a f t)⟩

theorem earlier {i j : ℕ} (k : i ≤ j) {x y : X} (e : same r E j x y) : same r E i x y := by
  induction k with
  | refl => exact e
  | step _ ih => exact ih e.1

theorem initial {n : ℕ} {x y : X} (e : same r E n x y) : r x = r y :=
  earlier r E (Nat.zero_le n) e

/-- Any adequate equivalence refines every finite depth. -/
theorem required {R : X → X → Prop} (s : Stable r E R) (n : ℕ) :
    ∀ x y, R x y → same r E n x y := by
  induction n with
  | zero => exact s.2.1
  | succ n ih =>
    intro x y h
    exact ⟨ih x y h,fun a f t => s.2.2 a f (fun u v k => t u v (ih u v k)) x y h⟩

theorem stable_iff (n : ℕ) : Stable r E (same r E n) ↔ Settled r E n := by
  constructor
  · intro h
    funext x y
    exact propext ⟨fun e => e.1, required r E h (n+1) x y⟩
  · intro h
    refine ⟨equiv r E n,fun _ _ => initial r E,?_⟩
    intro a f t x y e
    have k : same r E (n+1) x y := by rw [show same r E (n+1) = _ from h]; exact e
    exact k.2 a f t

/-- One full round without a split suffices for every deeper round. -/
theorem complete_iff (n : ℕ) : Settled r E n ↔ same r E n = Full r E := by
  constructor
  · intro h
    have s := (stable_iff r E n).mpr h
    funext x y
    exact propext ⟨fun k m => required r E s m x y k,fun k => k n⟩
  · intro h
    funext x y
    exact propext ⟨fun k => k.1,fun k => (show Full r E x y by rw [← h]; exact k) (n+1)⟩

/-- Agreement of the current labels extends to every depth precisely
when every allowed count on those labels is constant on the same fibers. -/
theorem no_first_split :
    (∀ a f, Test (fun x y => r x = r y) f → Test (fun x y => r x = r y) (E a f)) ↔
    ∀ x y, r x = r y → Full r E x y := by
  constructor
  · intro h x y e n
    exact required r E (R := same r E 0) ⟨equiv r E 0,fun _ _ k => k,h⟩ n x y e
  · intro h a f t x y e
    exact (h x y e 1).2 a f t

/-- The classification at depth n is the class of the comparison cut. -/
def answer (n : ℕ) (x : X) := same r E n x

theorem answer_eq (n : ℕ) (x y : X) : answer r E n x = answer r E n y ↔ same r E n x y := by
  have s := equiv r E n
  constructor
  · intro e
    exact Eq.mpr (congrFun e y) (s.refl y)
  · intro h
    funext z
    exact propext ⟨s.trans (s.symm h),s.trans h⟩

theorem split (n : ℕ) (h : ¬ Settled r E n) :
    ∃ x y, same r E n x y ∧ ¬ same r E (n+1) x y := by
  by_contra! k
  apply h
  funext x y
  exact propext ⟨fun e => e.1,k x y⟩

/-- The obstruction from the earlier capacity proof is exactly
nontermination of the exhaustive counted refinement process. -/
theorem exhaustion_iff : Exhaustion.Exhausts (answer r E) ↔ ∃ n, Settled r E n := by
  constructor
  · intro h
    by_contra! never
    apply h
    refine ⟨fun i => i+1,fun n => ?_⟩
    obtain ⟨x,y,k,d⟩ := split r E n (never n)
    exact ⟨x,y,fun j hj => (answer_eq r E _ _ _).mpr (earlier r E hj k),
      fun e => d ((answer_eq r E _ _ _).mp e)⟩
  · rintro ⟨n,h⟩ ⟨f,all⟩
    have inc (i : ℕ) : i ≤ f i := by
      induction i with
      | zero => exact Nat.zero_le _
      | succ i ih =>
        obtain ⟨x,y,e,d⟩ := all (i+1)
        by_contra! k
        apply d
        exact (answer_eq r E _ _ _).mpr (earlier r E (by omega : f (i+1) ≤ f i)
          ((answer_eq r E _ _ _).mp (e i (by omega))))
    obtain ⟨x,y,e,d⟩ := all (n+1)
    have k := earlier r E (inc n) ((answer_eq r E _ _ _).mp (e n (by omega)))
    rw [(complete_iff r E n).mp h] at k
    exact d ((answer_eq r E _ _ _).mpr (k _))

end R2D.Proofs.CountedContext
