import R2DProofs.RefinementLimit

/-!
# Two interchangeable realizations at every comparison position

The comparison relation prescribes a next position. Both local choices
there are admitted, independently of the choice here. The positions
are slots of a complete comparison pattern. They do not name the
subordinate realization that occupied any slot.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.RepeatedMark
open CountedContext LocalComparisons R2D.PartI
variable {Z : Type} (flag : Z → Bool) (next : Z → Z)

abbrev Cut (Z : Type) := Z × Bool

def view (x : Cut Z) := flag x.1

def options (_ : Unit) (x : Cut Z) : List (Cut Z) :=
  [(next x.1,false),(next x.1,true)]

def count := counted (options next)

theorem two (x : Cut Z) : count next () (fun _ => 1) x = 2 := rfl

def walk : ℕ → Z → Z
  | 0,z => z
  | n+1,z => walk n (next z)

def Agree (n : ℕ) (x y : Cut Z) :=
  ∀ j ≤ n, flag (walk next j x.1) = flag (walk next j y.1)

/-- The full counted refinement is exactly agreement of the finite
mark sequences, despite the twofold local multiplicity. -/
theorem window (n : ℕ) (x y : Cut Z) :
    same (view flag) (count next) n x y ↔ Agree flag next n x y := by
  induction n generalizing x y with
  | zero => simp [same,view,Agree,walk]
  | succ n ih =>
    constructor
    · intro h j hj
      cases j with
      | zero => exact initial (view flag) (count next) h
      | succ j =>
        have k := Nat.le_of_succ_le_succ hj
        let f (u : Cut Z) : ℕ := if flag (walk next j u.1) then 1 else 0
        have t : Test (same (view flag) (count next) n) f := by
          intro a b e
          unfold f
          rw [(ih a b).mp e j k]
        have w := h.2 () f t
        simp only [count,counted,options,List.map_cons,List.map_nil,
          List.sum_cons,List.sum_nil,Nat.add_zero,f] at w
        simp only [walk]
        cases ha : flag (walk next j (next x.1)) <;>
          cases hb : flag (walk next j (next y.1)) <;> simp_all
    · intro h
      refine ⟨(ih x y).mpr (fun j hj => h j (by omega)),?_⟩
      intro a f t
      have k (b : Bool) : f (next x.1,b) = f (next y.1,b) :=
        t _ _ ((ih _ _).mpr fun j hj => h (j+1) (by omega))
      simp [count,counted,options,k]

theorem source_lost (z : Z) (a b : Bool) :
    Full (view flag) (count next) (z,a) (z,b) :=
  fun _ => (window _ _ _ _ _).mpr (fun _ _ => rfl)

theorem no_source [Nonempty Z] :
    ¬ Carry.Determines (fun x n => answer (view flag) (count next) n x)
      (fun x => x.2) := by
  intro h
  obtain ⟨z⟩ := ‹Nonempty Z›
  exact Bool.false_ne_true ((survives _ _ _).mp h _ _ (source_lost flag next z _ _))

/-- Finitely many possible classes for each test depth, on any Z. -/
theorem finite_level (n : ℕ) :
    Finite (Set.range (answer (view flag) (count next) n)) := by
  let p (x : Cut Z) (i : Fin (n+1)) := flag (walk next i.val x.1)
  apply FixedRead.finite_outputs p _ _ (by infer_instance)
  apply (Carry.determines_iff _ _).mpr
  intro x y e
  exact (answer_eq _ _ _ _ _).mpr ((window _ _ _ _ _).mpr
    (fun j hj => congrFun e ⟨j,Nat.lt_succ_of_le hj⟩))

/-- A fixed context, even with a uniform number of choices, can
distinguish increasingly long sequences of comparison cuts. -/
theorem full_iff (x y : Cut Z) :
    Full (view flag) (count next) x y ↔
    ∀ i, flag (walk next i x.1) = flag (walk next i y.1) :=
  ⟨fun h i => (window _ _ _ _ _).mp (h i) i le_rfl,
    fun h _ => (window _ _ _ _ _).mpr (fun j _ => h j)⟩

theorem all_stable :
    Stable (view flag) (count next) (Full (view flag) (count next)) :=
  full_stable _ _ (list_local _)

end R2D.Proofs.RepeatedMark
