import R2DProofs.CountedContext

/-!
# Completing a classification using locally finite comparisons

A single count need consult only finitely many possible continuations.
The union over all positions or depths need not be finite.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.LocalComparisons
open CountedContext R2D.PartI
variable {X M A : Type} (r : X → M) (E : Counter A X)

def Local :=
  ∀ a x, ∃ s : Finset X, ∀ f g, (∀ u ∈ s, f u = g u) → E a f x = E a g x

theorem finite [Fintype X] : Local E := by
  intro a x
  refine ⟨Finset.univ, fun f g e => ?_⟩
  rw [show f = g from funext fun u => e u (Finset.mem_univ u)]

/-- On any finite set of cuts, deep enough finite tests pick out
all the distinctions that ever appear among these cuts. -/
theorem local_depth (s : Finset X) :
    ∃ n, ∀ x ∈ s, ∀ y ∈ s, same r E n x y → Full r E x y := by
  have d (x y : X) : ∃ n, same r E n x y → Full r E x y := by
    by_cases h : Full r E x y
    · exact ⟨0,fun _ => h⟩
    unfold Full at h
    push_neg at h
    obtain ⟨i,k⟩ := h
    exact ⟨i,fun e => (k e).elim⟩
  choose k ok using d
  refine ⟨s.sup (fun x => s.sup (k x)),?_⟩
  intro x hx y hy e
  exact ok x y (earlier r E ((Finset.le_sup (f := k x) hy).trans
    (Finset.le_sup (f := fun z => s.sup (k z)) hx)) e)

/-- Extend a prescribed count on finitely many positions to a test
that already respects some finite-depth equivalence. -/
theorem approximate (s : Finset X) (f : X → ℕ) (hf : Test (Full r E) f) :
    ∃ n g, Test (same r E n) g ∧ ∀ u ∈ s, f u = g u := by
  obtain ⟨n,h⟩ := local_depth r E s
  let pick (x : X) := s.filter (same r E n x)
  let g (x : X) := (pick x).sup f
  refine ⟨n,g,?_,?_⟩
  · intro x y e
    have k := (answer_eq r E n x y).mpr e
    have p : pick x = pick y := by
      ext z
      simp only [pick,Finset.mem_filter]
      exact and_congr_right fun _ => Iff.of_eq (congrFun k z)
    unfold g
    rw [p]
  · intro u hu
    apply le_antisymm
    · exact Finset.le_sup (f := f) (Finset.mem_filter.mpr ⟨hu,(equiv r E n).refl u⟩)
    · apply Finset.sup_le
      intro v hv
      obtain ⟨m,e⟩ := Finset.mem_filter.mp hv
      exact (hf u v (h u hu v m e)).symm.le

theorem full_stable (locality : Local E) : Stable r E (Full r E) := by
  refine ⟨⟨fun x n => (equiv r E n).refl x,fun e n => (equiv r E n).symm (e n),
    fun e d n => (equiv r E n).trans (e n) (d n)⟩,fun _ _ h => h 0,?_⟩
  intro a f t x y xy
  obtain ⟨s,p⟩ := locality a x
  obtain ⟨u,q⟩ := locality a y
  obtain ⟨n,g,h,e⟩ := approximate r E (s ∪ u) f t
  rw [p f g (fun z hz => e z (Finset.mem_union_left _ hz)),
    q f g (fun z hz => e z (Finset.mem_union_right _ hz))]
  exact (xy (n+1)).2 a g h

/-- The complete comparison relation is the largest adequate one.
A label can be replaced without naming a particular subordinate source. -/
theorem coarsest (locality : Local E) :
    Stable r E (Full r E) ∧
    ∀ R, Stable r E R → ∀ x y, R x y → Full r E x y :=
  ⟨full_stable r E locality,fun _ h x y e n => required r E h n x y e⟩

/-- The complete profiles determine a test exactly when it is constant
on full comparison classes, whether the classes are finite or infinite. -/
theorem survives {Y : Type} (f : X → Y) :
    Carry.Determines (fun x n => answer r E n x) f ↔
    ∀ x y, Full r E x y → f x = f y := by
  rw [Carry.determines_iff]
  exact ⟨fun h x y e => h x y (funext fun n => (answer_eq r E _ x y).mpr (e n)),
    fun h x y e => h x y (fun n => (answer_eq r E _ x y).mp (congrFun e n))⟩

/-- Finite lists of admitted alternatives give local operators, including
repeated entries when the same comparison cut is reached in several ways. -/
def counted (choices : A → X → List X) : Counter A X :=
  fun a f x => ((choices a x).map f).sum

theorem list_local (choices : A → X → List X) : Local (counted choices) := by
  intro a x
  refine ⟨(choices a x).toFinset,?_⟩
  intro f g k
  unfold counted
  exact congrArg List.sum (List.map_congr_left fun u hu => k u (List.mem_toFinset.mpr hu))

end R2D.Proofs.LocalComparisons
