import R2DProofs.FixedRead
import R2DProofs.JointCapacity
import Mathlib.Data.Fintype.Pi

/-!
# A criterion stated in terms of the distinctions an owner admits

No numerical bound is assumed. Each individual question has finitely
many attained answers. An open-ended sequence of strict splits is then
the sole obstruction to a single finite joint classification.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.Exhaustion
open R2D.Proofs.JointCapacity R2D.PartI.Carry

variable {I X : Type} {Y : I → Type} (q : (i : I) → X → Y i)

def Fresh (f : ℕ → I) (n : ℕ) :=
  ∃ x y, (∀ j < n, q (f j) x = q (f j) y) ∧ q (f n) x ≠ q (f n) y

def Exhausts := ¬ ∃ f : ℕ → I, ∀ n, Fresh q f n

theorem stops {K : ℕ} (h : CommonDomain q K) : Exhausts q := by
  rintro ⟨f,step⟩
  obtain ⟨p,a⟩ := h
  have k : CommonDomain (fun i => q (f i)) K := ⟨p,fun i => a (f i)⟩
  obtain ⟨n,e⟩ := stabilizes _ ((uniform_iff _ _).mpr k)
  obtain ⟨x,y,old,d⟩ := step (n+1)
  exact d (e n le_rfl x y (fun i hi => old i (Finset.mem_range.mp hi)) (n+1))

/-- If no finite panel is complete, choose a fresh test at each stage.
The pairs it separates can change with the stage. -/
theorem basis_of_stops (h : Exhausts q) : ∃ s : Finset I, Complete q s := by
  by_contra nope
  have grow (s : Finset I) : ∃ i, ∃ x y, Agree q s x y ∧ q i x ≠ q i y := by
    have g : ¬ Complete q s := fun hs => nope ⟨s,hs⟩
    unfold Complete at g
    push_neg at g
    obtain ⟨x,y,e,i,d⟩ := g
    exact ⟨i,x,y,e,d⟩
  choose g newTest using grow
  let a : ℕ → Finset I := Nat.rec ∅ (fun _ t => insert (g t) t)
  have mem (n : ℕ) (j : ℕ) (hj : j < n) : g (a j) ∈ a n := by
    induction n with
    | zero => omega
    | succ n ih =>
      change g (a j) ∈ insert (g (a n)) (a n)
      rcases lt_or_eq_of_le (Nat.le_of_lt_succ hj) with t | t
      · exact Finset.mem_insert_of_mem (ih t)
      · rw [t]
        exact Finset.mem_insert_self _ _
  apply h
  refine ⟨fun n => g (a n),fun n => ?_⟩
  obtain ⟨x,y,e,d⟩ := newTest (a n)
  exact ⟨x,y,fun j hj => e _ (mem n j hj),d⟩

theorem from_basis (fin : ∀ i, Finite (Set.range (q i))) {s : Finset I} (e : Complete q s) :
    ∃ K, CommonDomain q K := by
  letI : ∀ i : s, Fintype (Set.range (q i.val)) := fun i => @Fintype.ofFinite _ (fin i.val)
  let V := (i : s) → Set.range (q i.val)
  let p (x : X) : V := fun i => Set.rangeFactorization (q i.val) x
  refine ⟨Fintype.card V,(Fintype.equivFin V) ∘ p,fun i => (determines_iff _ _).mpr ?_⟩
  intro x y z
  have k : p x = p y := (Fintype.equivFin V).injective z
  exact e x y (fun j hj => congrArg Subtype.val (congrFun k ⟨j,hj⟩)) i

/-- Equivalent to a finite common classification, stated solely in
terms of permitted readings and the pairs that they separate. -/
theorem criterion :
    (∃ K, CommonDomain q K) ↔ (∀ i, Finite (Set.range (q i))) ∧ Exhausts q := by
  constructor
  · rintro ⟨K,h⟩
    refine ⟨?_,stops q h⟩
    obtain ⟨p,u⟩ := h
    intro i
    exact FixedRead.finite_outputs p (q i) (u i) (by infer_instance)
  · rintro ⟨f,h⟩
    obtain ⟨s,k⟩ := basis_of_stops q h
    exact from_basis q f k

/-- A family that admits a single joint read for each finite panel
can be bounded by checking each of its members individually. -/
theorem joint_admitted
    (join : ∀ s : Finset I, ∃ j, ∀ i ∈ s, Determines (q j) (q i)) (K : ℕ) :
    CommonDomain q K ↔ ∀ i, ∃ p : X → Fin K, Determines p (q i) := by
  constructor
  · rintro ⟨p,h⟩ i
    exact ⟨p,h i⟩
  · intro h
    apply (uniform_iff q K).mp
    intro s
    obtain ⟨j,ok⟩ := join s
    obtain ⟨p,a⟩ := h j
    exact ⟨p,fun x y e i hi =>
      (determines_iff _ _).mp (ok i hi) x y ((determines_iff _ _).mp a x y e)⟩

end R2D.Proofs.Exhaustion
