import R2D.Bridge

/-!
# Addendum 248. Changing multiplicities without changing permissions

Every class has at least one possible realization. Any permitted transition
between two classes admits all choices of endpoints above those classes.
No count of realizations is required. A realization is an available case,
not an assertion that a passage through that case has occurred.
-/
namespace R2D.Realizations
open R2D.Renewal
universe u v w
variable {X : Type u} {Z : Type v} {Y : Type w}
variable {T : X → X → Prop} {π : Z → X}

def Onto (π : Z → X) : Prop := ∀ x, ∃ z, π z = x
def expanded (T : X → X → Prop) (π : Z → X) (z z' : Z) : Prop := T (π z) (π z')

/-- Duplicate cases can always use the very same successor. -/
theorem shared_successor (ht : Total T) (hp : Onto π) {a b : Z} (e : π a = π b) :
    ∃ c, expanded T π a c ∧ expanded T π b c := by
  obtain ⟨y,k⟩ := ht (π a)
  obtain ⟨c,rfl⟩ := hp y
  exact ⟨c,k,by unfold expanded; rw [← e]; exact k⟩

theorem same_fibre (ht : Total T) (hp : Onto π) {r : Z → Y}
    (A : Action (expanded T π) r) {a b : Z} (e : π a = π b) : r a = r b := by
  obtain ⟨c,h,k⟩ := shared_successor ht hp e
  exact (kernel_compatible A h k).mpr (show r c = r c from rfl)

/-- A map on cases preserving every allowed step factors through the classes.
    The permutation and inverse on the answer space are unchanged. -/
theorem descend (ht : Total T) (hp : Onto π) {r : Z → Y}
    (A : Action (expanded T π) r) :
    ∃ (q : X → Y) (B : Action T q),
      (∀ z, r z = q (π z)) ∧ B.next = A.next ∧ B.undo = A.undo := by
  let f : X → Z := fun x => Classical.choose (hp x)
  have section_eq (x : X) : π (f x) = x := Classical.choose_spec (hp x)
  let q : X → Y := fun x => r (f x)
  have step : ∀ ⦃x y⦄, T x y → A.next (q x) = q y := by
    intro x y h
    exact A.step (show expanded T π (f x) (f y) by unfold expanded; rwa [section_eq,section_eq])
  exact ⟨q,⟨A.next,A.undo,A.left,A.right,step⟩,
    fun z => same_fibre ht hp A (section_eq (π z)).symm,rfl,rfl⟩

theorem unique_reading (hp : Onto π) {q q' : X → Y}
    (h : ∀ z, q (π z) = q' (π z)) : q = q' := by
  funext x
  obtain ⟨z,rfl⟩ := hp x
  exact h z

def liftAction (π : Z → X) {q : X → Y} (A : Action T q) :
    Action (expanded T π) (fun z => q (π z)) where
  next := A.next
  undo := A.undo
  left := A.left
  right := A.right
  step := fun _ _ h => A.step h

/-- The same answer set can support a forward/inverse distinction on either side. -/
theorem inverse_invariant (ht : Total T) (hp : Onto π) (Y : Type w) :
    (∃ (r : Z → Y) (A : Action (expanded T π) r) (z : Z), A.next (r z) ≠ A.undo (r z)) ↔
    ∃ (q : X → Y) (B : Action T q) (x : X), B.next (q x) ≠ B.undo (q x) := by
  constructor
  · rintro ⟨r,A,z,h⟩
    obtain ⟨q,B,eq,f,g⟩ := descend ht hp A
    exact ⟨q,B,π z,by rw [f,g,← eq]; exact h⟩
  · rintro ⟨q,B,x,h⟩
    obtain ⟨z,rfl⟩ := hp x
    exact ⟨_,liftAction π B,z,h⟩

/-- No hypothesis of finiteness or of equal sizes of fibres. -/
theorem exact_four_invariant (ht : Total T) (hp : Onto π) (Y : Type w) :
    (∃ (r : Z → Y) (A : Action (expanded T π) r), ExactFour A) ↔
    ∃ (q : X → Y) (B : Action T q), ExactFour B := by
  constructor
  · rintro ⟨r,A,h4,z,h2⟩
    obtain ⟨q,B,eq,f,_⟩ := descend ht hp A
    refine ⟨q,B,?_,π z,?_⟩
    · rw [f]; exact h4
    · rw [f,← eq]; exact h2
  · rintro ⟨q,B,h4,x,h2⟩
    obtain ⟨z,rfl⟩ := hp x
    exact ⟨_,liftAction π B,h4,z,h2⟩

/-- If only the coarse permissions are fixed, restrictions between copies
    can create distinctions. Both examples project to the same one-state loop. -/
theorem restrict_edges_changes_answer :
    (∀ x y, Bridge.paired x y → (fun _ _ : Direction.Mark => True) x y) ∧
    (∃ (q : Direction.Mark → Direction.Mark) (B : Action Bridge.paired q), ExactFour B) ∧
    ¬ (∃ (q : Direction.Mark → Direction.Mark)
        (A : Action (fun _ _ => True) q), ExactFour A) := by
  refine ⟨fun _ _ _ => trivial,⟨_,Bridge.pairedAction,Bridge.paired_exact⟩,?_⟩
  rintro ⟨q,A,_,x,h⟩
  have e := A.step (x:=x) (y:=x) trivial
  exact h (by rw [e,e])

end R2D.Realizations
