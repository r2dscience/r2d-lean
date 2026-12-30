import Std

/-!
# Common reversible readings of an enclosing relation (Addendum 249)

The relation contains **every** permitted realization of one step. A single
permutation of the retained answers must work for all edges, including
different possible successors of one starting point. An inverse of this
permutation need not itself be a permitted step of the original relation.

No choice of a distinguished initial state, probability, or occupancy history
is used. Finiteness is stated by a list covering the domain, with repetitions
allowed. The quotient action uses classical choice of representatives.
-/

namespace R2D.Renewal

universe u v
variable {X : Type u} {Y : Type v}

/-- Every state admits another step. -/
def Total (P : X → X → Prop) : Prop := ∀ x, ∃ y, P x y

/-- A witness of finiteness that does not assign multiplicities. -/
def Covered (X : Type u) : Prop := ∃ l : List X, ∀ x, x ∈ l

/-- Both preservation and reflection of equivalence across all pairs of edges. -/
def Compatible (P : X → X → Prop) (s : Setoid X) : Prop :=
  ∀ ⦃x y a b⦄, P x y → P a b → (s.r x a ↔ s.r y b)

/-- Indistinguishability in every compatible equivalence. -/
def finest (P : X → X → Prop) : Setoid X where
  r x y := ∀ s : Setoid X, Compatible P s → s.r x y
  iseqv := {
    refl := fun x s _ => s.iseqv.refl x
    symm := fun h s hs => s.iseqv.symm (h s hs)
    trans := fun h k s hs => s.iseqv.trans (h s hs) (k s hs)
  }

variable {P : X → X → Prop}

theorem finest_compatible (P : X → X → Prop) : Compatible P (finest P) := by
  intro x y a b h k
  constructor
  · exact fun e s hs => (hs h k).mp (e s hs)
  · exact fun e s hs => (hs h k).mpr (e s hs)

theorem finest_refines {s : Setoid X} (hs : Compatible P s) {x y : X}
    (h : (finest P).r x y) : s.r x y := h s hs

/-- A common reversible update at the resolution of a specified reading. -/
structure Action (P : X → X → Prop) (q : X → Y) where
  next : Y → Y
  undo : Y → Y
  left : ∀ y, undo (next y) = y
  right : ∀ y, next (undo y) = y
  step : ∀ ⦃x y⦄, P x y → next (q x) = q y

def kernel (q : X → Y) : Setoid X where
  r x y := q x = q y
  iseqv := ⟨fun _ => rfl, Eq.symm, Eq.trans⟩

theorem kernel_compatible {q : X → Y} (A : Action P q) :
    Compatible P (kernel q) := by
  intro x y a b h k
  change q x = q a ↔ q y = q b
  rw [← A.step h, ← A.step k]
  exact ⟨congrArg A.next, fun e =>
    (A.left _).symm.trans ((congrArg A.undo e).trans (A.left _))⟩

theorem finest_respects_reading {q : X → Y} (A : Action P q) {x y : X}
    (h : (finest P).r x y) : q x = q y := h (kernel q) (kernel_compatible A)

/- Finiteness is needed only to turn injection into surjection.
   Any infinite sequence in a finite list must repeat. -/
private theorem repeats (l : List X) (s : Nat → X) (h : ∀ i, s i ∈ l) :
    ∃ i j, i < j ∧ s i = s j := by
  classical
  induction l generalizing s with
  | nil => exact False.elim (List.not_mem_nil (h 0))
  | cons a l ih =>
    by_cases ha : ∃ i, s i = a
    · obtain ⟨i, hi⟩ := ha
      by_cases hb : ∃ j, i < j ∧ s j = a
      · obtain ⟨j, hj, e⟩ := hb
        exact ⟨i, j, hj, hi.trans e.symm⟩
      · have ht : ∀ j, s (i+1+j) ∈ l := fun j =>
          (List.mem_cons.mp (h _)).resolve_left (fun e => hb ⟨i+1+j, by omega, e⟩)
        obtain ⟨j,k,hjk,e⟩ := ih (fun j => s (i+1+j)) ht
        exact ⟨i+1+j,i+1+k,by omega,e⟩
    · exact ih s (fun i =>
        (List.mem_cons.mp (h i)).resolve_left (fun e => ha ⟨i,e⟩))

private def orbit (f : X → X) (x : X) : Nat → X
  | 0 => x
  | n+1 => f (orbit f x n)

private theorem hit (f : X → X) (inj : ∀ {x y : X}, f x = f y → x = y)
    (x : X) (i j : Nat) (h : i < j) (e : orbit f x i = orbit f x j) :
    ∃ y, f y = x := by
  induction i generalizing j with
  | zero =>
    cases j with
    | zero => omega
    | succ j => exact ⟨orbit f x j, e.symm⟩
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j => exact ih j (by omega) (inj e)

private theorem onto_of_inj (fin : Covered X) (f : X → X)
    (inj : ∀ {x y : X}, f x = f y → x = y) : ∀ x, ∃ y, f y = x := by
  obtain ⟨l, hl⟩ := fin
  intro x
  obtain ⟨i, j, hij, e⟩ := repeats l (orbit f x) (fun _ => hl _)
  exact hit f inj x i j hij e

private theorem covered_quotient (fin : Covered X) (s : Setoid X) :
    Covered (Quotient s) := by
  obtain ⟨l, hl⟩ := fin
  refine ⟨l.map (Quotient.mk s), ?_⟩
  intro q
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  exact List.mem_map.mpr ⟨x,hl x,rfl⟩

/-- Every compatible equivalence yields a permutation on its classes when
    the domain is finite and every case admits a successor. -/
noncomputable def onClasses (fin : Covered X) (ht : Total P)
    {s : Setoid X} (hs : Compatible P s) : Action P (Quotient.mk s) := by
  let g : X → X := fun x => Classical.choose (ht x)
  have hg (x : X) : P x (g x) := Classical.choose_spec (ht x)
  let f : Quotient s → Quotient s := Quotient.lift (fun x => Quotient.mk s (g x))
    (fun x y e => Quotient.sound ((hs (hg x) (hg y)).mp e))
  have inj : ∀ {x y}, f x = f y → x = y := by
    intro x y
    refine Quotient.inductionOn₂ x y ?_
    intro a b e
    exact Quotient.sound ((hs (hg a) (hg b)).mpr (Quotient.exact e))
  have onto := onto_of_inj (covered_quotient fin s) f inj
  let u : Quotient s → Quotient s := fun y => Classical.choose (onto y)
  have right (y) : f (u y) = y := Classical.choose_spec (onto y)
  refine ⟨f, u, fun y => inj (right (f y)), right, ?_⟩
  intro x y h
  exact Quotient.sound ((hs (hg x) h).mp (s.iseqv.refl x))

/-- The induced action on the finest quotient. -/
noncomputable def canonical (fin : Covered X) (ht : Total P) :
    Action P (Quotient.mk (finest P)) :=
  onClasses fin ht (finest_compatible P)

/-- The choice of successors cannot change the update on classes. -/
theorem update_unique (ht : Total P) {s : Setoid X}
    (A B : Action P (Quotient.mk s)) : A.next = B.next := by
  funext q
  obtain ⟨x,rfl⟩ := Quotient.exists_rep q
  obtain ⟨y,h⟩ := ht x
  exact (A.step h).trans (B.step h).symm

/-- A distinction between forward and inverse at a starting point is exactly
    a distinction between the end of a double step and that starting point. -/
theorem inverse_test {q : X → Y} (A : Action P q) {x y z : X}
    (h : P x y) (k : P y z) : A.next (q x) = A.undo (q x) ↔ q x = q z := by
  constructor
  · intro e
    calc
      q x = A.next (A.undo (q x)) := (A.right _).symm
      _ = A.next (A.next (q x)) := by rw [e]
      _ = q z := by rw [A.step h,A.step k]
  · intro e
    calc
      A.next (q x) = A.undo (A.next (A.next (q x))) := (A.left _).symm
      _ = A.undo (q x) := by rw [A.step h,A.step k,e]

/-- The criterion depends only on the original permission relation. -/
theorem distinct_inverse_iff (fin : Covered X) (ht : Total P) :
    (∃ (Y : Type u) (q : X → Y) (A : Action P q) (x : X),
      A.next (q x) ≠ A.undo (q x)) ↔
    ∃ x y z, P x y ∧ P y z ∧ ¬ (finest P).r x z := by
  constructor
  · rintro ⟨Y,q,A,x,ne⟩
    obtain ⟨y,h⟩ := ht x
    obtain ⟨z,k⟩ := ht y
    exact ⟨x,y,z,h,k,fun e =>
      ne ((inverse_test A h k).mpr (finest_respects_reading A e))⟩
  · rintro ⟨x,y,z,h,k,ne⟩
    let A := canonical fin ht
    exact ⟨_,_,A,x,fun e => ne (Quotient.exact ((inverse_test A h k).mp e))⟩

/-! ## The retained triples of Addendum 232, equation (232.3) -/

abbrev Triple := Bool × Bool × Bool

/-- Supplying a fresh digit u gives the next retained triple. -/
def feed (x : Triple) (u : Bool) : Triple := (x.1 ^^ x.2.1, u, x.2.2)

/-- Both values of the fresh digit are permitted. -/
def renewal (x y : Triple) : Prop := ∃ u, feed x u = y

/-- The last mark is invariant. -/
def mark (x : Triple) : Bool := x.2.2

theorem renewal_total : Total renewal := fun x => ⟨feed x false, false, rfl⟩

theorem mark_preserved {x y : Triple} (h : renewal x y) : mark x = mark y := by
  obtain ⟨u,rfl⟩ := h
  rfl

theorem mark_compatible : Compatible renewal (kernel mark) := by
  intro x y a b h k
  change mark x = mark a ↔ mark y = mark b
  rw [mark_preserved h,mark_preserved k]

/-- After two steps the fresh digits can specify either value of each of
    the first two coordinates, independently of the start. -/
theorem two_steps_iff (x z : Triple) :
    (∃ y, renewal x y ∧ renewal y z) ↔ mark x = mark z := by
  constructor
  · rintro ⟨y,h,k⟩
    exact (mark_preserved h).trans (mark_preserved k)
  · rcases x with ⟨s,i,j⟩
    rcases z with ⟨a,b,c⟩
    intro h
    change j = c at h
    subst c
    let u := (s ^^ i) ^^ a
    refine ⟨feed (s,i,j) u, ⟨u,rfl⟩, ⟨b,?_⟩⟩
    cases s <;> cases i <;> cases a <;> rfl

/-- Any two possible destinations of two steps from one start must agree
    for every compatible equivalence. -/
theorem same_mark_forces {s : Setoid Triple} (hs : Compatible renewal s)
    {x z : Triple} (e : mark x = mark z) : s.r x z := by
  obtain ⟨y₀,h₀,k₀⟩ := (two_steps_iff x x).mpr rfl
  obtain ⟨y₁,h₁,k₁⟩ := (two_steps_iff x z).mpr e
  exact (hs k₀ k₁).mp ((hs h₀ h₁).mp (s.iseqv.refl x))

theorem finest_renewal (x z : Triple) :
    (finest renewal).r x z ↔ mark x = mark z :=
  ⟨fun e => e (kernel mark) mark_compatible, fun e _ hs => same_mark_forces hs e⟩

/-- Both the mark partition and the indiscrete partition work, and no
    other equivalence works. This does not enumerate partitions. -/
theorem only_two_partitions (s : Setoid Triple) :
    Compatible renewal s ↔
      (∀ x y, s.r x y ↔ mark x = mark y) ∨ (∀ x y, s.r x y) := by
  constructor
  · intro hs
    let p : Bool → Triple := fun i => (false,false,i)
    by_cases split : s.r (p false) (p true)
    · have all (a b : Bool) : s.r (p a) (p b) := by
        cases a <;> cases b
        · exact s.iseqv.refl _
        · exact split
        · exact s.iseqv.symm split
        · exact s.iseqv.refl _
      right
      intro x y
      exact s.iseqv.trans (same_mark_forces hs (x:=x) (z:=p (mark x)) rfl)
        (s.iseqv.trans (all _ (mark y)) (same_mark_forces hs rfl))
    · left
      intro x y
      refine ⟨?_,same_mark_forces hs⟩
      intro e
      have hp : s.r (p (mark x)) (p (mark y)) :=
        s.iseqv.trans (same_mark_forces hs (z:=x) rfl)
          (s.iseqv.trans e (same_mark_forces hs (x:=y) rfl))
      generalize mark x = a, mark y = b at hp ⊢
      cases a <;> cases b
      · rfl
      · exact False.elim (split hp)
      · exact False.elim (split (s.iseqv.symm hp))
      · rfl
  · intro h x y a b f g
    rcases h with e | e
    · rw [e x a, e y b, mark_preserved f, mark_preserved g]
    · exact ⟨fun _ => e _ _,fun _ => e _ _⟩

theorem partitions_distinct :
    ¬ ∀ x y : Triple, mark x = mark y := by
  intro h
  have : false = true := h (false,false,false) (false,false,true)
  cases this

/-- The common permutation is the identity on the attained answers.
    This concerns a single update shared by all allowed digits, not a
    different update chosen after learning the digit. -/
theorem renewal_action_trivial {q : Triple → Y} (A : Action renewal q) (x : Triple) :
    A.next (q x) = q x ∧ A.undo (q x) = q x := by
  obtain ⟨y,h⟩ := renewal_total x
  have e : q x = q y := same_mark_forces (kernel_compatible A) (mark_preserved h)
  have f := (A.step h).trans e.symm
  exact ⟨f,(congrArg A.undo f).symm.trans (A.left _)⟩

/-! ## Which relations admit an exact four-position reading?

It is insufficient just to test the period of the finest reversible quotient.
A longer cycle can have a shorter quotient. Here we require all four-step
paths to close *before* intersecting the candidate equivalences. -/

/-- Closure at four belongs to the test, not to the underlying relation. -/
def ClosesFour (P : X → X → Prop) (s : Setoid X) : Prop :=
  ∀ ⦃a b c d e⦄, P a b → P b c → P c d → P d e → s.r a e

/-- Finest common reversible classification subject to four-step closure. -/
def finestFour (P : X → X → Prop) : Setoid X where
  r x y := ∀ s : Setoid X, Compatible P s → ClosesFour P s → s.r x y
  iseqv := {
    refl := fun x s _ _ => s.iseqv.refl x
    symm := fun h s hs hc => s.iseqv.symm (h s hs hc)
    trans := fun h k s hs hc => s.iseqv.trans (h s hs hc) (k s hs hc)
  }

theorem finestFour_compatible (P : X → X → Prop) : Compatible P (finestFour P) := by
  intro x y a b h k
  constructor
  · exact fun e s hs hc => (hs h k).mp (e s hs hc)
  · exact fun e s hs hc => (hs h k).mpr (e s hs hc)

theorem finestFour_closes (P : X → X → Prop) : ClosesFour P (finestFour P) := by
  intro a b c d e h i j k s _ hc
  exact hc h i j k

theorem finestFour_refines {s : Setoid X} (hs : Compatible P s) (hc : ClosesFour P s)
    {x y : X} (h : (finestFour P).r x y) : s.r x y := h s hs hc

/-- Closing at four and failing to close at two on some attained answer
    is the exact order-four condition. -/
def ExactFour {q : X → Y} (A : Action P q) : Prop :=
  (∀ y, A.next (A.next (A.next (A.next y))) = y) ∧
    ∃ x, A.next (A.next (q x)) ≠ q x

theorem kernel_closes {q : X → Y} {A : Action P q} (h : ExactFour A) :
    ClosesFour P (kernel q) := by
  intro a b c d e u v w z
  change q a = q e
  have r := h.1 (q a)
  rw [A.step u,A.step v,A.step w,A.step z] at r
  exact r.symm

/-- A criterion using the entire relation of possibilities, with no
    previously occupied path, initial label or count of alternatives. -/
theorem exact_four_iff (fin : Covered X) (ht : Total P) :
    (∃ (Y : Type u) (q : X → Y) (A : Action P q), ExactFour A) ↔
    ∃ x y z, P x y ∧ P y z ∧ ¬ (finestFour P).r x z := by
  constructor
  · rintro ⟨Y,q,A,h⟩
    obtain ⟨x,ne⟩ := h.2
    obtain ⟨y,u⟩ := ht x
    obtain ⟨z,v⟩ := ht y
    refine ⟨x,y,z,u,v,?_⟩
    intro e
    have a : q x = q z := finestFour_refines (kernel_compatible A) (kernel_closes h) e
    apply ne
    rw [A.step u,A.step v,a]
  · rintro ⟨x,y,z,u,v,ne⟩
    let A := onClasses fin ht (finestFour_compatible P)
    refine ⟨_,_,A,?_,x,?_⟩
    · intro t
      obtain ⟨a,rfl⟩ := Quotient.exists_rep t
      obtain ⟨b,h⟩ := ht a
      obtain ⟨c,i⟩ := ht b
      obtain ⟨d,j⟩ := ht c
      obtain ⟨e,k⟩ := ht d
      rw [A.step h,A.step i,A.step j,A.step k]
      exact (Quotient.sound (finestFour_closes P h i j k)).symm
    · rw [A.step u,A.step v]
      exact fun e => ne (Quotient.exact e.symm)

theorem renewal_no_exact_four {q : Triple → Y} (A : Action renewal q) : ¬ ExactFour A := by
  intro h
  obtain ⟨x,n⟩ := h.2
  exact n (by rw [(renewal_action_trivial A x).1,(renewal_action_trivial A x).1])

end R2D.Renewal
