import R2D.Counts

/-! The next question can have its own domain. Only the realization map
into the parent must land over the selected answer. -/
namespace R2D.Addendum260.Reset
open Replacement Counts

variable {X Y Z : Type} {E : X → X → Prop} {F : Y → Y → Prop}
    {G : Z → Z → Prop}

/-- The new domain need not be a subset of the old one. -/
structure Within (f : X → Bool) (p : Y → X) (b : Bool) : Prop where
  preserves : ∀ y, f (p y) = b

def Factors {I J : Type} (f : X → I) (g : X → J) : Prop :=
  ∃ h : I → J, ∀ x, h (f x) = g x

theorem constant_on_fibers {I J : Type} {f : X → I} {g : X → J} (h : Factors f g)
    (x y : X) (e : f x = f y) : g x = g y := by
  obtain ⟨k,hk⟩ := h
  exact (hk x).symm.trans ((congrArg k e).trans (hk y))

theorem within_coincide {f : X → Bool} {p : Y → X} {b : Bool}
    (hp : Within f p b) (x y : Y) : f (p x) = f (p y) :=
  (hp.preserves x).trans (hp.preserves y).symm

theorem no_recovery {f : X → Bool} {p : Y → X} {b : Bool}
    (hp : Within f p b) {g : Y → Bool} (hg : Onto g) :
    ¬ Factors (f ∘ p) g := by
  obtain ⟨a,ha⟩ := hg false
  obtain ⟨c,hc⟩ := hg true
  intro fac
  have e := constant_on_fibers fac a c (within_coincide hp a c)
  rw [ha,hc] at e
  contradiction

theorem child_projects {f : X → Bool} {p : Y → X} {b : Bool}
    (hp : Within f p b) (g : Y → Bool) : Factors g (f ∘ p) :=
  ⟨fun _ => b, fun y => (hp.preserves y).symm⟩

theorem nesting {f : X → Bool} {g : Y → Bool} {p : Y → X} {q : Z → Y}
    {b c : Bool} (hp : Within f p b) (hq : Within g q c) :
    Within f (p ∘ q) b ∧ Within g q c :=
  ⟨⟨fun z => hp.preserves (q z)⟩,hq⟩

theorem changes_below (s : Split E) (t : Split F) {p : Y → X} {b : Bool}
    (h : Within s.code p b) :
    Same E (p t.a) (p t.b) ∧ ¬ Same F t.a t.b :=
  ⟨(s.exact_code _ _).1 (within_coincide h t.a t.b),t.apart⟩

theorem two_enclosures (s : Split E) (t : Split F) (u : Split G)
    {p : Y → X} {q : Z → Y} {b c : Bool}
    (hp : Within s.code p b) (hq : Within t.code q c) :
    Same E (p (q u.a)) (p (q u.b)) ∧ Same F (q u.a) (q u.b) ∧ ¬ Same G u.a u.b :=
  ⟨(changes_below s u (nesting hp hq).1).1,changes_below t u hq⟩

/-- The existence of an enclosure alone does not imply a split. -/
theorem no_split_unit (R : Unit → Unit → Prop) : ¬ Nonempty (Split R) := by
  rintro ⟨s⟩
  have h : s.a = s.b := Subsingleton.elim _ _
  exact s.apart (h ▸ (Same.refl s.a : Same R s.a s.a) : Same R s.a s.b)

theorem constant_refinement (s : Split E) (b : Bool) :
    ∃ p : Unit → X, Within s.code p b ∧ ¬ Nonempty (Split (fun _ _ : Unit => True)) := by
  obtain ⟨a,h⟩ := s.onto_code b
  exact ⟨fun _ => a, ⟨fun _ => h⟩, no_split_unit _⟩

/-- On a common carrier, a new joint record admits the old coarse read. -/
theorem joint_projects {I J : Type} (f : X → I) (g : X → J) :
    Factors (fun x => (f x,g x)) f ∧ Factors (fun x => (f x,g x)) g :=
  ⟨⟨Prod.fst,fun _ => rfl⟩,⟨Prod.snd,fun _ => rfl⟩⟩

/-- A copied bit preserves the classification. -/
theorem copy_exact {f : X → Bool} (h : Exact E f) :
    Exact E (fun x => (f x, f x)) := by
  intro x y
  simp [h x y]

end R2D.Addendum260.Reset
