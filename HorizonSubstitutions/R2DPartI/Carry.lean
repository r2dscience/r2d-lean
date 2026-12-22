import Std

/-!
# Part I §3.8, Definition 32, Axiom 6 and Theorem 13

The whole specifies a relation between an enclosing occurrence and tuples
of peer closures. A peer entry may itself represent a local path. Only
entries of compatible tuples qualify. The carry of such an entry in its
occurrence context reads the enclosing occurrence. This is a classification,
with no transition law, occurrence frequency or causal dynamics built in.
-/

set_option autoImplicit false

namespace R2D.PartI.Carry

variable {E I : Type} {C : I → Type}

/-- The enclosing specification. E indexes occurrence tokens, I indexes
peers, and each C a is the type of local closures at that peer. -/
abbrev Family (E I : Type) (C : I → Type) := E → ((a : I) → C a) → Prop

/-- The projection of a joint compatibility fiber onto representative a.
The same peer can admit several closures for one occurrence. -/
def Permits (D : Family E I C) (e : E) (x : Sigma C) : Prop :=
  ∃ w, D e w ∧ w x.1 = x.2

theorem representative {D : Family E I C} {e : E} {w : (a : I) → C a}
    (hw : D e w) (a : I) : Permits D e ⟨a, w a⟩ :=
  ⟨w, hw, rfl⟩

/-- Only the occurrence and the selected peer entry are kept. Evidence of
membership does not store the rest of the tuple as readable data. -/
structure Reading (D : Family E I C) where
  occurrence : E
  peerEntry : Sigma C
  valid : Permits D occurrence peerEntry

variable {D : Family E I C}

def kappa (r : Reading D) : E := r.occurrence

/-- Every peer in the chosen tuple is classified by the same occurrence.
Any claim of equivalence of local paths would require an additional premise. -/
theorem representative_carry {e : E} {w : (a : I) → C a}
    (hw : D e w) (a : I) :
    kappa (D := D) ⟨e, ⟨a, w a⟩, representative hw a⟩ = e := rfl

/-- Theorem 13, first conclusion. Exhibits two distinct readings in a
single carry fiber without assuming finiteness of all possible paths. -/
theorem two_in_fiber {e : E} {x y : Sigma C}
    (hx : Permits D e x) (hy : Permits D e y) (hne : x ≠ y) :
    ∃ r s : Reading D, kappa r = e ∧ kappa s = e ∧ r ≠ s := by
  refine ⟨⟨e, x, hx⟩, ⟨e, y, hy⟩, rfl, rfl, ?_⟩
  exact fun h => hne (congrArg Reading.peerEntry h)

/-- Theorem 13, second conclusion. Every proposed recovery rule would
have to return two different local readings on the very same argument. -/
theorem no_path_recovery {e : E} {x y : Sigma C}
    (hx : Permits D e x) (hy : Permits D e y) (hne : x ≠ y) :
    ¬ ∃ recover : E → Sigma C, ∀ r : Reading D, recover (kappa r) = r.peerEntry := by
  rintro ⟨recover, h⟩
  exact hne ((h ⟨e, x, hx⟩).symm.trans (h ⟨e, y, hy⟩))

/-! ## Which coarser distinctions are recoverable? -/

/-- A decoder is required only on labels that actually arise. -/
def Determines {X Y Z : Type} (label : X → Y) (answer : X → Z) : Prop :=
  ∃ decode : {y : Y // ∃ x, label x = y} → Z,
    ∀ x, decode ⟨label x, x, rfl⟩ = answer x

/-- No uninhabited label needs a default answer. For sufficiency,
classical choice selects a representative of each nonempty fiber. -/
theorem determines_iff {X Y Z : Type} (label : X → Y) (answer : X → Z) :
    Determines label answer ↔
      ∀ x y, label x = label y → answer x = answer y := by
  constructor
  · rintro ⟨decode, h⟩ x y hxy
    rw [← h x, ← h y]
    exact congrArg decode (Subtype.ext hxy)
  · intro h
    refine ⟨fun y => answer (Classical.choose y.property), ?_⟩
    intro x
    have hmem : ∃ z, label z = label x := ⟨x, rfl⟩
    exact h _ x (Classical.choose_spec hmem)

/-- A peer entry alone can classify its enclosing occurrence precisely if
the projections for different enclosing occurrences do not overlap. -/
theorem bare_entry_iff (D : Family E I C) :
    Determines (Reading.peerEntry (D := D)) kappa ↔
      ∀ e f x, Permits D e x → Permits D f x → e = f := by
  rw [determines_iff]
  constructor
  · intro h e f x he hf
    exact h ⟨e, x, he⟩ ⟨f, x, hf⟩ rfl
  · rintro h ⟨e, x, he⟩ ⟨f, y, hf⟩ hxy
    change x = y at hxy
    subst y
    exact h e f x he hf

/-- The enclosing reading retains a local observable precisely if that
observable is constant across all entries carried to the same occurrence.
For §3.8.5 the observable may be a permission predicate or a count of ways. -/
theorem retained_iff {Z : Type} (D : Family E I C) (q : Sigma C → Z) :
    Determines (kappa (D := D)) (fun r => q r.peerEntry) ↔
      ∀ e x y, Permits D e x → Permits D e y → q x = q y := by
  rw [determines_iff]
  constructor
  · intro h e x y hx hy
    exact h ⟨e, x, hx⟩ ⟨e, y, hy⟩ rfl
  · rintro h ⟨e, x, hx⟩ ⟨f, y, hy⟩ hef
    change e = f at hef
    subst f
    exact h e x y hx hy

/-- Even if the decoder need only handle attainable occurrence labels,
a single pair of distinct compatible readings still precludes recovery. -/
theorem no_path_on_attained {e : E} {x y : Sigma C}
    (hx : Permits D e x) (hy : Permits D e y) (hne : x ≠ y) :
    ¬ Determines (kappa (D := D)) Reading.peerEntry := by
  rintro ⟨decode, h⟩
  exact hne ((h ⟨e, x, hx⟩).symm.trans (h ⟨e, y, hy⟩))

/-! ## Finite witnesses -/

namespace Example

/-- Each of two peers reproduces the enclosing mark in its first entry.
Its second entry records a local path that may vary. -/
abbrev Entry := fun _ : Bool => Bool × Bool

def marked : Family Bool Bool Entry := fun e w => ∀ a, (w a).1 = e

def firstMark (x : Sigma Entry) : Bool := x.2.1

theorem mark_survives (r : Reading marked) : firstMark r.peerEntry = kappa r := by
  obtain ⟨w, hw, hx⟩ := r.valid
  unfold firstMark
  rw [← hx]
  exact hw r.peerEntry.1

/-- One peer has two possible paths for the same enclosing mark. -/
theorem path_lost :
    ¬ ∃ recover : Bool → Sigma Entry, ∀ r : Reading marked,
      recover (kappa r) = r.peerEntry := by
  have hx : Permits marked false ⟨false, false, false⟩ :=
    ⟨fun _ => (false, false), fun _ => rfl, rfl⟩
  have hy : Permits marked false ⟨false, false, true⟩ :=
    ⟨fun _ => (false, true), fun _ => rfl, rfl⟩
  apply no_path_recovery hx hy
  intro heq
  exact Bool.false_ne_true (congrArg (fun z : Sigma Entry => z.2.2) heq)

/-- Agreement or disagreement of two peers determines the enclosing label.
The same first peer entry can participate in either relation. -/
def parity : Family Bool Bool (fun _ => Bool) :=
  fun e w => (w false != w true) = e

theorem peer_alone_insufficient :
    ¬ Determines (Reading.peerEntry (D := parity)) kappa := by
  intro h
  have haf : Permits parity false ⟨false, false⟩ := ⟨fun _ => false, rfl, rfl⟩
  have hat : Permits parity true ⟨false, false⟩ := ⟨fun a => a, rfl, rfl⟩
  exact Bool.false_ne_true ((bare_entry_iff parity).mp h _ _ _ haf hat)

end Example
end R2D.PartI.Carry
