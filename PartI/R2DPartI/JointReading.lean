import R2DPartI.Boundary
import R2DPartI.Carry

/-!
# Testing a stronger symmetry on independent peer comparisons

At each native alternative, classify a nonempty set of admitted extensions.
The question here is whether two such classifications can be read on
slices of a common product comparison whose equality of labels is invariant
under arbitrary permutations of the joint alternatives. This last symmetry
is stronger than separate relabeling of the peers. It is tested explicitly.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.PartI.JointReading

variable {A B O G P Q : Type}

def Blind (p : A → O) : Prop := ∀ x y, p x = p y

/-- The two marginal partitions are recovered when the other entry is
fixed. The permuted tuples need not retain their original label, only
the same relation of agreement or disagreement. -/
def Joint (p : A → O) (r : B → P) : Prop :=
  ∃ E : (A × B) → (A × B) → Prop, Equivalence E ∧
    (∀ (σ : Equiv.Perm (A × B)) x y, E (σ x) (σ y) ↔ E x y) ∧
    (∀ a a' b, E (a,b) (a',b) ↔ p a = p a') ∧
    (∀ a b b', E (a,b) (a,b') ↔ r b = r b')

/-- Only the swap of two joint alternatives with a third held fixed
is needed for this transfer. -/
theorem transfer {p : A → O} {r : B → P} (h : Joint p r)
    {a a' : A} {b b' : B} (ha : a ≠ a') (hb : b ≠ b') :
    p a = p a' ↔ r b = r b' := by
  obtain ⟨E,_,symm,left,right⟩ := h
  have n₁ : (a,b) ≠ (a',b) := fun e => ha (congrArg Prod.fst e)
  have n₂ : (a,b) ≠ (a,b') := fun e => hb (congrArg Prod.snd e)
  have t := symm (Equiv.swap (a',b) (a,b')) (a,b) (a',b)
  rw [Equiv.swap_apply_of_ne_of_ne n₁ n₂, Equiv.swap_apply_left, right, left] at t
  exact t.symm

theorem blind_joint {p : A → O} {r : B → P} (h : Blind p) (k : Blind r) : Joint p r :=
  ⟨fun _ _ => True, ⟨fun _ => trivial, fun _ => trivial, fun _ _ => trivial⟩,
    fun _ _ _ => Iff.rfl, fun x y _ => iff_of_true trivial (h x y),
    fun _ x y => iff_of_true trivial (k x y)⟩

theorem faithful_joint {p : A → O} {r : B → P}
    (h : Function.Injective p) (k : Function.Injective r) : Joint p r :=
  ⟨Eq, ⟨fun _ => rfl, fun e => e.symm, fun u v => u.trans v⟩,
    fun σ _ _ => σ.injective.eq_iff, fun x y z => by simp [h.eq_iff],
    fun x y z => by simp [k.eq_iff]⟩

/-- A single proper refinement on an anchor comparison determines both
partitions throughout any family linked to that comparison by Joint.
No cardinal law or numerical occurrence ratio is assumed. -/
theorem calibrated {p : A → O} {q : A → G} {r : B → P} {s : B → Q}
    (first : Joint p r) (second : Joint q s)
    {a a' : A} (same : p a = p a') (apart : q a ≠ q a') :
    Blind r ∧ Function.Injective s := by
  have h : a ≠ a' := fun e => apart (congrArg q e)
  constructor
  · intro b b'
    by_cases e : b = b'
    · exact congrArg r e
    · exact (transfer first h e).mp same
  · intro b b' e
    by_contra hn
    exact apart ((transfer second h hn).mpr e)

theorem blind_count [DecidableEq P] [Fintype B] [Nonempty B] {r : B → P} (h : Blind r) :
    (Finset.univ.image r).card = 1 := by
  obtain ⟨b⟩ := ‹Nonempty B›
  apply Finset.card_eq_one.mpr
  refine ⟨r b,?_⟩
  ext z
  simp only [Finset.mem_image, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact ⟨fun ⟨x,hx⟩ => hx.symm.trans (h x b), fun hz => ⟨b,hz.symm⟩⟩

theorem response [DecidableEq P] [DecidableEq Q] [Fintype B] [Nonempty B] {p : A → O} {q : A → G}
    {r : B → P} {s : B → Q} (first : Joint p r) (second : Joint q s)
    {a a' : A} (same : p a = p a') (apart : q a ≠ q a') :
    (Finset.univ.image r).card = 1 ∧ (Finset.univ.image s).card = Fintype.card B := by
  obtain ⟨h,k⟩ := calibrated first second same apart
  exact ⟨blind_count h, (Finset.card_image_of_injective _ k).trans Finset.card_univ⟩

/-- Independent relabelings of the two coordinates preserve the first
projection. It still ignores the second. Full product symmetry fails. -/
theorem separate_insufficient :
    (∀ (σ τ : Equiv.Perm Bool) (x y : Bool × Bool),
      (σ x.1,τ x.2).1 = (σ y.1,τ y.2).1 ↔ x.1 = y.1) ∧
    (∀ a a' b : Bool, (a,b).1 = (a',b).1 ↔ id a = id a') ∧
    (∀ a b b' : Bool, (a,b).1 = (a,b').1 ↔ (fun _ => ()) b = (fun _ => ()) b') ∧
    ¬ Joint (id : Bool → Bool) (fun _ : Bool => ()) := by
  refine ⟨fun σ _ _ _ => σ.injective.eq_iff, fun _ _ _ => Iff.rfl,
    fun _ _ _ => iff_of_true rfl rfl, ?_⟩
  intro h
  have e : (false : Bool) ≠ true := by decide
  exact e ((transfer h e e).mpr rfl)

/-- Either ordering of the two readings is allowed before one
specifies which should distinguish the anchor pair. -/
theorem opposite :
    Joint (fun _ : Bool => ()) (fun _ : Bool => ()) ∧
    Joint (id : Bool → Bool) (id : Bool → Bool) ∧
    (fun _ : Bool => ()) false = (fun _ : Bool => ()) true ∧
    id false ≠ id true :=
  ⟨blind_joint (fun _ _ => rfl) (fun _ _ => rfl),
   faithful_joint Function.injective_id Function.injective_id,rfl,by decide⟩

end R2D.PartI.JointReading
