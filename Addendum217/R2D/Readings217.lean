/-
Copyright (c) 2026 Josh E. Baker. All rights reserved.
R²D Addendum 217 • Common readings and joint readings.
-/
import Std

namespace R2D.Addendum217

variable {X H A B T U : Type}

/-- The answer is determined on every reached class of the reading. -/
def Reads (r : X → H) (f : X → T) : Prop :=
  ∀ x y, r x = r y → f x = f y

/-- On a nonempty domain the fibre condition is equivalent to an actual decoder.
Unreached labels may be assigned the answer for any one fixed case. -/
theorem reads_iff_decoder (r : X → H) (f : X → T) (x₀ : X) :
    Reads r f ↔ ∃ g : H → T, ∀ x, g (r x) = f x := by
  classical
  constructor
  · intro h
    refine ⟨fun a => if ha : ∃ y, r y = a then f (Classical.choose ha) else f x₀, ?_⟩
    intro x
    have ha : ∃ y, r y = r x := ⟨x,rfl⟩
    exact (dif_pos ha).trans (h _ _ (Classical.choose_spec ha))
  · rintro ⟨g,hg⟩ x y e
    exact (hg x).symm.trans ((congrArg g e).trans (hg y))

/-- An edge is an identification by either observer. -/
inductive Chain (h : X → H) (a : X → A) (x : X) : X → Prop where
  | start : Chain h a x x
  | step {y z} : Chain h a x y → (h y = h z ∨ a y = a z) → Chain h a x z

theorem chain_append {h : X → H} {a : X → A} {x y z : X}
    (p : Chain h a x y) (q : Chain h a y z) : Chain h a x z := by
  induction q with
  | start => exact p
  | step _ e ih => exact .step ih e

theorem chain_reverse {h : X → H} {a : X → A} {x y : X}
    (p : Chain h a x y) : Chain h a y x := by
  induction p with
  | start => exact .start
  | step _ e ih => exact chain_append (.step .start (e.imp Eq.symm Eq.symm)) ih

/-- Each class is represented by its predicate of membership. -/
def common (h : X → H) (a : X → A) (x : X) : X → Prop := Chain h a x

def joint (h : X → H) (a : X → A) (x : X) : H × A := (h x, a x)

theorem common_eq_iff (h : X → H) (a : X → A) (x y : X) :
    common h a x = common h a y ↔ Chain h a x y := by
  constructor
  · intro e
    change common h a x y
    rw [e]
    exact .start
  · intro p
    funext z
    exact propext ⟨chain_append (chain_reverse p), chain_append p⟩

/-- Addendum 139, Theorem 6, recovered without prescribing an invariant. -/
theorem common_iff (h : X → H) (a : X → A) (f : X → T) :
    Reads (common h a) f ↔ Reads h f ∧ Reads a f := by
  constructor
  · intro hf
    exact ⟨fun x y e => hf x y ((common_eq_iff h a x y).mpr (.step .start (.inl e))),
           fun x y e => hf x y ((common_eq_iff h a x y).mpr (.step .start (.inr e)))⟩
  · rintro ⟨h₁,h₂⟩ x y e
    have p := (common_eq_iff h a x y).mp e
    clear e
    induction p with
    | start => rfl
    | step _ s ih => exact ih.trans (s.elim (h₁ _ _) (h₂ _ _))

theorem joint_iff (h : X → H) (a : X → A) (f : X → T) :
    Reads (joint h a) f ↔ ∀ x y, h x = h y → a x = a y → f x = f y := by
  constructor
  · exact fun p x y e d => p x y (Prod.ext e d)
  · exact fun p x y e => p x y (congrArg Prod.fst e) (congrArg Prod.snd e)

/-- The paired reading is the least detailed one sufficient to return both reports. -/
theorem recover_joint_iff (r : X → B) (h : X → H) (a : X → A) :
    Reads r (joint h a) ↔ Reads r h ∧ Reads r a := by
  constructor
  · exact fun p => ⟨fun x y e => congrArg Prod.fst (p x y e),
                    fun x y e => congrArg Prod.snd (p x y e)⟩
  · exact fun p x y e => Prod.ext (p.1 x y e) (p.2 x y e)

theorem common_can_only_lose (h : X → H) (a : X → A) (f : X → T) :
    Reads (common h a) f → Reads h f := fun p => ((common_iff h a f).mp p).1

theorem joint_can_only_gain (h : X → H) (a : X → A) (f : X → T) :
    Reads h f → Reads (joint h a) f :=
  fun p => (joint_iff h a f).mpr (fun x y e _ => p x y e)

/-- Strictly more joint resolution iff A splits a class of H. -/
theorem gain_iff (h : X → H) (a : X → A) :
    (∃ x y, h x = h y ∧ a x ≠ a y) ↔
    (∃ f : X → A, Reads (joint h a) f ∧ ¬ Reads h f) := by
  constructor
  · rintro ⟨x,y,e,d⟩
    exact ⟨a,(joint_iff h a a).mpr (fun _ _ _ w => w),fun p => d (p x y e)⟩
  · rintro ⟨f,hf,hn⟩
    apply Classical.byContradiction
    intro absent
    apply hn
    intro x y e
    exact (joint_iff h a f).mp hf x y e (Classical.byContradiction
      (fun d => absent ⟨x,y,e,d⟩))

/-- Fixed processing of a single record cannot refine its exact fibres. -/
theorem fixed_processing (h : X → H) (g : H → A) (f : X → T) :
    Reads (joint h (g ∘ h)) f ↔ Reads h f := by
  exact ⟨fun p x y e => (joint_iff _ _ _).mp p x y e (congrArg g e),
    joint_can_only_gain h (g ∘ h) f⟩

/-- With the same family of comparisons, two exact minimal accounts
are mutually recoverable. No metric is assumed. -/
theorem same_required_classes (h : X → H) (a : X → A) (tests : U → X → T)
    (hh : ∀ x y, h x = h y ↔ ∀ u, tests u x = tests u y)
    (ha : ∀ x y, a x = a y ↔ ∀ u, tests u x = tests u y) :
    Reads h a ∧ Reads a h := by
  exact ⟨fun x y e => (ha x y).mpr ((hh x y).mp e),
         fun x y e => (hh x y).mpr ((ha x y).mp e)⟩

/-- If the whole test family is recoverable by each observer, every common
substitution chain preserves the full vector of answers. -/
theorem tests_survive (h : X → H) (a : X → A) (tests : U → X → T)
    (hh : ∀ u, Reads h (tests u)) (ha : ∀ u, Reads a (tests u)) :
    Reads (common h a) (fun x u => tests u x) := by
  exact (common_iff _ _ _).mpr ⟨fun x y e => funext (fun u => hh u x y e),
                                 fun x y e => funext (fun u => ha u x y e)⟩

/-- Four allowed assignments of two sites. -/
abbrev Sites := Bool × Bool
def together (z : Sites) : Bool := z.1 && z.2

theorem four_common_constant (f : Sites → T)
    (hh : Reads Prod.fst f) (ha : Reads Prod.snd f) (x y : Sites) : f x = f y := by
  exact (hh x (x.1, y.2) rfl).trans (ha _ y rfl)

theorem four_joint_complete (f : Sites → T) : Reads (joint Prod.fst Prod.snd) f :=
  (joint_iff _ _ f).mpr (fun _ _ e d => congrArg f (Prod.ext e d))

theorem both_requires_pair :
    ¬ Reads Prod.fst together ∧ ¬ Reads Prod.snd together ∧
      Reads (joint Prod.fst Prod.snd) together := by
  refine ⟨fun p => ?_, fun p => ?_, four_joint_complete _⟩
  · have bad := p (true,false) (true,true) rfl
    contradiction
  · have bad := p (false,true) (true,true) rfl
    contradiction

end R2D.Addendum217
