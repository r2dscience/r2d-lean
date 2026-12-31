import Std

/-!
At a fixed boundary, E x y means that substituting y for x preserves the
identity in question. E need not be symmetric or transitive. The equivalence
closure below concerns equality of readings, not the reversal of dynamics.
-/
namespace R2D.Addendum260.Replacement

variable {X : Type} {E : X → X → Prop}

inductive Same (E : X → X → Prop) : X → X → Prop
  | refl (x : X) : Same E x x
  | edge {x y : X} : E x y → Same E x y
  | symm {x y : X} : Same E x y → Same E y x
  | trans {x y z : X} : Same E x y → Same E y z → Same E x z

def Stable {Y : Type} (E : X → X → Prop) (f : X → Y) : Prop :=
  ∀ x y, E x y → f x = f y

def Exact {Y : Type} (E : X → X → Prop) (f : X → Y) : Prop :=
  ∀ x y, f x = f y ↔ Same E x y

def Onto {Y : Type} (f : X → Y) : Prop := ∀ y, ∃ x, f x = y

theorem stable_closure {Y : Type} {f : X → Y} (h : Stable E f) {x y : X}
    (p : Same E x y) : f x = f y := by
  induction p with
  | refl => rfl
  | edge e => exact h _ _ e
  | symm _ ih => exact ih.symm
  | trans _ _ ih jh => exact ih.trans jh

theorem exact_stable {Y : Type} {f : X → Y} (h : Exact E f) : Stable E f :=
  fun x y e => (h x y).2 (.edge e)

theorem least_equivalence {R : X → X → Prop} (hr : Equivalence R)
    (h : ∀ x y, E x y → R x y) {x y : X} (p : Same E x y) : R x y := by
  induction p with
  | refl => exact hr.refl _
  | edge e => exact h _ _ e
  | symm _ ih => exact hr.symm ih
  | trans _ _ ih jh => exact hr.trans ih jh

/-- Witnesses given before any bit labels. -/
structure Split (E : X → X → Prop) where
  a : X
  b : X
  apart : ¬ Same E a b
  covers : ∀ x, Same E a x ∨ Same E b x

namespace Split
variable (s : Split E)

noncomputable def code (x : X) : Bool := by
  classical
  exact if Same E s.a x then false else true

theorem zero_iff (x : X) : s.code x = false ↔ Same E s.a x := by
  classical
  simp [code]

theorem one_iff (x : X) : s.code x = true ↔ Same E s.b x := by
  constructor
  · intro h
    rcases s.covers x with p|p
    · rw [(s.zero_iff x).2 p] at h
      contradiction
    · exact p
  · intro p
    cases h : s.code x with
    | true => rfl
    | false => exact (s.apart (((s.zero_iff x).1 h).trans p.symm)).elim

theorem code_a : s.code s.a = false := (s.zero_iff _).2 (.refl _)
theorem code_b : s.code s.b = true := (s.one_iff _).2 (.refl _)

theorem onto_code : Onto s.code := by
  rintro (_|_)
  · exact ⟨s.a, s.code_a⟩
  · exact ⟨s.b, s.code_b⟩

theorem exact_code : Exact E s.code := by
  intro x y
  constructor
  · intro h
    cases hx : s.code x with
    | false => exact ((s.zero_iff _).1 hx).symm.trans ((s.zero_iff _).1 (h.symm.trans hx))
    | true => exact ((s.one_iff _).1 hx).symm.trans ((s.one_iff _).1 (h.symm.trans hx))
  · intro p
    rcases s.covers x with q|q
    · exact ((s.zero_iff x).2 q).trans ((s.zero_iff y).2 (q.trans p)).symm
    · exact ((s.one_iff x).2 q).trans ((s.one_iff y).2 (q.trans p)).symm

def decode {Y : Type} (f : X → Y) (b : Bool) : Y := if b then f s.b else f s.a

theorem stable_factor {Y : Type} {f : X → Y} (h : Stable E f) (x : X) :
    s.decode f (s.code x) = f x := by
  cases e : s.code x with
  | false => exact stable_closure h ((s.zero_iff x).1 e)
  | true => exact stable_closure h ((s.one_iff x).1 e)

theorem unique_factor {Y : Type} {f : X → Y} {g : Bool → Y}
    (h : ∀ x, g (s.code x) = f x) : g = s.decode f := by
  funext bit
  cases bit with
  | false => simpa only [s.code_a] using h s.a
  | true => simpa only [s.code_b] using h s.b

theorem stable_iff_factor {Y : Type} (f : X → Y) :
    Stable E f ↔ ∃ g : Bool → Y, ∀ x, g (s.code x) = f x := by
  constructor
  · exact fun h => ⟨s.decode f, s.stable_factor h⟩
  · rintro ⟨g,h⟩ x y e
    exact (h x).symm.trans ((congrArg g (exact_stable s.exact_code x y e)).trans (h y))

theorem unique_bit {f : X → Bool} (h : Exact E f) :
    f = s.code ∨ f = (fun x => !(s.code x)) := by
  have ne : f s.a ≠ f s.b := fun e => s.apart ((h _ _).1 e)
  have eq := s.stable_factor (exact_stable h)
  cases ha : f s.a <;> cases hb : f s.b
  · exact (ne (ha.trans hb.symm)).elim
  · left
    funext x
    rw [← eq x]
    cases s.code x <;> simp [decode,ha,hb]
  · right
    funext x
    rw [← eq x]
    cases s.code x <;> simp [decode,ha,hb]
  · exact (ne (ha.trans hb.symm)).elim
end Split

theorem binary_criterion :
    Nonempty (Split E) ↔ ∃ f : X → Bool, Onto f ∧ Exact E f := by
  constructor
  · rintro ⟨s⟩
    exact ⟨s.code,s.onto_code,s.exact_code⟩
  · rintro ⟨f,onto,h⟩
    obtain ⟨a,ha⟩ := onto false
    obtain ⟨b,hb⟩ := onto true
    refine ⟨⟨a,b,?_,?_⟩⟩
    · intro e
      have q := (h a b).2 e
      rw [ha,hb] at q
      contradiction
    · intro x
      cases hx : f x
      · exact .inl ((h _ _).1 (ha.trans hx.symm))
      · exact .inr ((h _ _).1 (hb.trans hx.symm))

end R2D.Addendum260.Replacement
