import Mathlib.Data.Fintype.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Finset.Basic

open scoped BigOperators
namespace R2DFormalGen.Continuation

-- A mechanism has an enclosing joint relation on its incoming boundary, hidden
-- admissible realization, and outgoing boundary. Internal identities need not
-- be observed by the next mechanism.
def Profile {A H B : Type} (R : A → H → B → Prop) (a : A) (b : B) : Prop :=
  ∃ h, R a h b

def Compose {A B C : Type} (P : A → B → Prop) (Q : B → C → Prop)
    (a : A) (c : C) : Prop := ∃ b, P a b ∧ Q b c

theorem compose_exact {A H B J C : Type}
    (R : A → H → B → Prop) (S : B → J → C → Prop) (a : A) (c : C) :
    Compose (Profile R) (Profile S) a c ↔
      ∃ b h j, R a h b ∧ S b j c := by
  constructor
  · rintro ⟨b, ⟨h,hr⟩, ⟨j,hs⟩⟩
    exact ⟨b,h,j,hr,hs⟩
  · rintro ⟨b,h,j,hr,hs⟩
    exact ⟨b,⟨h,hr⟩,⟨j,hs⟩⟩

theorem compose_assoc {A B C D : Type} (P : A → B → Prop)
    (Q : B → C → Prop) (R : C → D → Prop) (a : A) (d : D) :
    Compose (Compose P Q) R a d ↔ Compose P (Compose Q R) a d := by
  constructor
  · rintro ⟨c,⟨b,hp,hq⟩,hr⟩
    exact ⟨b,hp,c,hq,hr⟩
  · rintro ⟨b,hp,c,hq,hr⟩
    exact ⟨c,⟨b,hp,hq⟩,hr⟩

-- A context specifies exactly what distinctions are relevant to continuation.
def SameContinuation {A B : Type} (P : A → B → Prop) (a a' : A) : Prop :=
  ∀ b, P a b ↔ P a' b

theorem substitute_in_any_future {A B C : Type} (P : A → B → Prop)
    (Q : B → C → Prop) {a a' : A} (h : SameContinuation P a a') (c : C) :
    Compose P Q a c ↔ Compose P Q a' c := by
  constructor
  · rintro ⟨b,hp,hq⟩
    exact ⟨b,(h b).mp hp,hq⟩
  · rintro ⟨b,hp,hq⟩
    exact ⟨b,(h b).mpr hp,hq⟩

-- Conversely singleton future tests detect every missing distinction.
theorem all_futures_iff {A B : Type} (P : A → B → Prop) (a a' : A) :
    SameContinuation P a a' ↔
      ∀ Q : B → Unit → Prop, Compose P Q a () ↔ Compose P Q a' () := by
  constructor
  · intro h Q
    exact substitute_in_any_future P Q h ()
  · intro h b
    constructor
    · intro hb
      have h1 := (h (fun x _ => x=b)).mp ⟨b,hb,rfl⟩
      obtain ⟨x,hx,rfl⟩ := h1
      exact hx
    · intro hb
      have h1 := (h (fun x _ => x=b)).mpr ⟨b,hb,rfl⟩
      obtain ⟨x,hx,rfl⟩ := h1
      exact hx

-- Shared hidden context cannot be separately existentially chosen.
theorem shared_context_counterexample :
    ((∃ p : Bool, p=true) ∧ (∃ p : Bool, p=false)) ∧
      ¬ (∃ p : Bool, p=true ∧ p=false) := by decide

-- Exact elimination/reconstruction of a determined hidden variable.
theorem eliminate_eq {H : Type} (v : H) (P : H → Prop) :
    (∃ h, h=v ∧ P h) ↔ P v := by
  constructor
  · rintro ⟨h,rfl,hp⟩
    exact hp
  · intro hp
    exact ⟨v,rfl,hp⟩

-- Strict and closed interval elimination (single lower/upper pair).
theorem eliminate_closed (l u : ℝ) :
    (∃ x : ℝ, l ≤ x ∧ x ≤ u) ↔ l ≤ u := by
  constructor
  · rintro ⟨x,h1,h2⟩
    exact h1.trans h2
  · intro h
    exact ⟨l,le_rfl,h⟩

theorem eliminate_open (l u : ℝ) :
    (∃ x : ℝ, l < x ∧ x < u) ↔ l < u := by
  constructor
  · rintro ⟨x,h1,h2⟩
    exact h1.trans h2
  · intro h
    exact ⟨(l+u)/2,by linarith,by linarith⟩

-- Boolean profile is insufficient for retaining counts of hidden realizations.
theorem same_support_different_count :
    (∃ _ : Unit, True) ∧ (∃ _ : Bool, True) ∧
      Fintype.card Unit ≠ Fintype.card Bool := by decide

-- A concrete profile extracted from the PNIPAM shared temperature relation.
-- strain units = 10^-4. No sampling or temperature enumeration.
theorem bilayer_profile (l h : ℝ) :
    (∃ t : ℝ, 0 ≤ t ∧ t ≤ 19 ∧ l = -57*t ∧ h = -18*t) ↔
      -1083 ≤ l ∧ l ≤ 0 ∧ 18*l=57*h := by
  constructor
  · rintro ⟨t,ht0,ht1,hl,hh⟩
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨hl,hu,hr⟩
    refine ⟨-l/57, ?_, ?_, ?_, ?_⟩ <;> linarith

-- Compose bilateral strains with a downstream condition on high-layer strain.
theorem bilayer_receiver_profile (l k : ℝ) :
    (∃ t h : ℝ, 0 ≤ t ∧ t ≤ 19 ∧ l = -57*t ∧ h = -18*t ∧ h ≤ k) ↔
      -1083 ≤ l ∧ l ≤ 0 ∧ 18*l ≤ 57*k := by
  constructor
  · rintro ⟨t,h,ht0,ht1,hl,hh,hk⟩
    constructor
    · linarith
    constructor <;> linarith
  · rintro ⟨hl,hu,hk⟩
    refine ⟨-l/57,18*l/57,?_,?_,?_,?_,?_⟩ <;> linarith

-- A natural-valued profile preserves boundary-defined multiplicities.
-- Testing against any finite weighted continuation is equivalent to retaining
-- the full weight function, by the singleton probe. This is not a claim that
-- microscopic cardinality is the native measure of a physical boundary.
theorem weighted_future_iff {B : Type} [DecidableEq B]
    (p q : B → Nat) :
    (∀ b, p b = q b) ↔
      ∀ (s : Finset B) (w : B → Nat),
        (∑ b ∈ s, p b * w b) = ∑ b ∈ s, q b * w b := by
  constructor
  · intro h s w
    exact Finset.sum_congr rfl (fun b _ => by rw [h b])
  · intro h b
    simpa using h {b} (fun _ => 1)

#print axioms weighted_future_iff
#print axioms compose_exact
#print axioms compose_assoc
#print axioms all_futures_iff
#print axioms shared_context_counterexample
#print axioms eliminate_eq
#print axioms eliminate_closed
#print axioms eliminate_open
#print axioms same_support_different_count
#print axioms bilayer_profile
#print axioms bilayer_receiver_profile
end R2DFormalGen.Continuation
