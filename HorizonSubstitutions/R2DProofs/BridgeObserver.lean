import R2DProofs.JointContinuations
import R2DProofs.OppositeLimits

/-!
# Matched substitutions at a fixed observing boundary

P contains the entire exterior profile, including all named reference
values, the resolved spectrum, area and background in an application.
The comparison is of two admitted refinements per profile. Admission
and the choice of attainable profile are physical inputs. No claim is
made that these finite refinements exhaust an actual physical system.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.BridgeObserver
open R2D.PartI R2D.PartI.Carry R2D.Proofs.ThreeLevels
open PairIntervals CutInvariant JointContinuations OppositeLimits

variable {P A X : Type}

/-- On this menu a read of the overall ratio n² restricts (q,g)
to (false,false) and (true,true), by ThreeLevels.linked_iff. -/
structure Menu (P X : Type) where
  size : P → ℕ
  scale : P → ℝ
  size_pos : ∀ p, 0 < size p
  scale_pos : ∀ p, 0 < scale p
  F : ℕ → X → X
  comp : AllCuts F
  start : P → X

variable (b : Menu P X)

def sub (x : P × Bool) := interval (b.scale x.1) x.2
def rec (x : P × Bool) := outerRatio (b.size x.1) x.2
def initial (x : P × Bool) :=
  (x.1,table x.2,run b.F (cuts (b.size x.1) x.2) (b.start x.1),
    totalRatio (b.scale x.1) (b.size x.1) x.2 x.2)

theorem start_iff (x y : P × Bool) :
    initial b x = initial b y ↔ x.1 = y.1 := by
  refine ⟨fun h => (Prod.mk.inj h).1,?_⟩
  rintro h
  rcases x with ⟨p,i⟩
  rcases y with ⟨z,j⟩
  change p = z at h
  subst z
  have tt : table i = table j := by
    cases i <;> cases j
    · rfl
    · exact table_same
    · exact table_same.symm
    · rfl
  simp only [initial,tt,same_exterior b.comp (b.size p) i j,
    (linked_iff (b.size_pos p) (b.scale_pos p) i i).mpr rfl,
    (linked_iff (b.size_pos p) (b.scale_pos p) j j).mpr rfl]

theorem changes (p : P) :
    sub b (p,false) ≠ sub b (p,true) ∧ rec b (p,false) ≠ rec b (p,true) :=
  ⟨split_Q (b.scale_pos p),split_G (b.size_pos p)⟩

/-- Any full reading that includes the exterior profile. A change in
one alternative suffices, even if some other profiles are fully resolved. -/
theorem unresolved {M Z : Type} (r : P × Bool → M) (z : P × Bool → Z)
    (h : ∀ x y, r x = r y → x.1 = y.1)
    (hz : ∀ p, z (p,false) ≠ z (p,true)) :
    ¬ Determines r z ↔ ∃ p, r (p,false) = r (p,true) := by
  constructor
  · intro nd
    by_contra! sep
    apply nd
    apply (determines_iff _ _).mpr
    rintro ⟨p,i⟩ ⟨q,j⟩ e
    have eq : p = q := h _ _ e
    subst q
    cases i <;> cases j
    · rfl
    · exact (sep p e).elim
    · exact (sep p e.symm).elim
    · rfl
  · rintro ⟨p,e⟩ d
    exact hz p ((determines_iff _ _).mp d _ _ e)

theorem expose {M : Type} (r : P × Bool → M)
    (h : ∀ x y, r x = r y → x.1 = y.1)
    (s : ∀ p, r (p,false) ≠ r (p,true)) :
    Determines r (sub b) ∧ Determines r (rec b) := by
  have no : ¬ ∃ p, r (p,false) = r (p,true) := fun ⟨p,e⟩ => s p e
  exact ⟨by_contra fun t => no ((unresolved r _ h (fun p => (changes b p).1)).mp t),
    by_contra fun t => no ((unresolved r _ h (fun p => (changes b p).2)).mp t)⟩

/-- An explicit three-site comparison restores *both* answers in
the matched menu. In the four independent choices it need only restore one. -/
theorem three_sites :
    Determines (fun x : P × Bool => (x.1,triple x.2)) (sub b) ∧
    Determines (fun x : P × Bool => (x.1,triple x.2)) (rec b) :=
  expose b _ (fun _ _ e => (Prod.mk.inj e).1)
    (fun _ e => triple_ne (congrArg Prod.snd e))

theorem group_mark :
    let r := fun x : P × Bool => (x.1,run marker (cuts (b.size x.1) x.2) false)
    Determines r (sub b) ∧ Determines r (rec b) :=
  expose b _ (fun _ _ e => (Prod.mk.inj e).1)
    (fun p e => flag (b.size_pos p) false (congrArg Prod.snd e))

variable [Fintype P] (w : Ways A P Bool)

def observed := history w (initial b)

theorem test :
    (∀ x y, observed b w x = observed b w y ↔ x.1 = y.1) ↔ Balanced w :=
  JointContinuations.exact w _ (start_iff b)

theorem remembers (x y : P × Bool) (e : observed b w x = observed b w y) :
    x.1 = y.1 := (start_iff b _ _).mp ((history_iff w _ _ _).mp e 0)

/-- This exact obstruction applies also if some next-state counts
split the candidates. The witness must be a single fixed profile. -/
theorem both_iff :
    (¬ Determines (observed b w) (sub b) ∧ ¬ Determines (observed b w) (rec b)) ↔
      ∃ p, observed b w (p,false) = observed b w (p,true) := by
  rw [unresolved _ _ (remembers b w) (fun p => (changes b p).1),
    unresolved _ _ (remembers b w) (fun p => (changes b p).2), and_self]

/-- A single profile with two alternatives, equal under all counted
extensions of the specified instrument, suffices for both losses. -/
theorem loss (p : P) (h : Balanced w) :
    ¬ Determines (observed b w) (sub b) ∧ ¬ Determines (observed b w) (rec b) :=
  (both_iff b w).mpr ⟨p, ((test b w).mpr h _ _).mpr rfl⟩

def lower : Limits.Resolution (P × Bool) (ℕ → P × Bool → Prop) ℝ ℝ :=
  ⟨observed b w, sub b, fun x => innerRatio (b.size x.1)⟩

def upper : Limits.Resolution (P × Bool) (ℕ → P × Bool → Prop) ℝ ℝ :=
  ⟨observed b w,fun x => b.scale x.1,rec b⟩

/-- The two directions use the same observer. The log limits are
proved for each branch, independently of the profile chosen for
the failure of recovery. Both failures hold at every positive size. -/
theorem paired (p : P) (h : Balanced w) (i : Bool) :
    (lower b w).recurrenceHorizon (innerH (b.scale p) i) ∧
    (upper b w).distinctionHorizon (outerH (b.scale p) i) := by
  obtain ⟨l,r⟩ := loss b w p h
  obtain ⟨d,g⟩ := opposite (b.scale_pos p) i i
  exact ⟨⟨d,(determines_iff _ _).mpr fun x y e =>
    congrArg (fun t => innerRatio (b.size t)) (remembers b w x y e),l⟩,
    ⟨g,(determines_iff _ _).mpr fun x y e =>
    congrArg b.scale (remembers b w x y e),r⟩⟩

theorem example_family (p : P) (m : A → P → P → ℕ) (next : A → P × Bool → P → Bool)
    (i : Bool) :
    (lower b (route m next)).recurrenceHorizon (innerH (b.scale p) i) ∧
    (upper b (route m next)).distinctionHorizon (outerH (b.scale p) i) :=
  paired b _ p (routed m next) i

end R2D.Proofs.BridgeObserver
