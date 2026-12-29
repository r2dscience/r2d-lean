/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# R²D Addendum 246 · Constructibility, admissibility, and finality

The free extension is a construction on sets of answers. A separate
relation specifies the extensions admitted by a model. The two-world
argument below assumes both kinds of world are possible under the given
reports. It does not establish that every physical system admits both.
-/

namespace R2D246.Admissibility

section FreeExtension

variable {X D : Type}

/-- A refinement covers all old answers, and splits at least one of them. -/
def StrictProjection {Y : Type} (π : Y → X) : Prop :=
  (∀ x, ∃ y, π y = x) ∧ (∃ y z, y ≠ z ∧ π y = π z)

def forget (v : X × Bool) : X := v.1

/-- Every old question can be answered using the same rule after projection. -/
theorem free_preserves (d : X → D) :
    ∃ f : X × Bool → D, ∀ x b, f (x, b) = d x :=
  ⟨d ∘ forget, fun _ _ => rfl⟩

/-- The two extensions of each old answer are distinct. -/
theorem split_every_answer (x : X) :
    (x, false) ≠ (x, true) ∧
    forget (x, false) = x ∧ forget (x, true) = x := by
  simp [forget]

theorem free_strict_iff :
    StrictProjection (forget (X := X)) ↔ Nonempty X := by
  constructor
  · rintro ⟨_, y, _, _⟩
    exact ⟨y.1⟩
  · rintro ⟨x⟩
    exact ⟨fun z => ⟨(z, false), rfl⟩,
      (x, false), (x, true), (split_every_answer x).1, rfl⟩

end FreeExtension

section AdmittedExtensions

variable {E : Type}

/-- The relation specifies which strict extensions are admitted.
A maximal enclosure has no such successor. -/
def Maximal (larger : E → E → Prop) (e : E) : Prop :=
  ¬ ∃ e', larger e e'

theorem universal_extension_iff_no_maximal (larger : E → E → Prop) :
    (∀ e, ∃ e', larger e e') ↔ ¬ ∃ e, Maximal larger e := by
  constructor
  · rintro h ⟨e, maximal⟩
    exact maximal (h e)
  · intro h e
    exact Classical.byContradiction (fun hn => h ⟨e, hn⟩)

/-- Under universal strict extendibility the verdict of maximality is
uniformly negative, even if the observation map is constant. -/
theorem maximality_decidable_from_any_report {larger : E → E → Prop}
    (all : ∀ e, ∃ e', larger e e') {R : Type} (report : E → R) :
    ∃ f : R → Bool, ∀ e, f (report e) = true ↔ Maximal larger e := by
  refine ⟨fun _ => false, ?_⟩
  intro e
  exact ⟨fun h => Bool.noConfusion h, fun h => False.elim (h (all e))⟩

end AdmittedExtensions

section OpposedWorlds

/-- A case records the old answer x in a terminal world, or x and a
further distinction in a larger world. -/
inductive World (X : Type) where
  | terminal (x : X)
  | larger (x : X) (b : Bool)

variable {X Y : Type}

def report : World X → X
  | .terminal x => x
  | .larger x _ => x

def isTerminal : World X → Bool
  | .terminal _ => true
  | .larger _ _ => false

/-- The ambiguity holds at every report, a stronger assertion than
failure of a uniform decision procedure at one report. -/
theorem opposed_at_every_report (x : X) :
    ∃ u v : World X, report u = x ∧ report v = x ∧
      isTerminal u = true ∧ isTerminal v = false :=
  ⟨.terminal x, .larger x false, rfl, rfl, rfl, rfl⟩

theorem no_terminal_decoder (h : Nonempty X) :
    ¬ ∃ f : X → Bool, ∀ w : World X, f (report w) = isTerminal w := by
  obtain ⟨x⟩ := h
  obtain ⟨u, v, hu, hv, tu, tv⟩ := opposed_at_every_report x
  rintro ⟨f, hf⟩
  have ht := hf u
  have hn := hf v
  rw [hu, tu] at ht
  rw [hv, tv, ht] at hn
  contradiction

/-- A jointly retained reference resolves finality exactly when it
separates the two kinds of world within each old answer. -/
theorem reference_iff (a : World X → Y) :
    (∃ f : X × Y → Bool, ∀ w, f (report w, a w) = isTerminal w) ↔
      ∀ x b, a (.terminal x) ≠ a (.larger x b) := by
  classical
  constructor
  · rintro ⟨f, hf⟩ x b e
    have ht : f (x, a (.terminal x)) = true := hf (.terminal x)
    have hn : f (x, a (.larger x b)) = false := hf (.larger x b)
    rw [e, hn] at ht
    contradiction
  · intro h
    refine ⟨fun z => if a (.terminal z.1) = z.2 then true else false, ?_⟩
    intro w
    cases w with
    | terminal x => simp [report, isTerminal]
    | larger x b => simp [report, isTerminal, h x b]

/-- A reference that only processes the existing report cannot help. -/
theorem postprocessing_insufficient (h : Nonempty X) (g : X → Y) :
    ¬ ∃ f : X × Y → Bool, ∀ w : World X, f (report w, g (report w)) = isTerminal w := by
  intro hf
  obtain ⟨x⟩ := h
  exact (reference_iff (g ∘ report)).mp hf x false rfl

/-- One possible additional measurement returns the additional coordinate
when it exists, and a distinct absence signal otherwise. -/
def probe : World X → Option Bool
  | .terminal _ => none
  | .larger _ b => some b

theorem joint_reference_suffices :
    ∃ f : X × Option Bool → Bool, ∀ w : World X,
      f (report w, probe w) = isTerminal w := by
  refine ⟨fun z => z.2.isNone, ?_⟩
  intro w
  cases w <;> rfl

end OpposedWorlds

end R2D246.Admissibility
