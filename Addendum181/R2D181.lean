import Std

/-!
# R²D • Addendum 181 • Exact replacement through successive changes

Companion to §§181.1–2 and Appendix A. No external packages.
The published statement is at
https://r2dscience.github.io/r2d-canon-publication/addenda/addendum-181-simulation-and-recursive-replacement.html

All initial conditions are admitted. Every instruction is available in every
state. A model has a deterministic update, an initial encoding and a reading.
It receives no side channel. Exactness tests only observable predictions.

Sections 1 and 2 concern arbitrary deterministic systems. Section 3 applies
them to the stair light. Section 4 proves the numerical minima over all
finite deterministic models with these interfaces.
-/

set_option autoImplicit false

namespace R2D

structure System (X A O : Type) where
  step : X → A → X
  read : X → O

variable {X Y A O : Type}

/-- The empty list reads the initial state. Instructions run left to right. -/
def System.answer (s : System X A O) (x : X) (w : List A) : O :=
  s.read (w.foldl s.step x)

/-- Equality of every observable result, including the present one. -/
def Same (s : System X A O) (x y : X) : Prop :=
  ∀ w, s.answer x w = s.answer y w

/-- A simulator need only agree on the result of each experiment. -/
def Exact (s : System X A O) (t : System Y A O) (e : X → Y) : Prop :=
  ∀ x w, t.answer (e x) w = s.answer x w

/-! ## 1. A prescribed replacement, equations (181.1) and (181.2) -/

/-- States merged by p must stay merged after any one common instruction. -/
def Stable (s : System X A O) (p : X → Y) : Prop :=
  ∀ x y, p x = p y → ∀ a, p (s.step x a) = p (s.step y a)

/-- The one-step condition is necessary and sufficient for an update on
the retained values. At unattained values the update may act as identity.
This existence proof uses classical choice to select representatives. -/
theorem stable_iff_update (s : System X A O) (p : X → Y) :
    Stable s p ↔ ∃ u : Y → A → Y, ∀ x a, u (p x) a = p (s.step x a) := by
  constructor
  · intro h
    classical
    let u : Y → A → Y := fun y a =>
      if hy : ∃ x, p x = y then p (s.step (Classical.choose hy) a) else y
    refine ⟨u, ?_⟩
    intro x a
    have hx : ∃ z, p z = p x := ⟨x, rfl⟩
    dsimp only [u]
    rw [dif_pos hx]
    exact h _ x (Classical.choose_spec hx) a
  · rintro ⟨u, hu⟩ x y hxy a
    rw [← hu x a, ← hu y a, hxy]

/-- A compatible update and a correct reading suffice for any finite run. -/
theorem exact_of_step (s : System X A O) (t : System Y A O) (e : X → Y)
    (now : ∀ x, t.read (e x) = s.read x)
    (next : ∀ x a, t.step (e x) a = e (s.step x a)) : Exact s t e := by
  intro x w
  induction w generalizing x with
  | nil => exact now x
  | cons a w ih =>
    change t.answer (t.step (e x) a) w = s.answer (s.step x a) w
    rw [next]
    exact ih (s.step x a)

/-- In particular the retained value itself can be the observable. -/
theorem stable_predicts (s : System X A O) (p : X → Y) (h : Stable s p) :
    ∃ u : Y → A → Y, ∀ x (w : List A), w.foldl u (p x) = p (w.foldl s.step x) := by
  obtain ⟨u, hu⟩ := (stable_iff_update s p).mp h
  exact ⟨u, exact_of_step ⟨s.step, p⟩ ⟨u, id⟩ p (fun _ => rfl) hu⟩

/-! ## 2. Which distinctions must every exact model preserve? -/

/-- This implication requires only correct observable answers. There is no
hypothesis that a model's internal update commutes with its encoding. -/
theorem Exact.same_of_merge {s : System X A O} {t : System Y A O} {e : X → Y}
    (h : Exact s t e) {x y : X} (hxy : e x = e y) : Same s x y := by
  intro w
  rw [← h x w, ← h y w, hxy]

theorem Same.after_step {s : System X A O} {x y : X}
    (h : Same s x y) (a : A) : Same s (s.step x a) (s.step y a) :=
  fun w => h (a :: w)

/-- One state for each distinct attainable function of future instructions. -/
def Profiles (s : System X A O) := { f : List A → O // ∃ x, s.answer x = f }

def profile (s : System X A O) (x : X) : Profiles s :=
  ⟨s.answer x, x, rfl⟩

/-- An instruction shifts the argument of every future experiment. -/
def profileSystem (s : System X A O) : System (Profiles s) A O where
  read q := q.val []
  step q a := ⟨fun w => q.val (a :: w), by
    obtain ⟨x, hx⟩ := q.property
    refine ⟨s.step x a, ?_⟩
    rw [← hx]
    rfl⟩

theorem profile_exact (s : System X A O) :
    Exact s (profileSystem s) (profile s) :=
  exact_of_step _ _ _ (fun _ => rfl) (fun _ _ => rfl)

/-- The exact model above merges every pair that any exact model can merge. -/
theorem profile_coarsest (s : System X A O) (t : System Y A O) (e : X → Y)
    (h : Exact s t e) {x y : X} (hxy : e x = e y) :
    profile s x = profile s y :=
  Subtype.ext (funext (h.same_of_merge hxy))

/-- Two states can share an encoding in some exact model precisely when
all their readings agree for all finite experiments. -/
theorem can_merge_iff (s : System X A O) (x y : X) :
    (∃ (Z : Type) (t : System Z A O) (e : X → Z), Exact s t e ∧ e x = e y)
      ↔ Same s x y := by
  constructor
  · rintro ⟨_, _, _, h, he⟩
    exact h.same_of_merge he
  · intro hs
    exact ⟨Profiles s, profileSystem s, profile s, profile_exact s,
      Subtype.ext (funext hs)⟩

/-- Every exact model maps its attained initial encodings onto all attainable
profiles. This version states minimality without choosing any representatives. -/
theorem profiles_covered (s : System X A O) (t : System Y A O) (e : X → Y)
    (h : Exact s t e) :
    ∃ f : {y : Y // ∃ x, e x = y} → Profiles s,
      ∀ q, ∃ y, f y = q := by
  let f : {y : Y // ∃ x, e x = y} → Profiles s := fun y =>
    ⟨t.answer y.val, by
      obtain ⟨x, hx⟩ := y.property
      exact ⟨x, by rw [← hx]; exact funext (fun w => (h x w).symm)⟩⟩
  refine ⟨f, ?_⟩
  intro q
  obtain ⟨x, hx⟩ := q.property
  refine ⟨⟨e x, x, rfl⟩, Subtype.ext ?_⟩
  exact (funext (h x)).trans hx

/-! ## 3. The same stair light under two instruction sets -/

namespace Stairs

/-- Downstairs first, upstairs second. False means down. -/
abbrev Position := Bool × Bool

def light (x : Position) : Bool := x.1 != x.2

inductive Side where
  | downstairs
  | upstairs

def flip (x : Position) : Side → Position
  | .downstairs => (!x.1, x.2)
  | .upstairs   => (x.1, !x.2)

def reversals : System Position Side Bool := ⟨flip, light⟩

inductive Command where
  | reverse (side : Side)
  | setDown

def change (x : Position) : Command → Position
  | .reverse a => flip x a
  | .setDown   => (false, x.2)

def extended : System Position Command Bool := ⟨change, light⟩

/-- The extra instruction leaves every old experiment unchanged. -/
theorem old_experiments_preserved (x : Position) (w : List Side) :
    extended.answer x (w.map Command.reverse) = reversals.answer x w := by
  induction w generalizing x with
  | nil => rfl
  | cons a w ih => exact ih (flip x a)

/-- Either reversal changes the reading, regardless of the actual positions. -/
theorem flip_light (x : Position) (a : Side) : light (flip x a) = !light x := by
  rcases x with ⟨d, u⟩
  cases a <;> cases d <;> cases u <;> rfl

def lightOnly : System Bool Side Bool := ⟨fun b _ => !b, id⟩

theorem light_exact : Exact reversals lightOnly light :=
  exact_of_step _ _ _ (fun _ => rfl) (fun x a => (flip_light x a).symm)

/-- Under reversals the present light is precisely the distinction needed. -/
theorem reversal_class (x y : Position) :
    Same reversals x y ↔ light x = light y :=
  ⟨fun h => h [], fun h => light_exact.same_of_merge h⟩

/-- A counterexample to (181.1) after the additional instruction. -/
theorem both_off_split :
    light (false, false) = light (true, true) ∧
    extended.answer (false, false) [.setDown] ≠
      extended.answer (true, true) [.setDown] :=
  ⟨rfl, by decide⟩

theorem light_not_stable : ¬ Stable extended light := by
  intro h
  exact both_off_split.2 (h _ _ both_off_split.1 .setDown)

/-- The present light and the light after setting downstairs down
determine both original switch positions. -/
def recover (now afterSet : Bool) : Position := (now != afterSet, afterSet)

theorem recover_positions (x : Position) :
    recover (extended.answer x []) (extended.answer x [.setDown]) = x := by
  rcases x with ⟨d, u⟩
  cases d <;> cases u <;> rfl

theorem extended_class (x y : Position) : Same extended x y ↔ x = y := by
  constructor
  · intro h
    calc
      x = recover (extended.answer x []) (extended.answer x [.setDown]) :=
        (recover_positions x).symm
      _ = recover (extended.answer y []) (extended.answer y [.setDown]) := by
        rw [h [], h [.setDown]]
      _ = y := recover_positions y
  · rintro rfl w
    rfl

/-- This is a lower bound for any state type, including infinite ones. -/
theorem extended_separates {t : System Y Command Bool} {e : Position → Y}
    (h : Exact extended t e) {x y : Position} (he : e x = e y) : x = y :=
  (extended_class x y).mp (h.same_of_merge he)

/-- Supplying actual movement as a separate observation restores the
on/off update. This changes the input available to the simulator. -/
def moved (x : Position) (a : Command) : Bool :=
  match a with
  | .reverse _ => true
  | .setDown => x.1

theorem with_movement (x : Position) (a : Command) :
    light (change x a) = if moved x a then !light x else light x := by
  cases a with
  | reverse s => exact flip_light x s
  | setDown =>
    rcases x with ⟨d, u⟩
    cases d <;> cases u <;> rfl

/-! ## 4. Two forms of the minimality theorem -/

/-- A representation is least if it is exact and its states can be
injected into the state type of every exact model. This definition
also admits competitors whose state types are infinite. -/
def Least (s : System X A O) (t : System Y A O) (p : X → Y) : Prop :=
  Exact s t p ∧
    ∀ (Z : Type) (other : System Z A O) (e : X → Z), Exact s other e →
      ∃ i : Y → Z, ∀ a b, i a = i b → a = b

/-- Direct proof without numerical cardinality or a choice of arbitrary
representatives. False and true are realized by (false,false) and
(false,true). In the extended case each position represents itself. -/
theorem least_presentations :
    Least reversals lightOnly light ∧ Least extended extended id := by
  constructor
  · refine ⟨light_exact, ?_⟩
    intro Z other e h
    refine ⟨fun b => e (false, b), ?_⟩
    intro a b hab
    have ha (c : Bool) : light (false, c) = c := by cases c <;> rfl
    calc
      a = light (false, a) := (ha a).symm
      _ = light (false, b) :=
        (reversal_class _ _).mp (h.same_of_merge hab)
      _ = b := ha b
  · refine ⟨fun _ _ => rfl, ?_⟩
    intro Z other e h
    exact ⟨e, fun _ _ hab => extended_separates h hab⟩

/-! The numerical proof below uses Fin n, the type of n available states. -/

/-- A model with n available states exists. The encoding can be arbitrary. -/
def Fits (s : System X A O) (n : Nat) : Prop :=
  ∃ (t : System (Fin n) A O) (e : X → Fin n), Exact s t e

def Minimum (s : System X A O) (n : Nat) : Prop :=
  Fits s n ∧ ∀ m, Fits s m → n ≤ m

def encode2 (x : Position) : Fin 2 := if light x then 1 else 0

def model2 : System (Fin 2) Side Bool where
  step q _ := if q = 0 then 1 else 0
  read q := q == 1

theorem two_suffice : Fits reversals 2 := by
  refine ⟨model2, encode2, exact_of_step _ _ _ ?_ ?_⟩
  · rintro ⟨d, u⟩
    cases d <;> cases u <;> rfl
  · rintro ⟨d, u⟩ a
    cases a <;> cases d <;> cases u <;> rfl

theorem two_necessary (m : Nat) (h : Fits reversals m) : 2 ≤ m := by
  obtain ⟨t, e, he⟩ := h
  have sep : (e (false, false)).val ≠ (e (false, true)).val := by
    intro hval
    have hlight := (reversal_class _ _).mp (he.same_of_merge (Fin.ext hval))
    exact Bool.false_ne_true hlight
  omega

/-- One code for each position. No assumptions about codes in the lower bound. -/
def encode4 : Position → Fin 4
  | (false, false) => 0
  | (false, true)  => 1
  | (true, false)  => 2
  | (true, true)   => 3

def decode4 (q : Fin 4) : Position := (decide (q.val ≥ 2), q.val % 2 == 1)

theorem code_roundtrip (x : Position) : decode4 (encode4 x) = x := by
  rcases x with ⟨d, u⟩
  cases d <;> cases u <;> rfl

def model4 : System (Fin 4) Command Bool where
  step q a := encode4 (change (decode4 q) a)
  read q := light (decode4 q)

theorem four_suffice : Fits extended 4 := by
  refine ⟨model4, encode4, exact_of_step _ _ _ ?_ ?_⟩
  · intro x
    exact congrArg light (code_roundtrip x)
  · intro x a
    exact congrArg (fun y => encode4 (change y a)) (code_roundtrip x)

theorem four_necessary (m : Nat) (h : Fits extended m) : 4 ≤ m := by
  obtain ⟨t, e, he⟩ := h
  have sep (x y : Position) (hxy : x ≠ y) : (e x).val ≠ (e y).val :=
    fun heq => hxy (extended_separates he (Fin.ext heq))
  have h01 := sep (false, false) (false, true) (by decide)
  have h02 := sep (false, false) (true, false) (by decide)
  have h03 := sep (false, false) (true, true) (by decide)
  have h12 := sep (false, true) (true, false) (by decide)
  have h13 := sep (false, true) (true, true) (by decide)
  have h23 := sep (true, false) (true, true) (by decide)
  omega

theorem reversal_minimum : Minimum reversals 2 :=
  ⟨two_suffice, two_necessary⟩

theorem extended_minimum : Minimum extended 4 :=
  ⟨four_suffice, four_necessary⟩

/-- The same readings and switch positions. Exactly one new instruction. -/
theorem addendum181 : Minimum reversals 2 ∧ Minimum extended 4 :=
  ⟨reversal_minimum, extended_minimum⟩

end Stairs
end R2D
