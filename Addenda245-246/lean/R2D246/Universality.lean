/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# R²D Addendum 246 · Finite records and the limits of inference

All cases live in a common comparison domain. Every finite list of allowed
tests may be retained jointly. Different cases may share a complete response
profile. No assertion here identifies a formal extension with a realized one.
-/

namespace R2D246.Universality

section Recovery

variable {Ω R D : Type}

/-- Only reports that can actually be obtained require an answer. -/
def Attained (r : Ω → R) := {z : R // ∃ x, r x = z}

def observed (r : Ω → R) (x : Ω) : Attained r := ⟨r x, x, rfl⟩

def Decodes (r : Ω → R) (d : Ω → D) (f : Attained r → D) : Prop :=
  ∀ x, f (observed r x) = d x

def Determines (r : Ω → R) (d : Ω → D) : Prop :=
  ∀ x y, r x = r y → d x = d y

/-- A target, including a verdict of terminality, is recoverable precisely
when every pair of cases with identical reports agrees on the target. -/
theorem recovery_iff (r : Ω → R) (d : Ω → D) :
    (∃ f, Decodes r d f) ↔ Determines r d := by
  constructor
  · rintro ⟨f, hf⟩ x y h
    have he : observed r x = observed r y := Subtype.ext h
    rw [← hf, ← hf y, he]
  · intro h
    refine ⟨fun z => d (Classical.choose z.property), ?_⟩
    intro x
    exact h _ x (Classical.choose_spec (observed r x).property)

/-- The identified target has only one rule on the attained reports. -/
theorem recovery_unique {r : Ω → R} {d : Ω → D} {f g : Attained r → D}
    (hf : Decodes r d f) (hg : Decodes r d g) : f = g := by
  funext z
  obtain ⟨x, hx⟩ := z.property
  have he : observed r x = z := Subtype.ext hx
  rw [← he, hf x, hg x]

theorem no_recovery_of_opposed_cases {r : Ω → R} {d : Ω → D} {x y : Ω}
    (same : r x = r y) (opposed : d x ≠ d y) :
    ¬ ∃ f, Decodes r d f := by
  intro hf
  exact opposed ((recovery_iff r d).mp hf x y same)

end Recovery

section Tests

variable {Ω T A : Type} (F : Ω → T → A)

/-- F x is the entire response profile. A finite joint record samples it. -/
def record (ts : List T) (x : Ω) : List A := ts.map (F x)

/-- Every old distinction survives, and at least one old class splits. -/
def Strict (ts us : List T) : Prop :=
  Determines (record F us) (record F ts) ∧
  ∃ x y, record F ts x = record F ts y ∧ record F us x ≠ record F us y

def Separates (ts : List T) (t : T) : Prop :=
  ∃ x y, record F ts x = record F ts y ∧ F x t ≠ F y t

/-- The new test can be retained alongside all earlier answers. -/
theorem append_preserves (ts us : List T) :
    Determines (record F (ts ++ us)) (record F ts) := by
  intro x y h
  exact List.map_inj_left.mpr fun t ht =>
    List.map_inj_left.mp h t (List.mem_append_left us ht)

theorem append_strict_iff (ts : List T) (t : T) :
    Strict F ts (ts ++ [t]) ↔ Separates F ts t := by
  constructor
  · rintro ⟨_, x, y, heq, hne⟩
    refine ⟨x, y, heq, ?_⟩
    intro h
    apply hne
    simp only [record, List.map_append, List.map_cons, List.map_nil] at heq ⊢
    rw [heq, h]
  · rintro ⟨x, y, heq, hne⟩
    refine ⟨append_preserves F ts [t], x, y, heq, ?_⟩
    exact fun h => hne (List.map_inj_left.mp h t (List.mem_append_right ts (by simp)))

/-- A single test witnesses the possibility of any strict enlargement.
The proposed larger record need not have been built by appending tests. -/
theorem strict_extension_iff (ts : List T) :
    (∃ us, Strict F ts us) ↔ ∃ t, Separates F ts t := by
  constructor
  · rintro ⟨us, _, x, y, heq, hne⟩
    have h : ¬ ∀ t, F x t = F y t :=
      fun e => hne (List.map_congr_left (fun t _ => e t))
    obtain ⟨t, ht⟩ := Classical.not_forall.mp h
    exact ⟨t, x, y, heq, ht⟩
  · rintro ⟨t, ht⟩
    exact ⟨ts ++ [t], (append_strict_iff F ts t).mpr ht⟩

/-- Completeness refers only to the specified tests, even when Ω contains
different worlds that none of those tests can separate. -/
def Complete (ts : List T) : Prop := Determines (record F ts) F

theorem extension_iff_incomplete (ts : List T) :
    (∃ us, Strict F ts us) ↔ ¬ Complete F ts := by
  rw [strict_extension_iff]
  constructor
  · rintro ⟨t, x, y, heq, hne⟩ h
    exact hne (congrFun (h x y heq) t)
  · intro h
    unfold Complete Determines at h
    obtain ⟨x, hx⟩ := Classical.not_forall.mp h
    obtain ⟨y, hy⟩ := Classical.not_forall.mp hx
    obtain ⟨heq, hne⟩ := Classical.not_imp.mp hy
    obtain ⟨t, ht⟩ := Classical.not_forall.mp
      (show ¬ ∀ t, F x t = F y t from fun e => hne (funext e))
    exact ⟨t, x, y, heq, ht⟩

def AlwaysRefinable : Prop := ∀ ts, ∃ us, Strict F ts us

theorem always_iff_no_complete :
    AlwaysRefinable F ↔ ¬ ∃ ts, Complete F ts := by
  unfold AlwaysRefinable
  simp only [extension_iff_incomplete, not_exists]

/-- Finite range, presented by a finite cover. The cover may contain
redundant or unattained values. -/
def FiniteRange {X Y : Type} (g : X → Y) : Prop := ∃ ys : List Y, ∀ x, g x ∈ ys

def FiniteAnswers : Prop := ∀ t, FiniteRange (fun x => F x t)

/-- A finite record has finitely many possible values if each test does. -/
theorem finite_record (h : FiniteAnswers F) (ts : List T) :
    FiniteRange (record F ts) := by
  induction ts with
  | nil => exact ⟨[[]], fun _ => by simp [record]⟩
  | cons t ts ih =>
    obtain ⟨a, ha⟩ := h t
    obtain ⟨v, hv⟩ := ih
    refine ⟨a.flatMap (fun z => v.map (List.cons z)), ?_⟩
    intro x
    exact List.mem_flatMap.mpr ⟨F x t, ha x,
      List.mem_map.mpr ⟨record F ts x, hv x, rfl⟩⟩

theorem finite_range_of_determines {X Y Z : Type} {g : X → Y} {d : X → Z}
    (hg : FiniteRange g) (h : Determines g d) : FiniteRange d := by
  classical
  obtain ⟨ys, hy⟩ := hg
  let values := fun y => if p : ∃ x, g x = y then [d (Classical.choose p)] else []
  refine ⟨ys.flatMap values, ?_⟩
  intro x
  refine List.mem_flatMap.mpr ⟨g x, hy x, ?_⟩
  have p : ∃ a, g a = g x := ⟨x, rfl⟩
  simp only [values, dif_pos p, List.mem_singleton]
  exact h x _ (Classical.choose_spec p).symm

/-- For a finite profile cover, take one distinguishing test per distinct
pair. This implication needs no bound on the range of a single answer. -/
theorem finite_profiles_give_complete (h : FiniteRange F) :
    ∃ ts, Complete F ts := by
  classical
  obtain ⟨ps, hp⟩ := h
  let pick := fun (u v : T → A) =>
    if e : ∃ t, u t ≠ v t then [Classical.choose e] else []
  refine ⟨ps.flatMap (fun u => ps.flatMap (pick u)), ?_⟩
  intro x y heq
  apply Classical.byContradiction
  intro hne
  have e := Classical.not_forall.mp
    (show ¬ ∀ t, F x t = F y t from fun z => hne (funext z))
  apply Classical.choose_spec e
  apply List.map_inj_left.mp heq
  exact List.mem_flatMap.mpr ⟨F x, hp x,
    List.mem_flatMap.mpr ⟨F y, hp y, by simp [pick, e]⟩⟩

/-- Complete finite readings exist exactly for finitely many full profiles. -/
theorem finite_complete_iff (h : FiniteAnswers F) :
    (∃ ts, Complete F ts) ↔ FiniteRange F := by
  constructor
  · rintro ⟨ts, hts⟩
    exact finite_range_of_determines (finite_record F h ts) hts
  · exact finite_profiles_give_complete F

/-- No maximal finite reading iff the permitted comparisons distinguish
infinitely many profiles. The full mathematical profile is still F x. -/
theorem always_iff_infinite_profiles (h : FiniteAnswers F) :
    AlwaysRefinable F ↔ ¬ FiniteRange F := by
  rw [always_iff_no_complete, finite_complete_iff F h]

end Tests

section Renewal

/-- Each stage reverses the common label of two compatible equal peers.
Only the two equal pairs are admitted. All records are determined by a bit. -/
def renew (b : Bool) : Nat → Bool
  | 0 => b
  | n + 1 => !(renew b n)

/-- Continuing replacement requires no label to be fixed at one step. -/
theorem renew_changes_label (b : Bool) (n : Nat) :
    renew b (n+1) ≠ renew b n := by
  rw [renew]
  cases renew b n <;> decide

/-- The label returns after two steps, at any depth. -/
theorem renew_two_steps (b : Bool) (n : Nat) :
    renew b (n+2) = renew b n := by
  rw [renew, renew, Bool.not_not]

theorem renew_injective_at_every_depth (n : Nat) (b c : Bool) :
    renew b n = renew c n → b = c := by
  induction n with
  | zero => exact fun e => e
  | succ n ih => exact fun e => ih (Bool.not_inj e)

theorem renew_complete (n : Nat) : Complete renew [n] := by
  intro x y h
  have e := List.map_inj_left.mp h n (by simp)
  exact congrArg renew (renew_injective_at_every_depth n x y e)

theorem renew_no_strict_extension (n : Nat) :
    ¬ ∃ us, Strict renew [n] us :=
  fun h => (extension_iff_incomplete renew [n]).mp h (renew_complete n)

end Renewal

section EqualityTests

/-- At input t ask whether the unknown number equals t. -/
def isNumber (n t : Nat) : Bool := decide (n = t)

/-- A pair of distinct numbers can be separated by one test. -/
theorem numbers_separated : Determines isNumber (fun n => n) := by
  intro n m h
  have hm := congrFun h m
  simpa [isNumber] using hm

/-- No finite list of numbers covers all possible cases. -/
theorem numbers_infinite : ¬ FiniteRange (fun n : Nat => n) := by
  rintro ⟨xs, hx⟩
  have bound (ys : List Nat) (n : Nat) (hn : n ∈ ys) : n ≤ ys.sum := by
    induction ys with
    | nil => simp at hn
    | cons a ys ih =>
      rw [List.sum_cons]
      rcases List.mem_cons.mp hn with e | h
      · omega
      · have := ih h
        omega
  have := bound xs (xs.sum + 1) (hx (xs.sum + 1))
  omega

theorem numbers_refinable : AlwaysRefinable isNumber := by
  have hb : FiniteAnswers isNumber := by
    intro t
    refine ⟨[false, true], ?_⟩
    intro n
    cases isNumber n t <;> simp
  apply (always_iff_infinite_profiles isNumber hb).mpr
  exact fun h => numbers_infinite (finite_range_of_determines h numbers_separated)

/-- No fixed finite list distinguishes all cases, yet each case can
be identified by some affirmative answer. -/
theorem each_number_identifiable (n : Nat) :
    ∃ t, ∀ m, isNumber m t = true ↔ m = n :=
  ⟨n, fun m => by simp [isNumber]⟩

end EqualityTests

end R2D246.Universality
