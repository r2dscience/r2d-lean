import Std
import Std.Tactic

/-! # R²D Addendum 193: Experience is retained closure
All maps are defined on an enclosing comparison domain first.
The models count distinctions; no probability, information, or phenomenal
experience is assumed as a mathematical primitive.
-/

namespace R2D193

universe u v w

/-- A finite episode: the challenge is followed by a matched release/read
boundary and by one further closure. Phases and landscapes are deliberately
different comparison types. The chosen protocol, including the matching of
the release condition, is a physical hypothesis, not a theorem of this record. -/
structure Episode (Landscape : Type u) (Phase : Type v) where
  before : Landscape
  challenged : Landscape
  released : Landscape
  next : Landscape
  phaseBefore : Phase
  phaseRelease : Phase
  phaseNext : Phase

def Closes (e : Episode L P) : Prop :=
  e.phaseRelease = e.phaseBefore ∧ e.phaseNext = e.phaseBefore

def RetainsEffect (e : Episode L P) : Prop :=
  e.challenged ≠ e.before ∧ e.released = e.challenged ∧ e.next = e.released

def RetainedClosure (e : Episode L P) : Prop :=
  Closes e ∧ RetainsEffect e

def ReadsChange (e : Episode L P) (read : L → R) : Prop :=
  read e.released ≠ read e.before

theorem retained_landscape_changes {e : Episode L P} (h : RetainedClosure e) :
    e.released ≠ e.before := by
  rw [h.2.2.1]
  exact h.2.1

theorem retained_landscape_persists {e : Episode L P} (h : RetainedClosure e) :
    e.next = e.challenged := h.2.2.2.trans h.2.2.1

theorem retained_next_changes {e : Episode L P} (h : RetainedClosure e) :
    e.next ≠ e.before := by
  rw [retained_landscape_persists h]
  exact h.2.1

theorem closing_phase_equal {e : Episode L P} (h : RetainedClosure e) :
    e.phaseRelease = e.phaseNext := h.1.1.trans h.1.2.symm

theorem return_without_retention {e : Episode L P}
    (h : e.released = e.before) : ¬ RetainedClosure e := by
  intro hr
  exact retained_landscape_changes hr h

theorem transient_not_retained {e : Episode L P} (h : e.next = e.before) :
    ¬ RetainedClosure e := by
  intro hr
  exact retained_next_changes hr h

theorem read_change_implies_landscape_change {e : Episode L P} {read : L → R}
    (h : ReadsChange e read) : e.released ≠ e.before := by
  intro eq
  exact h (congrArg read eq)

theorem faithful_read_detects {e : Episode L P} {read : L → R}
    (h : RetainedClosure e) (faithful : ∀ x y, read x = read y → x = y) :
    ReadsChange e read := by
  intro eq
  exact retained_landscape_changes h (faithful _ _ eq)

theorem constant_read_does_not_detect (e : Episode L P) (r : R) :
    ¬ ReadsChange e (fun _ => r) := by
  intro h
  exact h rfl

theorem retained_read_persists {e : Episode L P} (h : RetainedClosure e)
    (read : L → R) : read e.next = read e.released :=
  congrArg read h.2.2.2

/-- Recovery of an already-defined target, not reconstruction of an absent
primitive. A factorization is existence, not an efficient algorithm. -/
def Recoverable (r : E → R) (target : E → T) : Prop :=
  ∃ f : R → T, ∀ e, f (r e) = target e

theorem recovery_iff {E R T : Type} [Nonempty T] (r : E → R) (target : E → T) :
    Recoverable r target ↔ ∀ a b, r a = r b → target a = target b := by
  classical
  constructor
  · rintro ⟨f, hf⟩ a b h
    rw [← hf a, ← hf b, h]
  · intro h
    let f : R → T := fun z =>
      if hpre : ∃ e, r e = z then target (Classical.choose hpre)
      else Classical.choice inferInstance
    refine ⟨f, ?_⟩
    intro e
    have hex : ∃ a, r a = r e := ⟨e, rfl⟩
    simp only [f, dif_pos hex]
    exact h _ _ (Classical.choose_spec hex)

theorem collision_blocks_recovery {r : E → R} {target : E → T} (a b : E)
    (same : r a = r b) (different : target a ≠ target b) :
    ¬ Recoverable r target := by
  rintro ⟨f, hf⟩
  exact different ((hf a).symm.trans ((congrArg f same).trans (hf b)))

theorem postprocess_collision {r : E → R} {a b : E} (same : r a = r b)
    (f : R → T) : f (r a) = f (r b) := congrArg f same

/-- Introspection factors through the landscape; it can lose retained
distinctions, but cannot recover source distinctions the landscape lacks. -/
theorem read_recovery_implies_retained_recovery {ret : E → L} {read : L → R}
    {target : E → T} (h : Recoverable (read ∘ ret) target) :
    Recoverable ret target := by
  obtain ⟨f, hf⟩ := h
  exact ⟨f ∘ read, hf⟩

theorem retained_and_read_recovery_compose {ret : E → L} {read : L → R}
    {target : E → T}
    (h₁ : Recoverable ret target) (h₂ : Recoverable (read ∘ ret) ret) :
    Recoverable (read ∘ ret) target := by
  obtain ⟨f, hf⟩ := h₁
  obtain ⟨g, hg⟩ := h₂
  refine ⟨f ∘ g, fun e => ?_⟩
  change f (g ((read ∘ ret) e)) = target e
  rw [hg e, hf e]

def repeatRead (update : R → R) : Nat → R → R
  | 0, x => x
  | n+1, x => update (repeatRead update n x)

theorem repeated_read_cannot_refine {ret : E → L} {a b : E}
    (same : ret a = ret b) (read : L → R) (update : R → R) (n : Nat) :
    repeatRead update n (read (ret a)) = repeatRead update n (read (ret b)) := by
  rw [same]

/-- Counts of alternative occurrences in a previously specified native list.
When used as a count of distinct alternatives, the list is assumed duplicate-free.
The inequalities also hold for lists of indexed alternatives with repeated labels. -/
def count [DecidableEq R] (xs : List E) (r : E → R) (z : R) : Nat :=
  (xs.filter fun e => r e == z).length

theorem count_cons [DecidableEq R] (a : E) (xs : List E) (r : E → R) (z : R) :
    count (a :: xs) r z = (if r a = z then 1 else 0) + count xs r z := by
  by_cases h : r a = z <;> simp [count, h, Nat.add_comm]

theorem count_append [DecidableEq R] (xs ys : List E) (r : E → R) (z : R) :
    count (xs ++ ys) r z = count xs r z + count ys r z := by
  simp [count, List.filter_append]

/-- Every retained-effect fiber is contained in the corresponding read fiber. -/
theorem fiber_count_monotone [DecidableEq L] [DecidableEq R]
    (xs : List E) (ret : E → L) (read : L → R) (l : L) :
    count xs ret l ≤ count xs (read ∘ ret) (read l) := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    rw [count_cons, count_cons]
    by_cases h : ret x = l
    · simp [h, Function.comp, ih]
    · simp only [h, if_false, Nat.zero_add]
      omega

/-- Exact equality of the two fiber counts holds precisely when the read
has merged no different retained effect into this class. -/
theorem fiber_count_eq_iff [DecidableEq L] [DecidableEq R]
    (xs : List E) (ret : E → L) (read : L → R) (l : L) :
    count xs ret l = count xs (read ∘ ret) (read l) ↔
      ∀ e ∈ xs, read (ret e) = read l → ret e = l := by
  induction xs with
  | nil => simp [count]
  | cons a xs ih =>
    rw [count_cons, count_cons]
    have hle := fiber_count_monotone xs ret read l
    by_cases h : ret a = l
    · have hr : (read ∘ ret) a = read l := congrArg read h
      simp [h, hr, ih, List.mem_cons]
    · by_cases hr : read (ret a) = read l
      · have hr' : (read ∘ ret) a = read l := hr
        simp only [h, hr', if_false, if_true, Nat.zero_add] 
        constructor
        · intro heq
          omega
        · intro hall
          exact False.elim (h (hall a (by simp) hr))
      · have hr' : (read ∘ ret) a ≠ read l := hr
        simp only [h, hr', if_false, Nat.zero_add]
        rw [ih]
        constructor
        · intro hall e he hrEq
          rcases List.mem_cons.mp he with rfl | he'
          · exact False.elim (hr hrEq)
          · exact hall e he' hrEq
        · intro hall e he hrEq
          exact hall e (List.mem_cons_of_mem a he) hrEq

theorem fiber_count_strict_iff [DecidableEq L] [DecidableEq R]
    (xs : List E) (ret : E → L) (read : L → R) (l : L) :
    count xs ret l < count xs (read ∘ ret) (read l) ↔
      ∃ e ∈ xs, read (ret e) = read l ∧ ret e ≠ l := by
  classical
  have hle := fiber_count_monotone xs ret read l
  constructor
  · intro h
    by_cases hex : ∃ e ∈ xs, read (ret e) = read l ∧ ret e ≠ l
    · exact hex
    · have heq := (fiber_count_eq_iff xs ret read l).2 (by
        intro e hm hr
        by_cases eq : ret e = l
        · exact eq
        · exact False.elim (hex ⟨e,hm,hr,eq⟩))
      omega
  · rintro ⟨e,hm,hr,hn⟩
    by_cases hlt : count xs ret l < count xs (read ∘ ret) (read l)
    · exact hlt
    · have heq : count xs ret l = count xs (read ∘ ret) (read l) := by omega
      exact False.elim (hn ((fiber_count_eq_iff xs ret read l).1 heq e hm hr))

/-- An exact split of any native finite list by an enclosing binary comparison. -/
theorem binary_count_partition (xs : List E) (r : E → Bool) :
    count xs r false + count xs r true = xs.length := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    rw [count_cons, count_cons]
    cases hx : r x <;> simp [hx] <;> omega

/-- A second comparison refines a read fiber into two mutually exclusive classes. -/
theorem fiber_split [DecidableEq R] (xs : List E) (read : E → R) (z : R)
    (extra : E → Bool) :
    count xs (fun e => (read e, extra e)) (z, false) +
    count xs (fun e => (read e, extra e)) (z, true) = count xs read z := by
  induction xs with
  | nil => simp [count]
  | cons x xs ih =>
    rw [count_cons, count_cons, count_cons]
    by_cases h : read x = z <;> cases hx : extra x <;>
      simp [h, hx] <;> omega

/-- A merged fiber contains at least two indexed alternatives even when their
retained effects were distinct. -/
theorem two_alternatives_merged [DecidableEq R] (a b : E) (xs : List E)
    (ret : E → L) (read : L → R) (same : read (ret a) = read (ret b)) :
    2 ≤ count (a :: b :: xs) (read ∘ ret) (read (ret a)) := by
  rw [count_cons, count_cons]
  simp [Function.comp, same]
  omega

/-- Goal-compatible continuation, a specified enclosing relation. -/
def CommonAction (read : E → R) (compatible : E → A → Prop) : Prop :=
  ∃ select : R → A, ∀ e, compatible e (select (read e))

theorem opposite_actions_block {read : E → R} {compatible : E → A → Prop}
    (a b : E) (same : read a = read b)
    (disjoint : ∀ x, ¬ (compatible a x ∧ compatible b x)) :
    ¬ CommonAction read compatible := by
  rintro ⟨select, hs⟩
  exact disjoint (select (read a)) ⟨hs a, same ▸ hs b⟩

theorem common_action_depends_only_on_retained {ret : E → L} {read : L → R}
    {compatible : E → A → Prop}
    (h : CommonAction (read ∘ ret) compatible) : CommonAction ret compatible := by
  obtain ⟨s, hs⟩ := h
  exact ⟨s ∘ read, hs⟩

/-! ## Explicit finite count model
A domain has four indexed alternatives. Three carry one label and one the
opposite label after a specified challenge. The two coordinates below count
their labels. Each indexed alternative is a native realization, not a stored
record or probability. -/

structure Profile where
  left : Nat
  right : Nat
deriving DecidableEq, Repr

def profile (labels : List Bool) : Profile :=
  ⟨count labels id false, count labels id true⟩

def total (p : Profile) : Nat := p.left + p.right

def bias (p : Profile) : Int := (p.left : Int) - (p.right : Int)

def baseline : Profile := profile [false, false, true, true]

def retained (sign : Bool) : Profile :=
  if sign then profile [false, true, true, true]
  else profile [false, false, false, true]

def episode (sign : Bool) : Episode Profile Unit :=
  ⟨baseline, retained sign, retained sign, retained sign, (), (), ()⟩

def transient (sign : Bool) : Episode Profile Unit :=
  ⟨baseline, retained sign, baseline, baseline, (), (), ()⟩

theorem profile_total (xs : List Bool) : total (profile xs) = xs.length := by
  exact binary_count_partition xs id

theorem baseline_counts : baseline = ⟨2, 2⟩ := by decide

theorem retained_counts (sign : Bool) :
    retained sign = if sign then ⟨1, 3⟩ else ⟨3, 1⟩ := by
  cases sign <;> decide

theorem retained_changes (sign : Bool) : retained sign ≠ baseline := by
  cases sign <;> decide

theorem retained_episode (sign : Bool) : RetainedClosure (episode sign) := by
  exact ⟨⟨rfl, rfl⟩, retained_changes sign, rfl, rfl⟩

theorem transient_closes_but_not_retained (sign : Bool) :
    Closes (transient sign) ∧ ¬ RetainedClosure (transient sign) :=
  ⟨⟨rfl,rfl⟩, return_without_retention rfl⟩

theorem same_total_all (sign : Bool) :
    total (retained sign) = total baseline := by cases sign <;> decide

theorem retained_undetected_by_total (sign : Bool) :
    RetainedClosure (episode sign) ∧ ¬ ReadsChange (episode sign) total := by
  exact ⟨retained_episode sign, fun h => h (same_total_all sign)⟩

theorem retained_detected_by_bias (sign : Bool) :
    ReadsChange (episode sign) bias := by unfold ReadsChange; cases sign <;> decide

theorem bias_reversal : bias (retained false) = - bias (retained true) := by decide

theorem bias_nonzero (sign : Bool) : bias (retained sign) ≠ 0 := by
  cases sign <;> decide

/-- The native positive domains are 3:1 or 1:3, but the retained landscape
does not record the second enclosing distinction. -/
abbrev Enclosure := Bool × Bool

def ret (e : Enclosure) : Profile := retained e.1

def enclosures : List Enclosure :=
  [(false,false), (false,true), (true,false), (true,true)]

def localCompatible (e : Enclosure) (a : Bool) : Prop := a = e.1

def enclosingCompatible (e : Enclosure) (a : Bool) : Prop := a = e.2

theorem enclosures_nodup : enclosures.Nodup := by decide

theorem enclosures_count : enclosures.length = 4 := by decide

theorem exact_retained_counts (sign : Bool) :
    count enclosures ret (retained sign) = 2 := by cases sign <;> decide

theorem exact_total_read_count : count enclosures (total ∘ ret) 4 = 4 := by decide

theorem exact_bias_read_count (sign : Bool) :
    count enclosures (bias ∘ ret) (bias (retained sign)) = 2 := by cases sign <;> decide

theorem retained_same_source_ambiguity (sign : Bool) :
    ret (sign, false) = ret (sign, true) ∧ (sign, false) ≠ (sign, true) := by
  cases sign <;> decide

theorem full_landscape_not_full_source : ¬ Recoverable ret (id : Enclosure → Enclosure) := by
  apply collision_blocks_recovery (false,false) (false,true) rfl
  decide

theorem two_equal_totals_different_landscapes :
    (total ∘ ret) (false,false) = (total ∘ ret) (true,false) ∧
      ret (false,false) ≠ ret (true,false) := by decide

theorem total_cannot_recover_retention : ¬ Recoverable (total ∘ ret) ret := by
  apply collision_blocks_recovery (false,false) (true,false)
  · decide
  · decide

theorem bias_recovers_retention : Recoverable (bias ∘ ret) ret := by
  refine ⟨fun n => if n = 2 then retained false else retained true, ?_⟩
  rintro ⟨s, t⟩
  cases s <;> cases t <;> rfl

theorem complete_retention_can_guide_local : CommonAction ret localCompatible := by
  refine ⟨fun p => p.left == 1, ?_⟩
  rintro ⟨s,t⟩
  cases s <;> cases t <;> unfold localCompatible <;> decide

theorem coarse_read_cannot_guide_local : ¬ CommonAction (total ∘ ret) localCompatible := by
  apply opposite_actions_block (false,false) (true,false)
  · decide
  · intro x h
    have h₁ : x = false := h.1
    have h₂ : x = true := h.2
    simp [h₁] at h₂

theorem bias_read_can_guide_local : CommonAction (bias ∘ ret) localCompatible := by
  refine ⟨fun n => n == -2, ?_⟩
  rintro ⟨s,t⟩
  cases s <;> cases t <;> unfold localCompatible <;> decide

theorem complete_retention_cannot_guide_enclosing :
    ¬ CommonAction ret enclosingCompatible := by
  apply opposite_actions_block (false,false) (false,true) rfl
  intro x h
  have h₁ : x = false := h.1
  have h₂ : x = true := h.2
  simp [h₁] at h₂

theorem introspection_cannot_guide_enclosing (read : Profile → R) :
    ¬ CommonAction (read ∘ ret) enclosingCompatible := by
  intro h
  exact complete_retention_cannot_guide_enclosing (common_action_depends_only_on_retained h)

theorem extra_comparison_recovers_source :
    Recoverable (fun e : Enclosure => (bias (ret e), e.2)) (id : Enclosure → Enclosure) := by
  refine ⟨fun z => (z.1 == -2, z.2), ?_⟩
  rintro ⟨s,t⟩
  cases s <;> cases t <;> decide

theorem challenge_detectable_without_retention (sign : Bool) :
    bias (transient sign).challenged ≠ bias (transient sign).before ∧
      ¬ RetainedClosure (transient sign) := by
  refine ⟨?_, (transient_closes_but_not_retained sign).2⟩
  cases sign <;> decide

theorem any_read_of_retained_pair (sign : Bool) (read : Profile → R) :
    read (ret (sign,false)) = read (ret (sign,true)) := rfl

theorem extra_comparison_singleton (s t : Bool) :
    count enclosures (fun e => (bias (ret e), e.2)) (bias (retained s), t) = 1 := by
  cases s <;> cases t <;> decide

theorem full_read_ambiguity_not_local_failure (sign : Bool) :
    (∀ read : Profile → Int, read (ret (sign,false)) = read (ret (sign,true))) ∧
      (∃ a : Bool, localCompatible (sign,false) a ∧ localCompatible (sign,true) a) ∧
      (∀ a : Bool, ¬ (enclosingCompatible (sign,false) a ∧
        enclosingCompatible (sign,true) a)) := by
  refine ⟨fun read => rfl, ⟨sign, rfl, rfl⟩, ?_⟩
  intro a h
  have h₁ : a = false := h.1
  have h₂ : a = true := h.2
  simp [h₁] at h₂

end R2D193
