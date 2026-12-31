import R2D.Multiplicity

/-!
# Possibilities, registrations and recovery

The input of a detector map is an admissible joint realization. A spot is
one value of that map. We make no assumption that a classical path exists.
The general recovery test compares any proposed distinction on this domain.
The signed interference model below uses common integer units.
-/

namespace R2D.Geometry.Observation

open R2D.Geometry.Exchange

/-- Counting registered visits is different from enumerating compatible assignments.
Append one realization and update precisely the indicated detector class. -/
theorem one_more_event [DecidableEq D] (read : A → D) (log : List A) (x : A) (d : D) :
    ((log ++ [x]).map read).countP (fun r => decide (r = d)) =
      (log.map read).countP (fun r => decide (r = d)) + if read x = d then 1 else 0 := by
  simp [List.countP_append, List.countP_cons]

/-- A repeated registration can be counted arbitrarily often using one realization. -/
theorem repeat_registration [DecidableEq D] (read : A → D) (x : A) (n : Nat) :
    ((List.replicate n x).map read).countP (fun d => decide (d = read x)) = n := by
  simp [List.countP_replicate]

/-- Readability at a fixed boundary is a factorization condition. -/
def Recovers (read : A → D) (u : A → U) : Prop :=
  ∃ g : D → U, ∀ x, g (read x) = u x

theorem recovered_eq {read : A → D} {u : A → U} (h : Recovers read u)
    {x y : A} (e : read x = read y) : u x = u y := by
  obtain ⟨g, hg⟩ := h
  rw [← hg x, ← hg y, e]

theorem unresolved {read : A → D} {u : A → U} {x y : A}
    (same : read x = read y) (apart : u x ≠ u y) : ¬Recovers read u :=
  fun h => apart (recovered_eq h same)

/-- The same ambiguity survives any further processing of the stored reading. -/
theorem processing_cannot_recover {read : A → D} {u : A → U}
    (h : ¬Recovers read u) (post : D → E) : ¬Recovers (post ∘ read) u := by
  rintro ⟨g,hg⟩
  exact h ⟨g ∘ post, hg⟩

/-- Repeating one unresolved read, however often, supplies no new distinction.
Independent or differently resolved observations have no such restriction here. -/
theorem repeated_identical_records {read : A → D} {u : A → U}
    (h : ¬Recovers read u) (n : Nat) :
    ¬Recovers (fun a => List.replicate n (read a)) u :=
  processing_cannot_recover h (fun d => List.replicate n d)

/-- The first and second snapshots both read two, but disagree on the left. -/
theorem incomplete_total : ¬Recovers filled leftCount :=
  unresolved (x := p1010) (y := p0011) (by decide) (by decide)

/-- Even the same pair of observed endpoints can enclose different exchanges. -/
def windows : Bool → List Pattern
  | false => record p1010 [(false, false), (false, false)]
  | true  => record p1010 [(false, true), (false, true)]

def endpoints (h : Bool) := ((windows h).head?, (windows h).getLast?)
def middle (h : Bool) := (windows h)[1]?

theorem same_ends_different_middle :
    windows false = [p1010,p1010,p1010] ∧ windows true = [p1010,p0011,p1010] ∧
    ¬Recovers endpoints middle := by
  exact ⟨by decide, by decide, unresolved (x := false) (y := true) (by decide) (by decide)⟩

/-- B is the phase-independent sum of squares, c the signed interference term.
The supplemental real analysis identifies the half-turn with c ↦ -c. -/
def intensity (B c : Int) := B + c

theorem half_turn_balance (B c : Int) :
    intensity B c + intensity B (-c) = 2 * B ∧
    intensity B c - intensity B (-c) = 2 * c := by
  unfold intensity; omega

theorem half_turn_changes_iff (B c : Int) :
    intensity B c ≠ intensity B (-c) ↔ c ≠ 0 := by
  unfold intensity; omega

theorem reinforcement_reversed {B c : Int} (h : 0 < c) :
    intensity B (-c) < B ∧ B < intensity B c := by
  unfold intensity; omega

/-- The two admissible profiles share an outcome. Even a positive observation
there cannot identify the profile. More observations may distinguish their laws. -/
def weight (phase spot : Bool) : Nat := if phase == spot then 3 else 1

abbrev Registration := {p : Bool × Bool // 0 < weight p.1 p.2}

theorem one_spot_does_not_identify_profile :
    (∀ p, weight p false + weight p true = 4) ∧
    weight true true ≠ weight false true ∧
    ¬Recovers (fun r : Registration => r.val.2) (fun r => r.val.1) := by
  refine ⟨?_, by decide, ?_⟩
  · intro p; cases p <;> decide
  · exact unresolved (x := ⟨(false,true),by decide⟩)
      (y := ⟨(true,true),by decide⟩) rfl (by decide)

end R2D.Geometry.Observation
