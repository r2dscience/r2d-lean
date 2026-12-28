/-
  R²D Addendum 233. Mathematics before occupancy.
  Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

namespace R2D.A233

variable {M O B X I : Type}

/-- An observation may be licensed by more than one enclosure. -/
def Determines (fits : M → O → Prop) (target : M → B) : Prop :=
  ∃ read : (o : O) → (∃ m, fits m o) → B,
    ∀ (m : M) (o : O) (h : fits m o), read o ⟨m,h⟩ = target m

/-- On supported records, overlap is the entire obstruction. No default
answer, probability law, or actual occurrence is required. -/
theorem overlap_criterion (fits : M → O → Prop) (target : M → B) :
    Determines fits target ↔
    ∀ m n o, fits m o → fits n o → target m = target n := by
  constructor
  · rintro ⟨read, ok⟩ m n o hm hn
    exact (ok m o hm).symm.trans (ok n o hn)
  · intro agree
    refine ⟨fun _ h => target (Classical.choose h), ?_⟩
    intro m o hm
    exact agree _ m o (Classical.choose_spec (show ∃ a, fits a o from ⟨m,hm⟩)) hm

/-- Additional data can preserve an old distinction, even when the new
experiment has a different observation space. -/
theorem refinement {Y : Type} {fits : M → O → Prop} {fine : M → Y → Prop}
    {target : M → B} (forget : Y → O)
    (project : ∀ m y, fine m y → fits m (forget y))
    (readable : Determines fits target) : Determines fine target := by
  apply (overlap_criterion fine target).mpr
  intro m n y hm hn
  exact (overlap_criterion fits target).mp readable m n (forget y)
    (project _ _ hm) (project _ _ hn)

/-- A later computation on an unchanged record cannot repair an overlap. -/
theorem postprocessing {Y : Type} {fits : M → O → Prop} {target : M → B}
    (f : O → Y) (lost : ¬ Determines fits target) :
    ¬ Determines (fun m y => ∃ o, fits m o ∧ f o = y) target := by
  intro h
  exact lost (refinement f (fun _ o ho => ⟨o, ho, rfl⟩) h)

/-- Each entry in the list is a native possibility. A catalogue without
duplication gives the ordinary finite fibre cardinality. -/
def fibre [DecidableEq I] (π : X → I) (xs : List X) (i : I) :=
  (xs.filter (fun x => π x == i)).length

theorem reindex [DecidableEq I] (π : X → I) (i : I) {xs ys : List X}
    (perm : xs.Perm ys) : fibre π xs i = fibre π ys i :=
  (perm.filter _).length_eq

theorem total_by_parts [DecidableEq I] (π : X → I) (i : I) (xs ys : List X) :
    fibre π (xs ++ ys) i = fibre π xs i + fibre π ys i := by
  simp [fibre]

theorem occurrence [DecidableEq I] (π : X → I) (i : I) (x : X) (history : List X) :
    fibre π (x :: history) i = fibre π history i + (if π x = i then 1 else 0) := by
  by_cases h : π x = i <;> simp [fibre, h]

/-- Two readings of a fixed catalogue, one empty and one with an occurrence. -/
theorem before_occupancy [DecidableEq I] (π : X → I) (xs : List X) (x : X)
    (hx : x ∈ xs) :
    0 < fibre π xs (π x) ∧ fibre π [] (π x) = 0 ∧ fibre π [x] (π x) = 1 := by
  refine ⟨List.length_pos_of_mem (a := x) ?_, rfl, ?_⟩
  · simp [hx]
  · simp [fibre]

/-- Replacement of a beginning by its continuation row is stable under
prefixing exactly to the extent that composite tests are already covered. -/
theorem prefix_stability {H Z : Type} (row : H → Z → B) (step : H → H)
    (prepend : Z → Z) (complete : ∀ h z, row (step h) z = row h (prepend z))
    {h k : H} (same : row h = row k) : row (step h) = row (step k) := by
  funext z
  rw [complete, complete, same]

theorem nested_replacement (E : Nat → X → X → Prop)
    (step : ∀ n x y, E n x y → E (n+1) x y)
    {i j : Nat} (ij : i ≤ j) {x y : X} (h : E i x y) : E j x y := by
  induction ij with
  | refl => exact h
  | step _ ih => exact step _ x y ih

/-- A signed net change needs two extra edits for every reversal. -/
theorem shortest_count (gains reversals net : Nat) (h : gains = net + reversals) :
    gains + reversals = net + 2 * reversals ∧
    (gains + reversals = net ↔ reversals = 0) := by omega

namespace Marks

def diff (a b : Bool) := xor a b

theorem relative {T : Type} (f : Bool → Bool → T) :
    (∀ a b, f (!a) (!b) = f a b) ↔ ∃ g : Bool → T, ∀ a b, f a b = g (diff a b) := by
  constructor
  · intro inv
    refine ⟨fun b => f false b, ?_⟩
    intro a b
    cases a <;> cases b
    · rfl
    · rfl
    · exact inv false true
    · exact inv false false
  · rintro ⟨g, h⟩ a b
    rw [h, h a b]
    cases a <;> cases b <;> rfl

theorem no_absolute_colour : ¬ ∃ g : Bool → Bool, ∀ a b, g (diff a b) = a := by
  rintro ⟨g,h⟩
  have e : false = true := (h false false).symm.trans (h true true)
  contradiction

def closes (i j k : Bool) : Prop :=
  ∃ a b c, diff a b = i ∧ diff b c = j ∧ diff c a = k

theorem closes_iff (i j k : Bool) : closes i j k ↔ xor (xor i j) k = false := by
  constructor
  · rintro ⟨a,b,c,rfl,rfl,rfl⟩
    cases a <;> cases b <;> cases c <;> rfl
  · intro h
    refine ⟨false,i,xor i j,?_,?_,?_⟩ <;>
      cases i <;> cases j <;> cases k <;> first | rfl | contradiction

theorem cancellation (i j k u v w : Bool) :
    closes (xor i u) (xor j v) (xor k w) ↔ xor (xor i j) k = xor (xor u v) w := by
  rw [closes_iff]
  revert i j k u v w
  decide

theorem whole_only :
    ¬ closes true false false ∧ ¬ closes false true false ∧ closes true true false := by
  simp only [closes_iff]
  decide

end Marks


/- Identical occupations, identical adjacent totals, opposite comparisons. -/
namespace Four

abbrev Site := Fin 4
abbrev Mark := Fin 3

def allows (odd : Bool) (i : Site) (t : Mark) : Bool :=
  (t == 0) || ((i.val % 2 == 1) == odd)

def weight (odd : Bool) (i : Site) : Nat :=
  ([0,1,2].filter (allows odd i)).length

def pair (b : Bool) (i : Site) := weight b i + weight b (i+1)
def triple (b : Bool) (i : Site) := pair b i + weight b (i+2)
def rising (b : Bool) : Bool := decide (weight b 0 < weight b 1)
def total (b : Bool) := pair b 0 + pair b 2

theorem shared : ∀ b i, allows b i 0 = true := by decide
theorem pair_counts : ∀ b i, pair b i = 4 := by decide
theorem totals : ∀ b, total b = 8 := by decide
theorem direction : ∀ b, rising b = b := by decide
theorem triple_counts : triple false 0 = 7 ∧ triple true 0 = 5 := by decide

abbrev History := List (Site × Mark)
def compatible (b : Bool) (h : History) :=
  ∀ entry ∈ h, allows b entry.1 entry.2 = true

def record (b : Bool) (o : History × (Site → Nat)) : Prop :=
  compatible b o.1 ∧ o.2 = pair b

theorem arbitrary_history (b : Bool) (path : List Site) :
    record b (path.map (fun i => (i,0)), fun _ => 4) := by
  constructor
  · intro e he
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp he
    exact shared b i
  · exact funext fun i => (pair_counts b i).symm

theorem cannot_infer : ¬ Determines record rising := by
  intro h
  have e := (overlap_criterion record rising).mp h false true _
    (arbitrary_history false [0,1,2,3]) (arbitrary_history true [0,1,2,3])
  rw [direction, direction] at e
  contradiction

theorem triple_recovers : Determines (fun b t => t = triple b 0) rising := by
  apply (overlap_criterion _ _).mpr
  intro b c t hb hc
  have he := hb.symm.trans hc
  cases b <;> cases c <;> first | rfl | contradiction

theorem recovered_weight : ∀ b i, total b - triple b i = weight b (i+3) := by decide

/-- The full family of nonnegative four-place solutions. -/
theorem family (a b c d : Nat) :
    a + b = 4 ∧ b + c = 4 ∧ c + d = 4 ∧ d + a = 4 ↔
    a ≤ 4 ∧ b = 4 - a ∧ c = a ∧ d = b := by omega

end Four

namespace Balanced

def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (words n).map (false :: ·) ++ (words n).map (true :: ·)

def balanced := (words 6).filter (fun w => w.count true == 3)

def unlike (w : List Bool) : Bool :=
  w[4]? != w[5]?

/-- Each unused bit still counts. At most five choices are needed. -/
def finish : Nat → Nat → List Bool → List Bool
  | 0, c, _ => List.replicate c false
  | q+1, 0, _ => List.replicate (q+1) true
  | _+1, _+1, [] => []
  | q+1, c+1, b::bs =>
    if b then true :: finish q (c+1) bs else false :: finish (q+1) c bs

def branches := (words 5).map (finish 3 3)

set_option maxRecDepth 8192
set_option maxHeartbeats 1000000

theorem same_support :
    (branches.all (fun w => balanced.contains w) = true) ∧
    (balanced.all (fun w => branches.contains w) = true) := by decide

theorem opposite_majorities :
    balanced.length = 20 ∧ (balanced.filter unlike).length = 12 ∧
    branches.length = 32 ∧ (branches.filter unlike).length = 12 := by decide

end Balanced

end R2D.A233
