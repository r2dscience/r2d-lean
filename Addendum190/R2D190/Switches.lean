import Std

/-!
# The switch triples in Addendum 190

A mark names the two switches that are on. The three places are ordered.
We count every compatible triple once, with no quotient by permutations.
All contrasts below are doubled so that the computations use integers.
-/

namespace R2D190.Switches

inductive Mark where
  | p12 | p13 | p14 | p23 | p24 | p34
  deriving DecidableEq, Repr

structure Triple where
  a : Mark
  b : Mark
  c : Mark
  deriving DecidableEq, Repr

def marks : List Mark := [.p12, .p13, .p14, .p23, .p24, .p34]

def triples : List Triple :=
  marks.flatMap fun a => marks.flatMap fun b => marks.map fun c => ⟨a, b, c⟩

theorem all_marks (m : Mark) : m ∈ marks := by
  cases m <;> decide

theorem all_triples (t : Triple) : t ∈ triples := by
  exact List.mem_flatMap.mpr ⟨t.a, all_marks _, List.mem_flatMap.mpr
    ⟨t.b, all_marks _, List.mem_map.mpr ⟨t.c, all_marks _, rfl⟩⟩⟩

theorem total_triples : triples.length = 216 := by decide +kernel

theorem no_duplicates : triples.Nodup := by
  have unique : List.Pairwise (· ≠ ·) marks := by decide
  unfold triples List.Nodup
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_flatMap.mpr
    constructor
    · intro b _
      apply List.pairwise_map.mpr
      apply unique.imp
      intro _ _ ne eq
      exact ne (congrArg Triple.c eq)
    · apply unique.imp
      intro _ _ ne _ hx _ hy
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
      obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
      exact fun eq => ne (congrArg Triple.b eq)
  · apply unique.imp
    intro _ _ ne _ hx _ hy
    obtain ⟨_, _, hx⟩ := List.mem_flatMap.mp hx
    obtain ⟨_, _, hy⟩ := List.mem_flatMap.mp hy
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact fun eq => ne (congrArg Triple.a eq)

abbrev Tally := Nat × Nat × Nat × Nat

def bits : Mark → Tally
  | .p12 => (1, 1, 0, 0)
  | .p13 => (1, 0, 1, 0)
  | .p14 => (1, 0, 0, 1)
  | .p23 => (0, 1, 1, 0)
  | .p24 => (0, 1, 0, 1)
  | .p34 => (0, 0, 1, 1)

def tally (t : Triple) : Tally :=
  let (a, b, c, d) := bits t.a
  let (e, f, g, h) := bits t.b
  let (i, j, k, l) := bits t.c
  (a + e + i, b + f + j, c + g + k, d + h + l)

/-- Each switch must have been on at least once and off at least once. -/
def admitted (t : Triple) : Bool :=
  let (a, b, c, d) := tally t
  [a, b, c, d].all fun n => n == 1 || n == 2

def permitted : List Triple := triples.filter admitted

/-- The two switches of the direction occurred twice and the others once. -/
def inDirection (m : Mark) (t : Triple) : Bool :=
  let (a, b, c, d) := bits m
  decide (tally t = (a + 1, b + 1, c + 1, d + 1))

def family (m : Mark) : List Triple := permitted.filter (inDirection m)

set_option maxRecDepth 4096
set_option maxHeartbeats 2000000

theorem permitted_count : permitted.length = 90 := by decide +kernel

theorem unique_direction :
    permitted.all (fun t => (marks.filter (fun m => inDirection m t)).length == 1) = true := by
  decide +kernel

theorem count_each_direction (m : Mark) : (family m).length = 15 := by
  cases m <;> decide +kernel

/-- Flip every switch at each place, retaining the order of the places. -/
def opposite : Mark → Mark
  | .p12 => .p34
  | .p13 => .p24
  | .p14 => .p23
  | .p23 => .p14
  | .p24 => .p13
  | .p34 => .p12

def flip (t : Triple) : Triple := ⟨opposite t.a, opposite t.b, opposite t.c⟩

theorem opposite_twice (m : Mark) : opposite (opposite m) = m := by
  cases m <;> rfl

theorem flip_twice (t : Triple) : flip (flip t) = t := by
  simp only [flip, opposite_twice]

def markValue : Mark → Int
  | .p12 => 1
  | .p34 => -1
  | _ => 0

abbrev Profile := Int × Int × Int

/-- Twice the difference between each mark and the mean of its two peers. -/
def contrast (t : Triple) : Profile :=
  let a := markValue t.a
  let b := markValue t.b
  let c := markValue t.c
  (2*a - b - c, 2*b - a - c, 2*c - a - b)

def times (s : Int) (v : Profile) : Profile :=
  (s * v.1, s * v.2.1, s * v.2.2)

theorem example_triple : contrast ⟨.p12, .p13, .p24⟩ = (2, -1, -1) := by decide

theorem flip_direction (m : Mark) :
    (family m).all (fun t => inDirection (opposite m) (flip t)) = true := by
  cases m <;> decide +kernel

theorem flip_contrast :
    triples.all (fun t => decide (contrast (flip t) = times (-1) (contrast t))) = true := by
  decide +kernel

/-- Count the three distinct placements of the exceptional entry in s times 2X. -/
def placements (f : Triple → Profile) (m : Mark) (s : Int) : Nat × Nat × Nat :=
  let hits := fun v : Profile => ((family m).filter fun t => decide (f t = v)).length
  (hits (2*s, -s, -s), hits (-s, 2*s, -s), hits (-s, -s, 2*s))

/-- The 15 triples for 12 give twelve permutations of X and three of −2X. -/
theorem raw_12 :
    placements contrast .p12 1 = (4, 4, 4) ∧
    placements contrast .p12 (-2) = (1, 1, 1) := by decide +kernel

/-- Complementing gives twelve permutations of −X and three of 2X. -/
theorem raw_34 :
    placements contrast .p34 (-1) = (4, 4, 4) ∧
    placements contrast .p34 2 = (1, 1, 1) := by decide +kernel

def peak (v : Profile) : Int :=
  Int.ofNat (max v.1.natAbs (max v.2.1.natAbs v.2.2.natAbs))

/-- Twice the normalized contrast. Only the two families below use this map. -/
def normalized (t : Triple) : Profile :=
  let v := contrast t
  let d := peak v
  (2*v.1 / d, 2*v.2.1 / d, 2*v.2.2 / d)

/-- The divisor is positive and every integer division is exact on all 30 triples. -/
theorem normalization_exact :
    (family .p12 ++ family .p34).all (fun t =>
      let d := peak (contrast t)
      decide (0 < d ∧ times d (normalized t) = times 2 (contrast t))) = true := by
  decide +kernel

theorem normalized_12 :
    placements normalized .p12 1 = (4, 4, 4) ∧
    placements normalized .p12 (-1) = (1, 1, 1) := by decide +kernel

theorem normalized_34 :
    placements normalized .p34 (-1) = (4, 4, 4) ∧
    placements normalized .p34 1 = (1, 1, 1) := by decide +kernel

end R2D190.Switches
