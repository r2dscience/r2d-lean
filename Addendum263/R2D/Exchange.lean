import Std

/-!
# Six arrangements and a clock

Figures 3B and 5 of Addendum 263. Each tick independently selects one of
four equally weighted cross-pairs. A swap of equal marks still uses one tick.
The sample spaces below retain repeated outcomes. Thus counts divided by 4
or 16 are the respective one- or two-tick probabilities. The identities
use natural numbers and clear the denominators.
-/

namespace R2D.Geometry.Exchange

structure Pattern where
  a : Bool
  b : Bool
  c : Bool
  d : Bool
  deriving DecidableEq, Repr

def mark (b : Bool) : Nat := if b then 1 else 0

def leftCount (x : Pattern) : Nat := mark x.a + mark x.b

def filled (x : Pattern) : Nat := leftCount x + mark x.c + mark x.d

def p0011 : Pattern := ⟨false, false, true,  true⟩
def p0101 : Pattern := ⟨false, true,  false, true⟩
def p0110 : Pattern := ⟨false, true,  true,  false⟩
def p1001 : Pattern := ⟨true,  false, false, true⟩
def p1010 : Pattern := ⟨true,  false, true,  false⟩
def p1100 : Pattern := ⟨true,  true,  false, false⟩

def arrangements : List Pattern := [p0011, p0101, p0110, p1001, p1010, p1100]

/-- The fixed-total condition selects precisely this list from all four-bit rows. -/
theorem arrangements_complete (x : Pattern) :
    x ∈ arrangements ↔ filled x = 2 := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Each compatible pattern is counted once. -/
theorem six_arrangements :
    arrangements.Nodup ∧ arrangements.length = 6 := by decide

def hits (i : Nat) (xs : List Pattern) : Nat :=
  (xs.filter (fun x => leftCount x == i)).length

/-- Ordered by readings 0, 1 and 2 on the left. -/
def histogram (xs : List Pattern) : Nat × Nat × Nat :=
  (hits 0 xs, hits 1 xs, hits 2 xs)

theorem left_multiplicities :
    histogram arrangements = (1, 4, 1) := by decide

def snapshots : List Pattern := [p1010, p0011, p0110]

/-- The three different pictures agree at the enclosing boundary. -/
theorem three_snapshots :
    snapshots.Nodup ∧ snapshots.map filled = [2, 2, 2] ∧
    snapshots.map leftCount = [1, 0, 1] := by decide

abbrev Choice := Bool × Bool

/-- False selects the first position in a half, true the second. -/
def exchange (x : Pattern) : Choice → Pattern
  | (false, false) => ⟨x.c, x.b, x.a, x.d⟩
  | (false, true)  => ⟨x.d, x.b, x.c, x.a⟩
  | (true,  false) => ⟨x.a, x.c, x.b, x.d⟩
  | (true,  true)  => ⟨x.a, x.d, x.c, x.b⟩

def choices : List Choice :=
  [(false, true), (false, false), (true, true), (true, false)]

theorem four_choices (c : Choice) :
    choices.Nodup ∧ choices.length = 4 ∧ c ∈ choices := by
  rcases c with ⟨a, b⟩
  cases a <;> cases b <;> decide

/-- Conservation holds even for initial rows outside the illustrated class. -/
theorem exchange_preserves_total (x : Pattern) (q : Choice) :
    filled (exchange x q) = filled x := by
  rcases q with ⟨l, r⟩
  cases l <;> cases r <;> simp [exchange, filled, leftCount] <;> omega

/-- The fixed-total domain is closed under every permitted exchange. -/
theorem exchange_closed (x : Pattern) (q : Choice) (h : x ∈ arrangements) :
    exchange x q ∈ arrangements := by
  rw [arrangements_complete, exchange_preserves_total]
  exact (arrangements_complete x).mp h

/-- Generate a chronological record, including the initial picture. -/
def record (x : Pattern) : List Choice → List Pattern
  | [] => [x]
  | q :: qs => x :: record (exchange x q) qs

theorem record_preserves_total (x : Pattern) (qs : List Choice) :
    (record x qs).map filled = List.replicate (qs.length + 1) (filled x) := by
  induction qs generalizing x with
  | nil => rfl
  | cons q qs ih =>
    rw [record, List.map_cons, ih, exchange_preserves_total, List.length_cons]
    rfl

def exampleTicks : List Choice := [(false, true), (true, true), (false, false)]

/-- The first three readings of this legal four-picture record are Figure 3B. -/
theorem pictured_record :
    record p1010 exampleTicks = snapshots ++ [p1100] ∧
    (record p1010 exampleTicks).map leftCount = [1, 0, 1, 2] := by decide

def successors (x : Pattern) : List Pattern := choices.map (exchange x)

theorem four_selections_from_snapshot :
    successors p1010 = [p0011, p1010, p1010, p1100] := by decide

/-- Each row is the numerator of a transition law with denominator four. -/
def transitionRow : Nat → Nat × Nat × Nat
  | 0 => (0, 4, 0)
  | 1 => (1, 2, 1)
  | 2 => (0, 4, 0)
  | _ => (0, 0, 0)

/-- The histogram factors through the left reading on the entire class. -/
theorem transition_table (x : Pattern) :
    filled x = 2 → histogram (successors x) = transitionRow (leftCount x) := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- Strong lumpability for the left count under uniform selection.
Any two compatible present rows with the same reading give the same
conditional law, independent of which earlier records led to them. -/
theorem left_count_markov (x y : Pattern) (hx : filled x = 2) (hy : filled y = 2)
    (h : leftCount x = leftCount y) :
    histogram (successors x) = histogram (successors y) := by
  rw [transition_table x hx, transition_table y hy, h]

/-- Uniform weight on the six arrangements, followed by a uniform exchange,
gives the same reading weights. This checks all 24 start-and-choice pairs. -/
theorem stationary_weights :
    (arrangements.flatMap successors).length = arrangements.length * 4 ∧
    histogram (arrangements.flatMap successors) =
      (4 * hits 0 arrangements, 4 * hits 1 arrangements, 4 * hits 2 arrangements) := by
  decide

/-- At one exchange per second, half the choices give one again. -/
theorem one_tick_half (x : Pattern) :
    filled x = 2 → leftCount x = 1 →
    (successors x).length = 4 ∧
    2 * hits 1 (successors x) = (successors x).length := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- One ordered pair of intermediate and final patterns per choice history. -/
def twoTicks (x : Pattern) : List (Pattern × Pattern) :=
  (successors x).flatMap (fun y => (successors y).map (fun z => (y, z)))

def returns (x : Pattern) : Nat :=
  hits 1 ((twoTicks x).map Prod.snd)

def stays (x : Pattern) : Nat :=
  ((twoTicks x).filter (fun p => leftCount p.1 == 1 && leftCount p.2 == 1)).length

/-- At two exchanges per second, 12 of 16 histories end at one.
Only four stay at one across both ticks. -/
theorem two_ticks_return_and_stay (x : Pattern) :
    filled x = 2 → leftCount x = 1 →
    (twoTicks x).length = 16 ∧
    4 * returns x = 3 * (twoTicks x).length ∧
    4 * stays x = (twoTicks x).length := by
  rcases x with ⟨a, b, c, d⟩
  cases a <;> cases b <;> cases c <;> cases d <;> decide

/-- The stationary, one-tick conditional and two-tick conditional readings
are strictly ordered. Each comparison uses positive denominators. -/
theorem three_different_questions :
    hits 1 (successors p1010) * arrangements.length <
      hits 1 arrangements * (successors p1010).length ∧
    hits 1 arrangements * (twoTicks p1010).length <
      returns p1010 * arrangements.length := by decide

end R2D.Geometry.Exchange
