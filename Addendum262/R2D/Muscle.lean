import R2D.Trace

/-! Figure 262.1 gives two labels at each of two observational boundaries.
A sample records the condition of the muscle and the binding state of one
myosin head. The diagram lists alternatives and assigns no frequencies. -/
namespace R2D.Addendum262

inductive Muscle where
  | relaxed
  | contracted
  deriving DecidableEq

inductive Head where
  | detached
  | actinBound
  deriving DecidableEq

structure Sample where
  muscle : Muscle
  head : Head
  deriving DecidableEq

open Muscle Head

def conditions : List Muscle := [relaxed, contracted]

def panel (m : Muscle) : List Sample := [⟨m, detached⟩, ⟨m, actinBound⟩]

theorem two_muscle_states :
    conditions.length = 2 ∧ ∀ m, conditions.count m = 1 := by
  refine ⟨rfl, ?_⟩
  intro m
  cases m <;> decide

/-- The panel lists exactly two head states, each once, under condition m. -/
theorem two_head_states_in_each (m : Muscle) :
    (panel m).length = 2 ∧
    (∀ s ∈ panel m, s.muscle = m) ∧
    (∀ h, ((panel m).map Sample.head).count h = 1) := by
  refine ⟨rfl, by simp [panel], ?_⟩
  intro h
  cases h <;> rfl

/-- The four *displayed* pairs in Figure 262.1. The same head may appear
at several times in a record. Each possible pair occurs just once here. -/
def figure : List Sample := conditions.flatMap panel

/-- The finite fiber count used in Addendum 261. The input list is a
one-time enumeration of alternatives, as checked below for this diagram. -/
def W {X I : Type} [DecidableEq I] (xs : List X) (π : X → I) (i : I) : Nat :=
  xs.countP (fun x => π x == i)

theorem figure_once (s : Sample) : figure.count s = 1 := by
  rcases s with ⟨m,h⟩
  cases m <;> cases h <;> decide

/-- Count the muscle alternatives in one comparison, then count the
displayed head alternatives under a fixed muscle label. -/
theorem two_within_two (m : Muscle) :
    W conditions (fun _ => ()) () = 2 ∧
    figure.filter (fun s => s.muscle == m) = panel m ∧
    W figure Sample.muscle m = 2 := by
  cases m <;> decide

theorem replacement_at_fixed_muscle (m : Muscle) :
    let a : Sample := ⟨m, detached⟩
    let b : Sample := ⟨m, actinBound⟩
    a ∈ panel m ∧ b ∈ panel m ∧ step a.head b.head = 1 ∧ step a.muscle b.muscle = 0 := by
  cases m <;> decide

def start : Sample := ⟨contracted, detached⟩
def engaged : Sample := ⟨contracted, actinBound⟩

/-- Samples following the initial detached state in n complete returns.
This specifies a family of records without introducing durations or rates. -/
def cycles : Nat → List Sample
  | 0 => []
  | n + 1 => engaged :: start :: cycles n

theorem cycle_samples (n : Nat) : (start :: cycles n).length = 2 * n + 1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (start :: cycles n).length + 2 = _
    omega

/-- One complete departure and return adds two head changes and zero muscle changes. -/
theorem cycle_counts (n : Nat) :
    changes Sample.head start (cycles n) = 2 * n ∧
    changes Sample.muscle start (cycles n) = 0 := by
  induction n with
  | zero => exact ⟨rfl, rfl⟩
  | succ n ih =>
    change 1 + (1 + changes Sample.head start (cycles n)) = 2 * (n + 1) ∧
        0 + (0 + changes Sample.muscle start (cycles n)) = 0
    rw [ih.1, ih.2]
    constructor <;> omega

theorem sustained_contraction (n : Nat) :
    ∀ s ∈ start :: cycles n, s.muscle = contracted := by
  rw [List.forall_mem_cons]
  exact ⟨rfl, (zero_iff_constant Sample.muscle start (cycles n)).mp (cycle_counts n).2⟩

theorem cycle_return (n : Nat) :
    (start :: cycles n).getLast (by simp) = start := by
  induction n with
  | zero => rfl
  | succ n ih => exact ih

/-- Seven observations along a record with three complete returns. -/
theorem three_cycles :
    (start :: cycles 3).length = 7 ∧
    changes Sample.head start (cycles 3) = 6 ∧
    changes Sample.muscle start (cycles 3) = 0 :=
  ⟨cycle_samples 3, cycle_counts 3⟩

/-- In a positive number of cycles the endpoint comparison misses every head change. -/
theorem endpoint_undercount (n : Nat) (hp : 0 < n) :
    let last := (start :: cycles n).getLast (by simp)
    changes Sample.head start [last] = 0 ∧
    changes Sample.head start [last] < changes Sample.head start (cycles n) := by
  dsimp only
  rw [cycle_return, (cycle_counts n).1]
  exact ⟨rfl, Nat.mul_pos (by decide : 0 < 2) hp⟩

def rest : Sample := ⟨relaxed, detached⟩

/-- Extend the observation window to include entering and leaving contraction.
The tracked head is detached at both new endpoints. -/
theorem flanked_counts (n : Nat) :
    changes Sample.head rest (start :: (cycles n ++ [rest])) = 2 * n ∧
    changes Sample.muscle rest (start :: (cycles n ++ [rest])) = 2 := by
  rw [changes, changes, changes_append_one, changes_append_one, cycle_return,
      (cycle_counts n).1, (cycle_counts n).2]
  exact ⟨Nat.zero_add (2 * n), rfl⟩

/-- If the same head history is admitted with different muscle counts,
no function of that head history can recover the muscle count on the domain. -/
theorem no_head_only_rule (admissible : List Sample → Prop)
    {xs ys : List Sample} (hx : admissible xs) (hy : admissible ys)
    (same : xs.map Sample.head = ys.map Sample.head)
    (diff : transitions Sample.muscle xs ≠ transitions Sample.muscle ys) :
    ¬ ∃ rule : List Head → Nat, ∀ zs, admissible zs →
        rule (zs.map Sample.head) = transitions Sample.muscle zs := by
  rintro ⟨rule, h⟩
  exact diff ((h xs hx).symm.trans ((congrArg rule same).trans (h ys hy)))

end R2D.Addendum262
