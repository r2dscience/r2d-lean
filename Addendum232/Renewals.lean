/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
Forward observations of the renewal in (231.7).
A history is in chronological order. The first three entries together
give the renewal label (s,i), the fixed mark (i,j), and disagreement.
Observations of the history itself are outside this comparison.
-/
namespace R2D.Addendum232.Renewals

structure State where
  s : Bool
  i : Bool
  j : Bool
  w : List Bool
  deriving DecidableEq, Repr

abbrev Triple := Bool × Bool × Bool

def expose (x : State) : Triple := (x.s, x.i, x.j)

def step (x : State) (u : Bool) : State :=
  ⟨x.s ^^ x.i, u, x.j, x.w ++ [x.i]⟩

def undo (x : State) : State × Bool :=
  let old := x.w.getLast?.getD false
  (⟨x.s ^^ old, old, x.j, x.w.dropLast⟩, x.i)

theorem undo_step (x : State) (u : Bool) : undo (step x u) = (x,u) := by
  rcases x with ⟨s,i,j,w⟩
  simp [undo, step, List.dropLast_concat]

theorem step_undo (x : State) (nonempty : x.w ≠ []) :
    step (undo x).1 (undo x).2 = x := by
  rcases x with ⟨s,i,j,w⟩
  change w ≠ [] at nonempty
  have last : w.getLast?.getD false = w.getLast nonempty := by
    rw [List.getLast?_eq_getLast nonempty]; rfl
  simp [step, undo, last, List.dropLast_concat_getLast nonempty]

def run (x : State) : List Bool → State
  | [] => x
  | u :: us => run (step x u) us

/-- The exposed state before each update, paired with the fresh digit.
The final exposed state is added separately in report. -/
def trace (x : State) : List Bool → List (Triple × Bool)
  | [] => []
  | u :: us => (expose x, u) :: trace (step x u) us

abbrev Report := List (Triple × Bool) × Triple

def report (x : State) (us : List Bool) : Report :=
  (trace x us, expose (run x us))

theorem expose_step {x y : State} (h : expose x = expose y) (u : Bool) :
    expose (step x u) = expose (step y u) :=
  congrArg (fun z : Triple => (z.1 ^^ z.2.1, u, z.2.2)) h

theorem expose_run {x y : State} (h : expose x = expose y) (us : List Bool) :
    expose (run x us) = expose (run y us) := by
  induction us generalizing x y with
  | nil => exact h
  | cons u us ih => exact ih (expose_step h u)

theorem trace_eq {x y : State} (h : expose x = expose y) (us : List Bool) :
    trace x us = trace y us := by
  induction us generalizing x y with
  | nil => rfl
  | cons u us ih => rw [trace, trace, h, ih (expose_step h u)]

/-- Equality at the cut implies identical reports at every finite horizon. -/
theorem report_eq {x y : State} (h : expose x = expose y) (us : List Bool) :
    report x us = report y us :=
  Prod.ext (trace_eq h us) (expose_run h us)

/-- The list of future inputs can contain repetitions. Every Boolean test
of the full report counts exactly the same number of successful futures. -/
theorem test_count_eq {x y : State} (h : expose x = expose y)
    (inputs : List (List Bool)) (test : Report → Bool) :
    (inputs.filter (fun us => test (report x us))).length =
    (inputs.filter (fun us => test (report y us))).length := by
  simp only [report_eq h]

def parity : List Bool → Bool
  | [] => false
  | a :: p => a ^^ parity p

theorem run_last (x : State) (p : List Bool) (u : Bool) :
    run x (p ++ [u]) =
    ⟨x.s ^^ x.i ^^ parity p, u, x.j, x.w ++ (x.i :: p)⟩ := by
  induction p generalizing x with
  | nil => simp [run, step, parity]
  | cons a p ih =>
    rw [List.cons_append, run, ih]
    simp [step, parity, Bool.xor_assoc]

def origin : State := ⟨false, false, false, []⟩

/-- After a free input word, cancel its parity and supply a final zero. -/
def inputsFor (p : List Bool) := (p ++ [parity p]) ++ [false]

def endpoint (p : List Bool) := run origin (inputsFor p)

theorem input_length (p : List Bool) : (inputsFor p).length = p.length + 2 := by
  simp [inputsFor, Nat.add_assoc]

theorem parity_append (p : List Bool) (a : Bool) :
    parity (p ++ [a]) = (parity p ^^ a) := by
  induction p with
  | nil => simp [parity]
  | cons b p ih => simp [parity, ih, Bool.xor_assoc]

theorem endpoint_formula (p : List Bool) :
    endpoint p = ⟨false, false, false, false :: (p ++ [parity p])⟩ := by
  unfold endpoint inputsFor
  rw [run_last]
  simp [origin, parity_append]

theorem endpoint_exposed (p : List Bool) : expose (endpoint p) = expose origin := by
  rw [endpoint_formula]
  rfl

theorem recover_word (p : List Bool) : (endpoint p).w.tail.dropLast = p := by
  rw [endpoint_formula]
  exact List.dropLast_concat

theorem endpoint_injective {p q : List Bool} (h : endpoint p = endpoint q) :
    p = q := by
  rw [← recover_word p, h, recover_word]

/-- Different past words can yield identical future reports. Their past
reports need not agree, and the words are recoverable in the full state. -/
theorem common_future (p q us : List Bool) :
    report (endpoint p) us = report (endpoint q) us :=
  report_eq ((endpoint_exposed p).trans (endpoint_exposed q).symm) us

/-- Enumerate the free choices of m fresh digits. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | m + 1 => (words m).map (List.cons false) ++ (words m).map (List.cons true)

theorem words_length (m : Nat) : (words m).length = 2 ^ m := by
  induction m with
  | zero => rfl
  | succ m ih => simp [words, ih, Nat.pow_succ, Nat.mul_two]

theorem member_length {m : Nat} {p : List Bool} (hp : p ∈ words m) :
    p.length = m := by
  induction m generalizing p with
  | zero =>
    simp [words] at hp
    rw [hp]
    rfl
  | succ m ih =>
    rw [words, List.mem_append, List.mem_map, List.mem_map] at hp
    rcases hp with ⟨q,hq,rfl⟩ | ⟨q,hq,rfl⟩ <;> simp [ih hq]

theorem words_distinct (m : Nat) : (words m).Nodup := by
  induction m with
  | zero => simp [words]
  | succ m ih =>
    rw [words, List.Nodup, List.pairwise_append]
    have distinct (u : Bool) : ((words m).map (List.cons u)).Nodup := by
      apply List.Pairwise.map _ _ (show List.Pairwise (· ≠ ·) (words m) from ih)
      exact fun _ _ h e => h (List.cons.inj e).2
    refine ⟨distinct false, distinct true, ?_⟩
    intro a ha b hb
    obtain ⟨x, _, rfl⟩ := List.mem_map.mp ha
    obtain ⟨y, _, rfl⟩ := List.mem_map.mp hb
    simp

/-- A family of 2^m distinct endpoints from one origin at a common cut.
No claim is made that the family exhausts all possible endpoints. -/
theorem endpoint_family (m : Nat) :
    ((words m).map endpoint).length = 2 ^ m ∧
    ((words m).map endpoint).Nodup ∧
    ∀ x ∈ (words m).map endpoint,
      (∃ us : List Bool, us.length = m + 2 ∧ run origin us = x) ∧
      expose x = expose origin := by
  refine ⟨by rw [List.length_map, words_length], ?_, ?_⟩
  · apply List.Pairwise.map _ _ (show List.Pairwise (· ≠ ·) (words m) from words_distinct m)
    exact fun _ _ h e => h (endpoint_injective e)
  · intro x hx
    obtain ⟨p, hp, rfl⟩ := List.mem_map.mp hx
    exact ⟨⟨inputsFor p, by rw [input_length, member_length hp], rfl⟩, endpoint_exposed p⟩

/-- At step t the renewed group has 2^(t+1) cases. -/
def bg (t : Nat) := 2^(t+1)

theorem strictly_distinct {t s : Nat} (h : t < s) : bg t < bg s :=
  (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).2 (Nat.succ_lt_succ h)

theorem background_after_block (m : Nat) : bg (m+2) = 8*2^m := by
  unfold bg
  rw [Nat.add_assoc, Nat.pow_add, Nat.mul_comm]

/-- At width t every possible history occurs in each of the eight
triple classes. The history is a coordinate at the enclosing cut. -/
theorem word_membership (t : Nat) (p : List Bool) : p ∈ words t ↔ p.length = t := by
  refine ⟨member_length, ?_⟩
  induction t generalizing p with
  | zero =>
    intro h
    simp [List.length_eq_zero_iff.mp h, words]
  | succ t ih =>
    cases p with
    | nil => simp
    | cons b p =>
      intro h
      have hw : p ∈ words t := ih p (Nat.succ.inj h)
      cases b <;> simp [words, hw]

def triples : List Triple := [false,true].flatMap fun s =>
  [false,true].flatMap fun i => [false,true].map fun j => (s,i,j)

theorem triples_exhaustive : triples.Nodup ∧ ∀ q : Triple, q ∈ triples := by
  constructor
  · decide
  · rintro ⟨s,i,j⟩
    cases s <;> cases i <;> cases j <;> decide

def label (q : Triple) := (q.1, q.2.1)
def mark (q : Triple) := q.2
def answer (q : Triple) := q.1 ^^ q.2.1
def joint (q : Triple) := (answer q, q.2.2)

theorem pair_identifies (p q : Triple) (hl : label p = label q) (hm : mark p = mark q) :
    p = q := Prod.ext (congrArg (fun a : Bool × Bool => a.1) hl) hm

def readsD {R : Type} (r : Triple → R) := ∃ g : R → Bool, ∀ q, g (r q) = answer q

theorem readsD_cases : ¬ readsD mark ∧ readsD answer ∧ readsD joint := by
  refine ⟨?_, ⟨id,fun _ => rfl⟩, ⟨Prod.fst, fun _ => rfl⟩⟩
  rintro ⟨g,h⟩
  have eq : false = true :=
    (h (false,false,false)).symm.trans (h (true,false,false))
  contradiction

def size {R : Type} [DecidableEq R] (r : Triple → R) (v : R) (t : Nat) :=
  (triples.filter (fun q => decide (r q = v))).length * (words t).length

theorem group_sizes (t : Nat) (x y : Bool) :
    size label (x,y) t = bg t ∧ size mark (x,y) t = bg t ∧
    size answer x t = 2*bg t ∧ size joint (x,y) t = bg t := by
  simp only [size, words_length, bg, Nat.pow_succ]
  cases x <;> cases y <;>
    change 2*2^t = 2^t*2 ∧ 2*2^t = 2^t*2 ∧ 4*2^t = 2*(2^t*2) ∧ 2*2^t = 2^t*2 <;>
    omega

theorem renewal_count (t : Nat) :
    bg (t+1) = 2*bg t ∧ 4*bg t = 8*(words t).length := by
  rw [words_length]
  simp only [bg, Nat.pow_succ]
  omega

theorem count_example :
    (List.range 4).map bg = [2,4,8,16] ∧
    endpoint [false] = ⟨false,false,false,[false,false,false]⟩ ∧
    endpoint [true] = ⟨false,false,false,[false,true,true]⟩ := by decide

end R2D.Addendum232.Renewals
