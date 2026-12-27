import Std
/-!
An enclosing rule on an ordered cycle of eight actual state occurrences.
The enumeration keeps the position at which the record is read marked.
Changing the mark is not a new physical occurrence in an existing record.
The terminal copy of a state is not counted twice.
-/
namespace R2D214.Wholes
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 5000000
abbrev State := Bool × Bool
def states : List State := [(false,false),(false,true),(true,false),(true,true)]
def read (s : State) := s.1.toNat + s.2.toNat
def size (xs : List State) :=
  let p := xs.map read
  (p.count 0, p.count 1, p.count 2)
theorem native : size states = (1,2,1) := by decide +kernel

/-- True changes the left mark. False changes the right mark. -/
def change (x : State) (b : Bool) :=
  if b then (!x.1,x.2) else (x.1,!x.2)
def path : State → List Bool → List State
  | x, [] => [x]
  | x, b::bs => x :: path (change x b) bs

def traces : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (traces n).flatMap fun t => [true::t,false::t]

theorem exhaustive (bs : List Bool) : bs ∈ traces bs.length := by
  induction bs with
  | nil => simp [traces]
  | cons b bs ih =>
    rw [List.length_cons, traces, List.mem_flatMap]
    refine ⟨bs,ih,?_⟩
    cases b <;> simp

theorem flip_read (x : State) (b : Bool) :
    (read (change x b) = 1 ↔ read x ≠ 1) ∧ read (change x b) ≠ read x := by
  obtain ⟨u,v⟩ := x
  cases u <;> cases v <;> cases b <;> decide

def inputs := (traces 8).filter (fun t => t.count true == 4)
def allFour (xs : List State) := states.all (fun s => xs.contains s)
def admit (x : State) (t : List Bool) :=
  t.length == 8 && t.count true == 4 && (path x t).getLast? == some x &&
  allFour ((path x t).take 8)
def records (x : State) :=
  (inputs.filter (admit x)).map (fun t => (path x t).take 8)
def catalogue := states.flatMap records
def atZero := records (false,false)
def hist (xs : List (List State)) := xs.map size
def summary (xs : List (List State)) :=
  let k := hist xs
  (k.length, k.count (1,4,3), k.count (2,4,2), k.count (3,4,1))

theorem possible : (traces 8).length = 256 ∧ inputs.length = 70 :=
  by decide +kernel
theorem counts : summary catalogue = (232,64,104,64) := by decide +kernel
theorem marked : summary atZero = (58,8,26,24) := by decide +kernel

/-- Exact first-return test at a fixed zero source. -/
def first := (hist atZero).filter (fun z => z.1 == 1)
theorem first_return : first.length = 8 ∧ first.all (fun v => v == (1,4,3)) :=
  by decide +kernel

def p : List Bool := [false,true,false,true,false,true,false,true]
def q : List Bool := [false,true,false,false,true,true,false,true]
def root : State := (false,false)
def pp := (path root p).take 8
def qq := (path root q).take 8

theorem fixed_rule : admit root p ∧ admit root q ∧ pp ∈ catalogue ∧ qq ∈ catalogue :=
  by decide +kernel
theorem examples : size pp = (2,4,2) ∧ size qq = (1,4,3) :=
  by decide +kernel
theorem actual : pp.map read = [0,1,2,1,0,1,2,1] ∧
    qq.map read = [0,1,2,1,2,1,2,1] := by decide +kernel

theorem restrictions : ∀ v ∈ hist catalogue,
    v.2.1=4 ∧ v.1+v.2.2=4 ∧ 0<v.1 ∧ 0<v.2.2 := by decide +kernel

def tally (xs : List (List State)) : Nat × Nat × Nat :=
  let k := hist xs
  ((k.map Prod.fst).sum,(k.map (·.2.1)).sum,(k.map (·.2.2)).sum)
theorem all_possibilities : tally catalogue = (464,928,464) := by decide +kernel
end R2D214.Wholes
