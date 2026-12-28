/-
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
# From four joint answers to the agreement comparison of Addendum 219

The catalogue consists of every ordered change between distinct answers to
two binary questions.  A label forgets which endpoint came first.  The
partition retains which balanced question has the same answer at both
endpoints.  These are two different classifications of the same changes.

The final section uses the exchange in Addendum 218, equation (218.20).
No physical assignment of the binary questions is required.
-/
namespace R2D.Pairs

abbrev Cell := Bool × Bool
abbrev Change := Cell × Cell

def cells : List Cell :=
  [(false,false), (false,true), (true,false), (true,true)]

def changes : List Change :=
  cells.flatMap fun p => (cells.filter fun q => p != q).map fun q => (p,q)

theorem catalogue :
    changes.length = 12 ∧ changes.Nodup ∧
    ∀ a b c d : Bool, ((a,b),(c,d)) ∈ changes ↔ (a,b) ≠ (c,d) := by
  decide

inductive Reading where
  | first | second | agreement
  deriving DecidableEq, Repr

open Reading

def readings : List Reading := [first,second,agreement]

def answer (r : Reading) (p : Cell) : Bool :=
  match r with
  | first => p.1
  | second => p.2
  | agreement => p.1 == p.2

/-- A cut and its reversal are one balanced question. Choosing the side
containing 00 gives a canonical representative of each question. -/
def canonical (r : Reading) (p : Cell) : Bool :=
  answer r p == answer r (false,false)

theorem balanced (r : Reading) :
    (cells.filter (canonical r)).length = 2 := by
  cases r <;> decide

theorem three_balanced_questions (a b c d : Bool)
    (h : a.toNat + b.toNat + c.toNat + d.toNat = 2) :
    (readings.filter fun r =>
      cells.map (canonical r) == [true, b == a, c == a, d == a]).length = 1 := by
  revert a b c d
  decide

def preserves (r : Reading) (m : Change) : Bool :=
  answer r m.1 == answer r m.2

theorem exactly_one_preserved :
    changes.all (fun m => (readings.filter (fun r => preserves r m)).length == 1)
      = true := by decide

theorem four_changes_per_reading (r : Reading) :
    (changes.filter (preserves r)).length = 4 := by
  cases r <;> decide

/-- One representative per unordered edge. Consecutive pairs are
opposite edges of the four-cell set. -/
def edges : List Change :=
  [((false,false),(false,true)), ((true,false),(true,true)),
   ((false,false),(true,false)), ((false,true),(true,true)),
   ((false,false),(true,true)), ((false,true),(true,false))]

def sameLabel (e m : Change) : Bool :=
  m == e || m == (e.2,e.1)

theorem six_unordered_labels :
    edges.length = 6 ∧
    changes.all (fun m => (edges.filter (fun e => sameLabel e m)).length == 1) = true ∧
    edges.all (fun e => (changes.filter (sameLabel e)).length == 2) = true := by
  decide

def profile (r : Reading) : List Nat :=
  edges.map fun e =>
    (changes.filter fun m => preserves r m && sameLabel e m).length

/-- The whole is counted directly, before the classification by question. -/
def whole : List Nat :=
  edges.map fun e => (changes.filter (sameLabel e)).length

theorem profiles :
    profile first     = [2,2,0,0,0,0] ∧
    profile second    = [0,0,2,2,0,0] ∧
    profile agreement = [0,0,0,0,2,2] ∧
    whole             = [2,2,2,2,2,2] := by
  decide

theorem recover_whole :
    List.zipWith Nat.add (profile first)
      (List.zipWith Nat.add (profile second) (profile agreement)) = whole := by
  decide

def agreementCount (v w : List Nat) : Nat :=
  (List.zipWith Nat.mul v w).sum

theorem disjoint_pairs (r s : Reading) (hne : r ≠ s) :
    agreementCount (profile r) (profile s) = 0 := by
  cases r <;> cases s <;> first | contradiction | decide

def Q (r : Reading) : Nat := agreementCount (profile r) (profile r)
def B (r : Reading) : Nat := agreementCount (profile r) whole
def T : Nat := agreementCount whole whole

theorem counts (r : Reading) : Q r = 8 ∧ B r = 8 ∧ T = 24 := by
  cases r <;> decide

/-- With positive denominator, the squared projection is exactly 1/3. -/
theorem magic_equality (r : Reading) :
    0 < Q r * T ∧ 3 * (B r)^2 = Q r * T := by
  obtain ⟨hq,hb,ht⟩ := counts r
  rw [hq,hb,ht]
  decide

/-- Total, first contrast, second contrast and agreement contrast,
in the row order 00, 01, 10, 11 used for the four cells. -/
def contrasts (u v w z : Int) : Int × Int × Int × Int :=
  (u+v+w+z, u+v-w-z, u-v+w-z, u-v-w+z)

/-- Equation (218.20) leaves the total and both separate contrasts
fixed. The retained agreement contrast changes by exactly four units
for each unit of the exchange. -/
theorem exchange_218 (u v w z k : Int) :
    contrasts (u+k) (v-k) (w-k) (z+k) =
      (u+v+w+z, u+v-w-z, u-v+w-z, (u-v-w+z)+4*k) := by
  simp only [contrasts, Prod.mk.injEq]
  omega

theorem recover_cells (u v w z : Int) :
    let (t,a,b,c) := contrasts u v w z
    t+a+b+c = 4*u ∧ t+a-b-c = 4*v ∧
    t-a+b-c = 4*w ∧ t-a-b+c = 4*z := by
  dsimp [contrasts]
  omega

/-- Keeping only the initial answer gives identical profiles using
the very same twelve changes. -/
def origin (r : Reading) : List Nat :=
  cells.map fun x => (changes.filter fun m => preserves r m && m.1 == x).length

def originWhole : List Nat :=
  cells.map fun x => (changes.filter fun m => m.1 == x).length

theorem origin_counts (r : Reading) :
    origin r = [1,1,1,1] ∧ originWhole = [3,3,3,3] ∧
    agreementCount (origin r) (origin r) = 4 ∧
    agreementCount (origin r) originWhole = 12 ∧
    agreementCount originWhole originWhole = 36 ∧
    agreementCount (origin r) originWhole ^ 2 =
      agreementCount (origin r) (origin r) * agreementCount originWhole originWhole := by
  cases r <;> decide

end R2D.Pairs
