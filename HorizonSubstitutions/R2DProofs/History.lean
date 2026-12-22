import R2DPartI.Boundary
import R2DProofs.Finish

/-!
# A fixed finite boundary and its ordered records

One boundary has six admitted joint realizations and three attained classes.
Each block begins and ends at 0. The order of its two excursions varies.
All native multiplicities, final occupancy counts and occurrence counts
agree even for different orders of the same length. Observing the entire
ordered record requires access to its ordered slots. These are separate
from the current boundary label.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.History
open scoped Classical
open R2D.PartI R2D.PartI.Carry

def B : Boundary (Fin 3 × Bool) (Fin 3) := Boundary.unrestricted Prod.fst

def atMark (m : Fin 3) : B.Micro := ⟨(m,false),trivial⟩

private theorem fiber {X Y Z : Type} [Fintype X] [Fintype Z]
    (q : X → Y) (y : Y) (e : {x : X // q x = y} ≃ Z) :
    fiberCount q y = Fintype.card Z := by
  unfold fiberCount
  apply Fintype.card_congr
  exact e

theorem fixed : B.theta = 6 ∧ ∀ m, B.W m = 2 := by
  constructor
  · rw [B.theta_all (fun _ => trivial), Fintype.card_prod]
    decide
  · intro m
    rw [B, Boundary.unrestricted_W]
    let e : {x : Fin 3 × Bool // x.1 = m} ≃ Bool :=
      ⟨fun x => x.val.2,fun i => ⟨(m,i),rfl⟩,
        fun x => Subtype.ext (Prod.ext x.property.symm rfl),fun _ => rfl⟩
    exact (fiber Prod.fst m e).trans Fintype.card_bool

abbrev Word (n : ℕ) := Fin n → Bool
abbrev Slot (n : ℕ) := Fin n × Bool × Bool
variable {n : ℕ}

/-- The slot fields indicate block, excursion and return respectively.
The starting 0 is outside the four observations per block.
For false the successive labels are 1,0,2,0. For true they are 2,0,1,0. -/
def mark (w : Word n) (x : Slot n) : Fin 3 :=
  if x.2.2 then 0 else if x.2.1 = w x.1 then 1 else 2

def run (w : Word n) : B.Realization (Slot n) Unit :=
  ⟨fun x => atMark (mark w x),fun _ => atMark 0⟩

def history (w : Word n) := B.classify ∘ (run w).occurs

/-- Each excursion is a pair of genuine readable changes returning to 0.
Two excursions form a block. The next block starts at the same reference. -/
theorem returns (w : Word n) (i : Fin n) (b : Bool) :
    B.readable (atMark 0) ((run w).occurs (i,b,false)) ∧
    B.readable ((run w).occurs (i,b,false)) ((run w).occurs (i,b,true)) ∧
    (run w).occurs (i,b,true) = atMark 0 := by
  change (0 : Fin 3) ≠ mark w (i,b,false) ∧ mark w (i,b,false) ≠ 0 ∧ _
  by_cases h : b = w i <;> simp [mark,h,run]

theorem same_final (u v : Word n) :
    (run u).occupies = (run v).occupies ∧
    (run u).occupancy = (run v).occupancy ∧
    (run u).native = (run v).native := ⟨rfl,rfl,rfl⟩

private theorem zero_iff (w : Word n) (x : Slot n) :
    history w x = 0 ↔ x.2.2 = true := by
  change mark w x = 0 ↔ _
  unfold mark
  split_ifs <;> simp_all

private theorem left_iff (w : Word n) (x : Slot n) :
    history w x = 1 ↔ x.2.1 = w x.1 ∧ x.2.2 = false := by
  change mark w x = 1 ↔ _
  unfold mark
  split_ifs <;> simp_all

private theorem right_iff (w : Word n) (x : Slot n) :
    history w x = 2 ↔ x.2.1 = !(w x.1) ∧ x.2.2 = false := by
  change mark w x = 2 ↔ _
  cases x with
  | mk i p =>
    rcases p with ⟨a,b⟩
    cases a <;> cases b <;> cases h : w i <;> simp [mark,h]

/-- Event counts at this owner. No weighting or sampling rule is used. -/
theorem counts (w : Word n) :
    (run w).nu 0 = 2*n ∧ (run w).nu 1 = n ∧ (run w).nu 2 = n := by
  let z : {x : Slot n // history w x = 0} ≃ Fin n × Bool :=
    ⟨fun t => (t.val.1,t.val.2.1),fun t => ⟨(t.1,t.2,true),rfl⟩,
      fun t => Subtype.ext (Prod.ext rfl (Prod.ext rfl ((zero_iff _ _).mp t.property).symm)),
      fun _ => rfl⟩
  let l : {x : Slot n // history w x = 1} ≃ Fin n :=
    ⟨fun t => t.val.1,fun i => ⟨(i,w i,false),(left_iff _ _).mpr ⟨rfl,rfl⟩⟩,
      fun t => Subtype.ext (Prod.ext rfl (Prod.ext
        ((left_iff _ _).mp t.property).1.symm ((left_iff _ _).mp t.property).2.symm)),
      fun _ => rfl⟩
  let r : {x : Slot n // history w x = 2} ≃ Fin n :=
    ⟨fun t => t.val.1,fun i => ⟨(i,!(w i),false),(right_iff _ _).mpr ⟨rfl,rfl⟩⟩,
      fun t => Subtype.ext (Prod.ext rfl (Prod.ext
        ((right_iff _ _).mp t.property).1.symm ((right_iff _ _).mp t.property).2.symm)),
      fun _ => rfl⟩
  exact ⟨(fiber (history w) 0 z).trans (by simp [Fintype.card_prod,mul_comm]),
    (fiber (history w) 1 l).trans (Fintype.card_fin _),
    (fiber (history w) 2 r).trans (Fintype.card_fin _)⟩

theorem same_counts (u v : Word n) : (run u).nu = (run v).nu := by
  funext i
  have h : i = 0 ∨ i = 1 ∨ i = 2 := by omega
  rcases h with rfl|rfl|rfl
  · rw [(counts u).1,(counts v).1]
  · rw [(counts u).2.1,(counts v).2.1]
  · rw [(counts u).2.2,(counts v).2.2]

theorem ordered_injective : Function.Injective (@history n) := by
  intro u v e
  funext i
  have a : history u (i,u i,false) = 1 := (left_iff _ _).mpr ⟨rfl,rfl⟩
  rw [e] at a
  exact ((left_iff _ _).mp a).1

theorem ordered_size :
    Fintype.card (Word n) = 2^n ∧ Function.Injective (@history n) := by
  exact ⟨by simp [Word, Fintype.card_fun],ordered_injective⟩

/-- At the completion of each block the entire set of occurrence counts
determines the number of completed blocks. No source names are needed. -/
def tally (k : ℕ) := (run (fun _ : Fin k => false)).nu 1

theorem tally_exact : tally = id :=
  funext fun _ => (counts _).2.1

/-- Within a common n-block record, mark a prefix solely by exchanging
the order of the excursions in it. No additional states are introduced. -/
def word (n k : ℕ) : Word n := fun i => decide (i.val < k)
def prefixRead (n k : ℕ) := history (word n k)

theorem prefix_exact (n : ℕ) : Finish.Exact (prefixRead n) n := by
  intro i j a b e
  have f : word n i = word n j := ordered_injective e
  by_contra bad
  let m : Fin n := ⟨min i j,by omega⟩
  have k := congrFun f m
  simp [word,m] at k
  omega

theorem prefix_finish (n : ℕ) :
    Finish.Stable (prefixRead n) n ∧ Finish.MarksEnd (prefixRead n) n :=
  (Finish.finish_iff _ _).mp (prefix_exact n)

/-- Even the complete final realization together with all three marginal
counts and the native multiplicities cannot replace the ordered record. -/
def summary (n k : ℕ) :=
  let r := run (word n k)
  (r.occupies,r.occupancy,r.nu,r.native)

theorem identical (n i j : ℕ) : summary n i = summary n j := by
  unfold summary
  dsimp only
  rw [same_counts (word n i) (word n j)]
  rfl

theorem insufficient (n : ℕ) (hn : 0 < n) :
    ¬ Finish.MarksEnd (summary n) n ∧ ¬ Determines (summary n) (prefixRead n) := by
  refine ⟨fun h => h 0 hn (identical n 0 n), ?_⟩
  intro h
  exact hn.ne (prefix_exact n 0 n hn.le le_rfl
    ((determines_iff _ _).mp h 0 n (identical n 0 n)))

/-- This bound applies even to an arbitrary recoding of the history into
a fixed number of three-valued slots. Merely reading a recent window
is one special case. -/
theorem window_bound (n k : ℕ) (code : (Slot n → Fin 3) → (Fin k → Fin 3))
    (s : Finish.Stable (code ∘ prefixRead n) n)
    (m : Finish.MarksEnd (code ∘ prefixRead n) n) : n < 3^k := by
  have c := Fintype.card_le_of_injective _ (Finish.first_visit _ _ s m)
  simpa [Fintype.card_fun] using c

theorem no_uniform_encoding {Y : Type} [Fintype Y] :
    ¬ ∀ n : ℕ, ∃ code : (Slot n → Fin 3) → Y,
      Finish.Exact (code ∘ prefixRead n) n := by
  intro h
  obtain ⟨code,e⟩ := h (Fintype.card Y)
  have v := (Finish.finish_iff _ _).mp e
  have c := Fintype.card_le_of_injective _ (Finish.first_visit _ _ v.1 v.2)
  simp at c

/-- A different comparison retains each completed block as it is read.
These are actual growing prefixes of a single repeated block, with the
common starting mark omitted. The list itself supplies ordered storage. -/
def repeated : ℕ → List (Fin 3)
  | 0 => []
  | k+1 => repeated k ++ [1,0,2,0]

theorem repeated_step (k : ℕ) (i : Fin (k+1)) :
    let r := history (fun _ : Fin (k+1) => false)
    repeated (k+1) = repeated k ++
      [r (i,false,false), r (i,false,true), r (i,true,false), r (i,true,true)] := rfl

theorem repeated_length (k : ℕ) : (repeated k).length = 4*k := by
  induction k with
  | zero => rfl
  | succ k ih => simp [repeated,ih,Nat.mul_succ]

theorem repeated_exact : Function.Injective repeated := by
  intro i j e
  have a := congrArg List.length e
  rw [repeated_length,repeated_length] at a
  omega

theorem repeated_finish (N : ℕ) :
    Finish.Stable repeated N ∧ Finish.MarksEnd repeated N :=
  (Finish.finish_iff _ _).mp fun _ _ _ _ e => repeated_exact e

end R2D.Proofs.History
