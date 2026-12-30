import R2D.Compensation
import R2D.Direction

/-!
# Two ways to obtain the same sign
These bridges compare formulas indexed by a formal natural number. They do not
identify the physical domain of motor selections with a renewal process.
-/
namespace R2D.Selections
open R2D.Compensation
open R2D.Direction

/-- Each new member makes one pair with each earlier member. -/
def pairs : Nat → Nat
  | 0 => 0
  | n+1 => pairs n + n

theorem twice_pairs (n : Nat) : 2 * pairs n + n = n * n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs, Nat.mul_add, Nat.succ_mul n (n+1), Nat.mul_succ n n]
    omega

theorem pair_formula (n : Nat) : pairs n = n*(n-1)/2 := by
  cases n with
  | zero => rfl
  | succ n =>
    have h := twice_pairs n
    rw [pairs, Nat.succ_sub_one, Nat.succ_mul]
    omega

/-- Parity of the unordered distinct pairs, with no joint occupancy assumption. -/
theorem pair_parity (n : Nat) : pairs n % 2 = (n/2) % 2 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [pairs, Nat.add_mod]
    omega

theorem chi_cases (n : Nat) :
    chi4 n = if n%2 = 0 then 0 else if (n/2)%2 = 0 then 1 else -1 := by
  unfold chi4 phase
  have h : n%4 = 0 ∨ n%4 = 1 ∨ n%4 = 2 ∨ n%4 = 3 := by omega
  rcases h with h | h | h | h <;> rw [h] <;> simp only [decode, sign] <;> (repeat' split) <;> omega

theorem minus_one_parity (n : Nat) :
    (-1 : Int)^n = if n%2 = 0 then 1 else -1 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Int.pow_succ, ih, Int.mul_neg, Int.mul_one]
    (repeat' split) <;> omega

theorem selection_sign (n : Nat) :
    (↑(n%2) : Int)*(-1 : Int)^pairs n = chi4 n := by
  rw [chi_cases, minus_one_parity, pair_parity]
  by_cases h : n%2 = 0
  · simp [h]
  · have h1 : n%2 = 1 := by omega
    simp [h1]

theorem selection_binomial (n : Nat) :
    (↑(n%2) : Int)*(-1 : Int)^(n*(n-1)/2) = chi4 n := by
  rw [← pair_formula, selection_sign]

theorem selection_equals_orientation {X : Type} {M : System X} (p : Pair M) (n : Nat) :
    (↑(n%2) : Int)*(-1 : Int)^pairs n = p.orientation (power M p.R n) := by
  rw [selection_sign, p.orientation_power]

/-- The second binary place for compulsory pairing in Addendum 229. -/
def higher (n : Nat) : Int := ↑((n/2)%2)

theorem paired_difference (n : Nat) : higher (n+1) - higher n = chi4 n := by
  rw [chi_cases]
  unfold higher
  (repeat' split) <;> omega

theorem next_two_answers (m n : Nat) :
    (chi4 m = chi4 n ∧ chi4 (m+1) = chi4 (n+1)) ↔ m%4 = n%4 := by
  rw [← phase_eq]
  unfold chi4
  rw [phase_add, phase_add]
  cases phase m <;> cases phase n <;> decide

/-- Assignment in the paired mark and the neutral/forward/half/backward table. -/
def binary : Phase → Mark
  | .neutral => (false,false)
  | .forward => (false,true)
  | .half => (true,false)
  | .backward => (true,true)

theorem paired_advance (n : Nat) : binary (phase (n+1)) = carry (binary (phase n)) := by
  rw [phase_add]
  cases phase n <;> rfl

def flip (a b : Mark) : Mark := (a.1 ^^ b.1, a.2 ^^ b.2)
def bits : System Mark where
  op := flip
  E := (false,false)
  leftId := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  rightId := by rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  assoc := by
    rintro ⟨a,b⟩ ⟨c,d⟩ ⟨e,f⟩
    cases a <;> cases b <;> cases c <;> cases d <;> cases e <;> cases f <;> rfl

theorem independent_no_pair (p : Pair bits) : False := by
  have h : ∀ x, bits.op x x = bits.E := by
    rintro ⟨a,b⟩; cases a <;> cases b <;> rfl
  exact ((pair_iff_order_four bits p.R).mp ⟨p, rfl⟩).1 (h p.R)

end R2D.Selections
