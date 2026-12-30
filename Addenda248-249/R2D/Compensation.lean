import Std

/-!
# Addendum 248. The four distinguishable replacements

Work on classes of replacements that agree under all permitted comparisons.
Composition here is total on the selected family. No commutativity of the
ambient operation, finiteness of the family or count of realizations is assumed.
-/

namespace R2D.Compensation

universe u v

structure System (α : Type u) where
  op : α → α → α
  E : α
  leftId : ∀ a, op E a = a
  rightId : ∀ a, op a E = a
  assoc : ∀ a b c, op (op a b) c = op a (op b c)

variable {α : Type u} (M : System α)
local infixl:70 " ⋄ " => M.op

/-- The local test on two named classes of possible replacements. -/
structure Pair where
  R : α
  L : α
  RL : R ⋄ L = M.E
  LR : L ⋄ R = M.E
  different : R ≠ L
  sameSquare : R ⋄ R = L ⋄ L

/-- Among inverse pairs, distinguishing the two singles is exactly the
test that a doubled replacement differs from leaving the relation unchanged. -/
theorem inverse_distinction (r l : α) (rl : r ⋄ l = M.E) (lr : l ⋄ r = M.E) :
    r ≠ l ↔ r ⋄ r ≠ M.E := by
  constructor
  · intro ne sq
    apply ne
    calc
      r = M.E ⋄ r := (M.leftId r).symm
      _ = l ⋄ r ⋄ r := by rw [lr]
      _ = l := by rw [M.assoc, sq, M.rightId]
  · rintro ne eq
    exact ne (by rw [← eq] at rl; exact rl)

/-- A pair can be formed with first member r precisely at order four.
The right side says that the square is nonidentity and its square is identity. -/
theorem pair_iff_order_four (r : α) :
    (∃ p : Pair M, p.R = r) ↔
    (r ⋄ r ≠ M.E ∧ (r ⋄ r) ⋄ (r ⋄ r) = M.E) := by
  constructor
  · rintro ⟨p, rfl⟩
    refine ⟨(inverse_distinction M _ _ p.RL p.LR).mp p.different, ?_⟩
    calc
      _ = (p.R ⋄ p.R) ⋄ (p.L ⋄ p.L) := congrArg (M.op (p.R ⋄ p.R)) p.sameSquare
      _ = M.E := by rw [M.assoc, ← M.assoc p.R p.L, p.RL, M.leftId, p.RL]
  · rintro ⟨ne, sq⟩
    have rl : r ⋄ (r ⋄ r ⋄ r) = M.E := by
      rw [← M.assoc, ← M.assoc, M.assoc (r ⋄ r)]
      exact sq
    have lr : r ⋄ r ⋄ r ⋄ r = M.E := by rw [M.assoc (r ⋄ r), sq]
    refine ⟨⟨r, r ⋄ r ⋄ r, rl, lr,
      (inverse_distinction M _ _ rl lr).mpr ne, ?_⟩, rfl⟩
    rw [← M.assoc, ← M.assoc, lr, M.leftId]

/-- Names for the four roles. Their distinctness inside M is proved below. -/
inductive Phase where
  | neutral | forward | half | backward
  deriving DecidableEq, Repr

open Phase

/-- Concatenation, on role names. -/
def join : Phase → Phase → Phase
  | neutral, a => a
  | forward, neutral => forward
  | forward, forward => half
  | forward, half => backward
  | forward, backward => neutral
  | half, neutral => half
  | half, forward => backward
  | half, half => neutral
  | half, backward => forward
  | backward, neutral => backward
  | backward, forward => neutral
  | backward, half => forward
  | backward, backward => half

variable {M}

namespace Pair

variable (p : Pair M)

def H : α := p.R ⋄ p.R

def swap : Pair M := ⟨p.L, p.R, p.LR, p.RL, Ne.symm p.different, p.sameSquare.symm⟩

theorem HH : p.H ⋄ p.H = M.E := ((pair_iff_order_four M p.R).mp ⟨p, rfl⟩).2

theorem H_ne_E : p.H ≠ M.E := ((pair_iff_order_four M p.R).mp ⟨p, rfl⟩).1

theorem RH : p.R ⋄ p.H = p.L := by
  unfold H
  rw [p.sameSquare, ← M.assoc, p.RL, M.leftId]

theorem HR : p.H ⋄ p.R = p.L := by
  unfold H
  rw [M.assoc, p.sameSquare, ← M.assoc, p.RL, M.leftId]

theorem LH : p.L ⋄ p.H = p.R := by
  unfold H
  rw [← M.assoc, p.LR, M.leftId]

theorem HL : p.H ⋄ p.L = p.R := by
  unfold H
  rw [M.assoc, p.RL, M.rightId]

theorem R_ne_E : p.R ≠ M.E := by
  intro h
  apply p.H_ne_E
  unfold H
  rw [h, M.leftId]

theorem L_ne_E : p.L ≠ M.E := p.swap.R_ne_E

theorem R_ne_H : p.R ≠ p.H := by
  intro h
  have := p.RH
  rw [h, p.HH] at this
  exact p.L_ne_E this.symm

theorem L_ne_H : p.L ≠ p.H := by
  intro h
  have := p.LH
  rw [h, p.HH] at this
  exact p.R_ne_E this.symm

def embed : Phase → α
  | neutral => M.E
  | forward => p.R
  | half => p.H
  | backward => p.L

/-- All six separations are consequences of the test on the pair. -/
theorem distinguish (x y : Phase) : p.embed x = p.embed y ↔ x = y := by
  cases x <;> cases y <;>
    simp [embed, p.different, Ne.symm p.different,
      p.R_ne_E, Ne.symm p.R_ne_E, p.L_ne_E, Ne.symm p.L_ne_E,
      p.H_ne_E, Ne.symm p.H_ne_E, p.R_ne_H, Ne.symm p.R_ne_H, p.L_ne_H, Ne.symm p.L_ne_H]

/-- The complete composition table in the ambient system. -/
theorem table (x y : Phase) : p.embed x ⋄ p.embed y = p.embed (join x y) := by
  have rr : p.R ⋄ p.R = p.H := rfl
  have ll : p.L ⋄ p.L = p.H := p.sameSquare.symm
  cases x <;> cases y <;>
    simp [embed, join, M.leftId, M.rightId, p.RL, p.LR, p.HH, p.RH, p.HR, p.LH, p.HL, rr, ll]

end Pair


/-! Numeric coordinates enter only after the four classes have been separated. -/

def index : Phase → Nat
  | neutral => 0
  | forward => 1
  | half => 2
  | backward => 3

def decode : Nat → Phase
  | 0 => neutral
  | 1 => forward
  | 2 => half
  | _ => backward

def phase (n : Nat) : Phase := decode (n % 4)

theorem phase_index (x : Phase) : phase (index x) = x := by cases x <;> rfl

theorem index_phase (n : Nat) : index (phase n) = n % 4 := by
  have h : ∀ k : Fin 4, index (decode k.val) = k.val := by decide
  exact h ⟨n % 4, Nat.mod_lt n (by decide)⟩

theorem phase_eq (m n : Nat) : phase m = phase n ↔ m % 4 = n % 4 := by
  refine ⟨fun h => ?_, fun h => congrArg decode h⟩
  rw [← index_phase, ← index_phase, h]

theorem phase_add (m n : Nat) : phase (m+n) = join (phase m) (phase n) := by
  have h (x y : Phase) : phase (index x + index y) = join x y := by
    cases x <;> cases y <;> rfl
  rw [← h, index_phase, index_phase]
  exact congrArg decode (Nat.add_mod m n 4)

def scale (a x : Phase) : Phase := phase (index a * index x)

theorem phase_mul (m n : Nat) : phase (m*n) = scale (phase m) (phase n) := by
  unfold scale
  rw [index_phase, index_phase]
  exact congrArg decode (Nat.mul_mod m n 4)

theorem scale_join (a x y : Phase) :
    scale a (join x y) = join (scale a x) (scale a y) := by
  cases a <;> cases x <;> cases y <;> rfl

theorem scale_comp (a b x : Phase) :
    scale a (scale b x) = scale (scale a b) x := by
  cases a <;> cases b <;> cases x <;> rfl

def power (M : System α) (x : α) : Nat → α
  | 0 => M.E
  | n+1 => M.op (power M x n) x

namespace Pair

variable (p : Pair M)

theorem power_phase (n : Nat) : power M p.R n = p.embed (phase n) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [power, ih, phase_add]
    exact p.table (phase n) forward

theorem powers_equal (m n : Nat) :
    power M p.R m = power M p.R n ↔ m % 4 = n % 4 := by
  rw [p.power_phase, p.power_phase, p.distinguish, phase_eq]

/-- Substitution on the derived phase table is actual repetition in M. -/
theorem power_embedded (x : Phase) (n : Nat) :
    power M (p.embed x) n = p.embed (scale x (phase n)) := by
  induction n with
  | zero => cases x <;> rfl
  | succ n ih =>
    rw [power, ih, phase_add, scale_join, p.table]
    have h : scale x (phase 1) = x := by cases x <;> rfl
    rw [h]

theorem power_substitution (m n : Nat) :
    power M (power M p.R m) n = power M p.R (m*n) := by
  rw [p.power_phase, p.power_embedded, p.power_phase, phase_mul]

end Pair

/-- An oriented observation of a role, before passing to natural indices. -/
def sign : Phase → Int
  | forward => 1
  | backward => -1
  | _ => 0

theorem sign_scale (x y : Phase) : sign (scale x y) = sign x * sign y := by
  cases x <;> cases y <;> rfl

def chi4 (n : Nat) : Int := sign (phase n)

theorem chi4_one : chi4 1 = 1 := rfl

theorem chi4_mul (m n : Nat) : chi4 (m*n) = chi4 m * chi4 n := by
  unfold chi4
  rw [phase_mul, sign_scale]

namespace Pair

variable (p : Pair M)

/-- Compare an actual class with the two chosen inverse replacements.
Every other class is assigned zero. -/
noncomputable def orientation (x : α) : Int := by
  classical
  exact if x = p.R then 1 else if x = p.L then -1 else 0

theorem orientation_embed (x : Phase) : p.orientation (p.embed x) = sign x := by
  have r : p.embed x = p.R ↔ x = forward := p.distinguish x forward
  have l : p.embed x = p.L ↔ x = backward := p.distinguish x backward
  unfold orientation
  simp only [r, l]
  cases x <;> simp [sign]

theorem orientation_power (n : Nat) : p.orientation (power M p.R n) = chi4 n := by
  rw [p.power_phase, p.orientation_embed]
  rfl

/-- The orientation read from the classes is completely multiplicative. -/
theorem orientation_mul (m n : Nat) :
    p.orientation (power M p.R (m*n)) =
    p.orientation (power M p.R m) * p.orientation (power M p.R n) := by
  rw [p.orientation_power, p.orientation_power, p.orientation_power, chi4_mul]


/-- The sign records the simultaneous action on BOTH inverse classes. -/
theorem substitution_cases (n : Nat) :
    (power M p.R n = p.R ∧ power M p.L n = p.L ∧ p.orientation (power M p.R n) = 1) ∨
    (power M p.R n = p.L ∧ power M p.L n = p.R ∧ p.orientation (power M p.R n) = -1) ∨
    (power M p.R n = power M p.L n ∧ p.orientation (power M p.R n) = 0) := by
  have left : power M p.L n = p.swap.embed (phase n) := p.swap.power_phase n
  rw [p.power_phase, left, p.orientation_embed]
  cases phase n
  · exact Or.inr (Or.inr ⟨rfl,rfl⟩)
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  · exact Or.inr (Or.inr ⟨p.sameSquare,rfl⟩)
  · exact Or.inr (Or.inl ⟨rfl,rfl,rfl⟩)

/-- Reversing the naming convention and the generator together leaves the sign unchanged. -/
theorem generator_independence (n : Nat) :
    p.swap.orientation (power M p.L n) = p.orientation (power M p.R n) := by
  rw [p.orientation_power]
  exact p.swap.orientation_power n

end Pair


/-! The arithmetic step on fourth roots, represented by exact pairs of integers.
Identifying raising to the pth power at an odd prime with the action of
arithmetic Frobenius on these roots uses classical cyclotomic theory. -/

abbrev Gaussian := Int × Int

def z : Phase → Gaussian
  | neutral => (1, 0)
  | forward => (0, 1)
  | half => (-1, 0)
  | backward => (0, -1)

def gmul (a b : Gaussian) : Gaussian :=
  (a.1*b.1 - a.2*b.2, a.1*b.2 + a.2*b.1)

def gpow (a : Gaussian) : Nat → Gaussian
  | 0 => (1, 0)
  | n+1 => gmul (gpow a n) a

theorem z_distinguishes (x y : Phase) : z x = z y ↔ x = y := by
  cases x <;> cases y <;> decide

theorem z_join (x y : Phase) : z (join x y) = gmul (z x) (z y) := by
  cases x <;> cases y <;> rfl

theorem z_power (x : Phase) (n : Nat) :
    gpow (z x) n = z (scale (phase n) x) := by
  induction n with
  | zero => cases x <;> rfl
  | succ n ih =>
    have h (u v : Phase) : scale u v = scale v u := by cases u <;> cases v <;> rfl
    have k : scale x (phase 1) = x := by cases x <;> rfl
    rw [gpow, ih, phase_add, h (join _ _) x, scale_join, k, h x (phase n), z_join]

theorem odd_phase (p : Nat) (odd : p % 2 = 1) :
    phase p = forward ∨ phase p = backward := by
  have h : p % 4 = 1 ∨ p % 4 = 3 := by omega
  unfold phase
  rcases h with h|h
  · exact Or.inl (congrArg decode h)
  · exact Or.inr (congrArg decode h)

/-- For every odd exponent the power map permutes the fourth roots.
It is its own inverse on all four roles. -/
theorem odd_power_involution (p : Nat) (odd : p % 2 = 1) (x : Phase) :
    gpow (gpow (z x) p) p = z x := by
  rw [z_power, z_power]
  rcases odd_phase p odd with h|h <;> rw [h] <;> cases x <;> rfl

/-- In coordinates i = (0,1), the identity i^p = chi4(p) i for every odd p. -/
theorem odd_power_i (p : Nat) (odd : p % 2 = 1) :
    gpow (0,1) p = (0, chi4 p) := by
  change gpow (z forward) p = (0, sign (phase p))
  rw [z_power]
  rcases odd_phase p odd with h|h <;> rw [h] <;> rfl

theorem Pair.odd_power_read (a : Pair M) (p : Nat) (odd : p % 2 = 1) :
    gpow (0,1) p = (0, a.orientation (power M a.R p)) := by
  rw [a.orientation_power, odd_power_i p odd]

/-! A limitation on extensional readings.
A global multiplicative reading with commutative values must identify
conjugate inputs even when those inputs were distinguishable locally. -/

theorem conjugation_obstruction {β : Type v} (N : System β)
    (comm : ∀ x y, N.op x y = N.op y x)
    (f : α → β) (mul : ∀ x y, f (x ⋄ y) = N.op (f x) (f y))
    (s t r l : α) (st : s ⋄ t = M.E) (conj : s ⋄ r ⋄ t = l) :
    f r = f l := by
  calc
    f r = f (s ⋄ t ⋄ r) := by rw [st, M.leftId]
    _ = f (s ⋄ r ⋄ t) := by
      rw [M.assoc, M.assoc s r, mul, mul s, mul t r, mul r t, comm (f t) (f r)]
    _ = f l := congrArg f conj

theorem Pair.no_commutative_extension {β : Type v} (a : Pair M)
    (N : System β) (comm : ∀ x y, N.op x y = N.op y x)
    (s t : α) (st : s ⋄ t = M.E) (conj : s ⋄ a.R ⋄ t = a.L) :
    ¬ ∃ f : α → β, (∀ x y, f (x ⋄ y) = N.op (f x) (f y)) ∧ f a.R ≠ f a.L := by
  rintro ⟨f, mul, ne⟩
  exact ne (conjugation_obstruction N comm f mul s t a.R a.L st conj)

end R2D.Compensation
