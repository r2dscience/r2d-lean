import R2D.Basic

/-!
# The arithmetic realization at 7

The residue model has elements a + bω with a,b in Fin 7 and ω² = 3.
All checks of finite identities use kernel reduction.  The larger field
identities use algebra on the components.  The signs indicate the two
choices of root relative to the fixed roots 3 and ω.
-/
namespace R2D.Addendum259.FF

abbrev K := Fin 7
abbrev F := K × K
local instance : Neg K := ⟨fun a => 0 - a⟩

def scalar (a : K) : F := (a, 0)
def add (x y : F) : F := (x.1 + y.1, x.2 + y.2)
def neg (x : F) : F := (-x.1, -x.2)
def mul (x y : F) : F :=
  (x.1 * y.1 + 3 * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

def pow (x : F) : Nat → F
  | 0 => scalar 1
  | n+1 => mul (pow x n) x

def conj (x : F) : F := (x.1, -x.2)
def norm (x : F) : K := x.1 * x.1 - 3 * x.2 * x.2

/-- For a nonzero norm d in the prime field, its inverse is d⁵. -/
def inv (x : F) : F :=
  let d := norm x
  mul (scalar (d * d * d * d * d)) (conj x)

/-- Seven choices in each coordinate, exhibited by base-seven digits. -/
def index (x : F) : Fin 49 :=
  ⟨x.1.val + 7 * x.2.val, by have := x.1.isLt; have := x.2.isLt; omega⟩

def digits (j : Fin 49) : F :=
  (⟨j.val % 7, by omega⟩, ⟨j.val / 7, by omega⟩)

theorem digits_index (x : F) : digits (index x) = x := by
  have test : ∀ a b : K, digits (index (a,b)) = (a,b) := by decide
  exact test x.1 x.2

theorem index_digits : ∀ j : Fin 49, index (digits j) = j := by decide

theorem nonsquare : ∀ b : K, b * b ≠ 3 := by decide

theorem scalar_add_assoc : ∀ a b c : K, a + b + c = a + (b + c) := by decide
theorem scalar_add_comm : ∀ a b : K, a + b = b + a := by decide
theorem scalar_distrib : ∀ a b c : K, a * (b + c) = a * b + a * c := by decide
theorem scalar_distrib_right (a b c : K) : (a + b) * c = a * c + b * c := by
  rw [Fin.mul_comm, scalar_distrib, Fin.mul_comm c a, Fin.mul_comm c b]

local instance : Std.Associative (α := K) (· + ·) := ⟨scalar_add_assoc⟩
local instance : Std.Commutative (α := K) (· + ·) := ⟨scalar_add_comm⟩

theorem add_comm (x y : F) : add x y = add y x := by
  apply Prod.ext <;> simp only [add] <;> ac_rfl

theorem add_assoc (x y z : F) : add (add x y) z = add x (add y z) := by
  apply Prod.ext <;> simp only [add] <;> ac_rfl

theorem add_zero (x : F) : add x (scalar 0) = x := by
  have test : ∀ a : K, a + 0 = a := by decide
  simp [add, scalar, test]

theorem add_neg (x : F) : add x (neg x) = scalar 0 := by
  have test : ∀ a : K, a + -a = 0 := by decide
  simp [add, neg, scalar, test]

theorem mul_comm (x y : F) : mul x y = mul y x := by
  apply Prod.ext <;> simp only [mul] <;> ac_rfl

theorem mul_assoc (x y z : F) : mul (mul x y) z = mul x (mul y z) := by
  apply Prod.ext <;> simp only [mul, scalar_distrib, scalar_distrib_right] <;> ac_rfl

theorem distrib (x y z : F) : mul x (add y z) = add (mul x y) (mul x z) := by
  apply Prod.ext <;> simp only [add, mul, scalar_distrib] <;> ac_rfl

theorem mul_one (x : F) : mul x (scalar 1) = x := by
  have test : ∀ a b : K, mul (a,b) (scalar 1) = (a,b) := by decide
  exact test x.1 x.2

theorem nontrivial : scalar 0 ≠ scalar 1 := by decide

theorem norm_zero_iff (x : F) : norm x = 0 ↔ x = scalar 0 := by
  have test : ∀ a b : K, norm (a,b) = 0 ↔ (a,b) = scalar 0 := by decide
  exact test x.1 x.2

theorem mul_inv (x : F) (h : x ≠ scalar 0) : mul x (inv x) = scalar 1 := by
  have test : ∀ a b : K, (a,b) ≠ scalar 0 → mul (a,b) (inv (a,b)) = scalar 1 := by decide
  exact test x.1 x.2 h

theorem scalar_add : ∀ a b : K, add (scalar a) (scalar b) = scalar (a+b) := by decide
theorem scalar_mul : ∀ a b : K, mul (scalar a) (scalar b) = scalar (a*b) := by decide

theorem scalar_injective {a b : K} (h : scalar a = scalar b) : a = b :=
  congrArg Prod.fst h

/-- The two choices of each square root account for every solution. -/
def root2 (b : Bool) : F := if b then scalar 4 else scalar 3
def root3 (b : Bool) : F := if b then (0,6) else (0,1)

theorem roots_two (x : F) :
    mul x x = scalar 2 ↔ x = root2 false ∨ x = root2 true := by
  have test : ∀ a b : K, mul (a,b) (a,b) = scalar 2 ↔
      (a,b) = root2 false ∨ (a,b) = root2 true := by decide
  exact test x.1 x.2

theorem roots_three (x : F) :
    mul x x = scalar 3 ↔ x = root3 false ∨ x = root3 true := by
  have test : ∀ a b : K, mul (a,b) (a,b) = scalar 3 ↔
      (a,b) = root3 false ∨ (a,b) = root3 true := by decide
  exact test x.1 x.2

def frob (z : F) : F := pow z 7

theorem seventh_power (z : F) : frob z = conj z := by
  have test : ∀ a b : K, frob (a,b) = conj (a,b) := by decide
  exact test z.1 z.2

theorem frob_scalar (a : K) : frob (scalar a) = scalar a := by
  rw [seventh_power]
  have hz : -(0:K) = 0 := by decide
  simp only [conj, scalar, hz]

theorem frob_twice (z : F) : frob (frob z) = z := by
  have nn : ∀ a : K, - -a = a := by decide
  simp only [seventh_power, conj, nn]

theorem frob_add (x y : F) : frob (add x y) = add (frob x) (frob y) := by
  have na : ∀ a b : K, -(a+b) = -a + -b := by decide
  simp only [seventh_power, conj, add, na]

theorem frob_mul (x y : F) : frob (mul x y) = mul (frob x) (frob y) := by
  have na : ∀ a b : K, -(a+b) = -a + -b := by decide
  have nl : ∀ a b : K, -a * b = -(a*b) := by decide
  have nr : ∀ a b : K, a * -b = -(a*b) := by decide
  have nn : ∀ a : K, - -a = a := by decide
  simp only [seventh_power, conj, mul, na, nl, nr, nn]

theorem frob_fixed (z : F) : frob z = z ↔ ∃ a : K, z = scalar a := by
  have fixed : ∀ b : K, -b = b → b = 0 := by decide
  constructor
  · intro h
    rw [seventh_power] at h
    exact ⟨z.1, Prod.ext rfl (fixed z.2 (congrArg Prod.snd h))⟩
  · rintro ⟨a, rfl⟩
    exact frob_scalar a

theorem frob_root2 : ∀ b : Bool, frob (root2 b) = root2 b := by decide
theorem frob_root3 : ∀ b : Bool, frob (root3 b) = root3 (!b) := by decide

theorem root_signs (b : Bool) :
    root2 (!b) = neg (root2 b) ∧ root3 (!b) = neg (root3 b) := by
  cases b <;> decide

/-- No choice of square roots is omitted. -/
def RootPair (p : F × F) : Prop :=
  mul p.1 p.1 = scalar 2 ∧ mul p.2 p.2 = scalar 3

def encode (s : State) : F × F := (root2 (row s), root3 (col s))

def decode (p : F × F) : State :=
  (decide (p.1 = root2 true), decide (p.2 = root3 true))

theorem encode_roots (s : State) : RootPair (encode s) := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> unfold RootPair <;> decide

theorem decode_encode (s : State) : decode (encode s) = s := by
  rcases s with ⟨a,b⟩
  cases a <;> cases b <;> decide

theorem encode_injective {s t : State} (h : encode s = encode t) : s = t := by
  have h' := congrArg decode h
  rwa [decode_encode, decode_encode] at h'

theorem encode_decode {p : F × F} (h : RootPair p) : encode (decode p) = p := by
  rcases p with ⟨x,y⟩
  obtain ⟨hx,hy⟩ := h
  rcases (roots_two x).mp hx with rfl | rfl <;>
    rcases (roots_three y).mp hy with rfl | rfl <;> decide

theorem all_pairs (p : F × F) : RootPair p ↔ ∃ s : State, encode s = p := by
  constructor
  · intro h
    exact ⟨decode p, encode_decode h⟩
  · rintro ⟨s,rfl⟩
    exact encode_roots s

def pairStep (p : F × F) : F × F := (frob p.1, frob p.2)

/-- The power map and the physical update act identically via encoding. -/
theorem conjugacy (s : State) : pairStep (encode s) = encode (step s) := by
  simp only [pairStep, encode, row, col, step, frob_root2, frob_root3]

theorem all_steps (n : Nat) (s : State) :
    iter pairStep n (encode s) = encode (iter step n s) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [iter, ih, conjugacy, iter]

theorem read_all_steps (n : Nat) {p : F × F} (hp : RootPair p) :
    decode (iter pairStep n p) = iter step n (decode p) := by
  obtain ⟨s,rfl⟩ := (all_pairs p).mp hp
  rw [all_steps, decode_encode, decode_encode]

end R2D.Addendum259.FF
