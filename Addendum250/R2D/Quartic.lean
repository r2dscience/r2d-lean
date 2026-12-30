import Std

/-!
# Addendum 250. Quartic roots and their pairs

The formal setting is the multiplication on the nonzero elements of a field.
Use a fourth root a of 2, a primitive fourth root i of unity and the elementary
field property that equal squares have equal or opposite roots. All are
explicit premises. We prove that the four positions and their two pairs
exhaust the corresponding roots. A power map fixing 2 acts by an affine
permutation for odd exponents.

For Frobenius the intended setting is an algebraic closure of the field of
odd prime order p. Identifying its pth-power fixed points with the prime field
is the usual finite-field theorem. No construction of that field is assumed
by the Lean kernel. At 17 and 73 we compute the prime-field roots directly.
-/

namespace R2D.Quartic
universe u

def affine (p : Nat) (b k : Fin 4) : Fin 4 :=
  ⟨(b.val + p * k.val) % 4, Nat.mod_lt _ (by decide)⟩

def onPairs (p : Nat) (b : Fin 4) (j : Fin 2) : Fin 2 :=
  ⟨(b.val + p * j.val) % 2, Nat.mod_lt _ (by decide)⟩

def pair (k : Fin 4) : Fin 2 := ⟨k.val % 2, Nat.mod_lt _ (by decide)⟩

theorem affine_pairs (p : Nat) (b k : Fin 4) :
    pair (affine p b k) = onPairs p b (pair k) := by
  apply Fin.ext
  change ((b.val + p * k.val) % 4) % 2 = (b.val + p * (k.val % 2)) % 2
  rw [Nat.mod_mod_of_dvd _ (by decide : 2 ∣ 4), Nat.add_mod, Nat.mul_mod,
      Nat.add_mod b.val (p * (k.val % 2)), Nat.mul_mod p (k.val % 2), Nat.mod_mod]

theorem pair_onto (j : Fin 2) : ∃ k, pair k = j := by
  exact ⟨⟨j.val, by omega⟩,Fin.ext (Nat.mod_eq_of_lt j.isLt)⟩

structure System (α : Type u) where
  op : α → α → α
  one : α
  leftId : ∀ x, op one x = x
  assoc : ∀ x y z, op (op x y) z = op x (op y z)
  comm : ∀ x y, op x y = op y x
  cancel : ∀ x y z, op x y = op x z → y = z

variable {α : Type u} (M : System α)
local infixl:70 " ⋆ " => M.op

def power (x : α) : Nat → α
  | 0 => M.one
  | n+1 => power x n ⋆ x

theorem rightId (x : α) : x ⋆ M.one = x := by rw [M.comm, M.leftId]

theorem power_one (x : α) : power M x 1 = x := M.leftId x

theorem power_two (x : α) : power M x 2 = x ⋆ x :=
  congrArg (fun t => t ⋆ x) (power_one M x)

theorem power_add (x : α) (m n : Nat) :
    power M x (m+n) = power M x m ⋆ power M x n := by
  induction n with
  | zero => exact (rightId M _).symm
  | succ n ih => rw [Nat.add_succ, power, ih, M.assoc, power]

theorem power_mul (x : α) (m n : Nat) :
    power M x (m*n) = power M (power M x m) n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Nat.mul_succ, power_add, ih, power]

theorem power_commute (x : α) (m n : Nat) :
    power M (power M x m) n = power M (power M x n) m := by
  rw [← power_mul, Nat.mul_comm, power_mul]

theorem power_product (x y : α) (n : Nat) :
    power M (x ⋆ y) n = power M x n ⋆ power M y n := by
  induction n with
  | zero => exact (M.leftId _).symm
  | succ n ih =>
    rw [power, ih, power, power, M.assoc, M.assoc (power M x n) x,
      ← M.assoc (power M y n) x, M.comm (power M y n) x, M.assoc x]

theorem power_one_base (n : Nat) : power M M.one n = M.one := by
  induction n with
  | zero => rfl
  | succ n ih => rw [power, ih, M.leftId]

/-- In a field of odd characteristic, i² is the negative of the identity.
    The last hypothesis expresses the factorization of x² - y². -/
structure Frame where
  two : α
  a : α
  i : α
  i4 : power M i 4 = M.one
  i2ne : power M i 2 ≠ M.one
  quartic : power M a 4 = two
  split : ∀ x y, power M x 2 = power M y 2 → x = y ∨ x = y ⋆ power M i 2

variable {M}
namespace Frame
variable (F : Frame M)

/-- The four prospective positions on the roots. -/
def x (k : Fin 4) := F.a ⋆ power M F.i k.val

/-- Their projected pairs. -/
def y (j : Fin 2) := power M F.a 2 ⋆ power M F.i (j.val*2)

theorem reduce (k : Nat) : power M F.i k = power M F.i (k%4) := by
  calc
    _ = power M F.i (k%4 + 4*(k/4)) := congrArg _ (Nat.mod_add_div k 4).symm
    _ = _ := by rw [power_add, power_mul, F.i4, power_one_base, rightId]

theorem i_ne : F.i ≠ M.one := by
  intro h
  exact F.i2ne (by rw [h, power_one_base])

theorem nonreturn {k : Nat} (pos : 0 < k) (lt : k < 4) : power M F.i k ≠ M.one := by
  have tr : k = 1 ∨ k = 2 ∨ k = 3 := by omega
  rcases tr with rfl|rfl|rfl
  · rw [power_one]; exact F.i_ne
  · exact F.i2ne
  · intro h
    have h4 := F.i4
    rw [power, h, M.leftId] at h4
    exact F.i_ne h4

theorem distinct_powers {k j : Nat} (h : j < 4) (lt : k < j) :
    power M F.i k ≠ power M F.i j := by
  intro e
  have he : power M F.i k ⋆ M.one = power M F.i k ⋆ power M F.i (j-k) := by
    rw [rightId, ← power_add, Nat.add_sub_of_le (by omega : k ≤ j), e]
  exact F.nonreturn (by omega : 0 < j-k) (by omega) (M.cancel _ _ _ he).symm

theorem x_injective {k j : Fin 4} (e : F.x k = F.x j) : k = j := by
  have he := M.cancel _ _ _ e
  rcases Nat.lt_trichotomy k.val j.val with lt|eq|gt
  · exact False.elim (F.distinct_powers j.isLt lt he)
  · exact Fin.ext eq
  · exact False.elim (F.distinct_powers k.isLt gt he.symm)

theorem y_injective {k j : Fin 2} (e : F.y k = F.y j) : k = j := by
  have he := M.cancel _ _ _ e
  rcases Nat.lt_trichotomy k.val j.val with lt|eq|gt
  · exact False.elim (F.distinct_powers (by omega : j.val*2 < 4)
      (by omega : k.val*2 < j.val*2) he)
  · exact Fin.ext eq
  · exact False.elim (F.distinct_powers (by omega : k.val*2 < 4)
      (by omega : j.val*2 < k.val*2) he.symm)

theorem square_position (k : Fin 4) : power M (F.x k) 2 = F.y (pair k) := by
  unfold x y
  rw [power_product, ← power_mul, F.reduce (k.val*2), Nat.mul_mod_mul_right 2 k.val 2]
  rfl

theorem same_square_iff (k j : Fin 4) :
    power M (F.x k) 2 = power M (F.x j) 2 ↔ pair k = pair j := by
  rw [F.square_position, F.square_position]
  exact ⟨F.y_injective, congrArg F.y⟩


theorem x_opposite (k : Fin 4) :
    F.x ⟨(k.val+2)%4, Nat.mod_lt _ (by decide)⟩ = F.x k ⋆ power M F.i 2 := by
  change F.a ⋆ power M F.i ((k.val+2)%4) = (F.a ⋆ power M F.i k.val) ⋆ power M F.i 2
  rw [← F.reduce, power_add, M.assoc]

theorem y_square (j : Fin 2) : power M (F.y j) 2 = F.two := by
  unfold y
  rw [power_product, ← power_mul, ← power_mul, Nat.mul_assoc, Nat.mul_comm j.val,
      power_mul M F.i, F.i4, power_one_base, rightId]
  exact F.quartic

theorem squares (t : α) : power M t 2 = F.two ↔ ∃ j : Fin 2, t = F.y j := by
  constructor
  · intro h
    have h' : power M t 2 = power M (power M F.a 2) 2 := by
      rw [← power_mul]; exact h.trans F.quartic.symm
    rcases F.split t _ h' with he | he
    · exact ⟨0,he.trans (rightId M _).symm⟩
    · exact ⟨1,he⟩
  · rintro ⟨j,rfl⟩
    exact F.y_square j

theorem x_fourth (k : Fin 4) : power M (F.x k) 4 = F.two := by
  change power M (F.x k) (2*2) = F.two
  rw [power_mul, F.square_position, F.y_square]

theorem quartics (t : α) : power M t 4 = F.two ↔ ∃ k : Fin 4, t = F.x k := by
  constructor
  · intro h
    have h' : power M (power M t 2) 2 = F.two := by
      rw [← power_mul]; exact h
    obtain ⟨j,hj⟩ := (F.squares _).mp h'
    obtain ⟨k,rfl⟩ := pair_onto j
    rw [← F.square_position] at hj
    rcases F.split t _ hj with he|he
    · exact ⟨k,he⟩
    · exact ⟨_,he.trans (F.x_opposite k).symm⟩
  · rintro ⟨k,rfl⟩
    exact F.x_fourth k

/-- A single coordinate gives the offset for all four positions. -/
theorem affine_law (p : Nat) (b : Fin 4) (h : power M F.a p = F.x b)
    (k : Fin 4) : power M (F.x k) p = F.x (affine p b k) := by
  rw [x, power_product, h]
  change (F.a ⋆ power M F.i b.val) ⋆ power M (power M F.i k.val) p =
    F.a ⋆ power M F.i ((b.val + p * k.val)%4)
  rw [← power_mul, Nat.mul_comm k.val p, M.assoc, ← power_add, ← F.reduce]

theorem induced_law (p : Nat) (b : Fin 4) (h : power M F.a p = F.x b)
    (j : Fin 2) : power M (F.y j) p = F.y (onPairs p b j) := by
  obtain ⟨k,rfl⟩ := pair_onto j
  rw [← F.square_position, power_commute, F.affine_law p b h,
    F.square_position, affine_pairs]

theorem offset (p : Nat) (hp : power M F.two p = F.two) :
    ∃ b : Fin 4, power M F.a p = F.x b := by
  apply (F.quartics _).mp
  rw [power_commute, F.quartic, hp]

theorem actions (p : Nat) (hp : power M F.two p = F.two) :
    ∃ b : Fin 4, (∀ k : Fin 4, power M (F.x k) p = F.x (affine p b k)) ∧
      (∀ j : Fin 2, power M (F.y j) p = F.y (onPairs p b j)) := by
  obtain ⟨b,h⟩ := F.offset p hp
  exact ⟨b,F.affine_law p b h,F.induced_law p b h⟩

theorem fixed_actions (p : Nat) (hp : power M F.two p = F.two) :
    ∃ b : Fin 4, (∀ k : Fin 4, power M (F.x k) p = F.x k ↔ affine p b k = k) ∧
      (∀ j : Fin 2, power M (F.y j) p = F.y j ↔ onPairs p b j = j) := by
  obtain ⟨b,hk,hj⟩ := F.actions p hp
  exact ⟨b,fun k => by rw [hk k]; exact ⟨F.x_injective,congrArg F.x⟩,
    fun j => by rw [hj j]; exact ⟨F.y_injective,congrArg F.y⟩⟩

end Frame


/-- Enumerate all prime-field candidates by their unique least residues. -/
def roots (p d : Nat) : List Nat :=
  (List.range p).filter fun r => r ^ d % p == 2 % p

def rootCounts (p : Nat) : Int := ((roots p 4).length : Int) - ((roots p 2).length : Int)

theorem mem_roots (p d r : Nat) :
    r ∈ roots p d ↔ r < p ∧ r ^ d % p = 2 % p := by
  simp [roots]

theorem roots_nodup (p d : Nat) : (roots p d).Nodup :=
  List.Nodup.sublist List.filter_sublist List.nodup_range

def primeTest (p : Nat) : Bool :=
  decide (1 < p) && (List.range p).all (fun d => decide (1 < d) == false || p % d != 0)

theorem primeTest_correct (p : Nat) (h : primeTest p = true) :
    1 < p ∧ ∀ d : Nat, d ∣ p → d = 1 ∨ d = p := by
  unfold primeTest at h
  obtain ⟨h1,h2⟩ := Bool.and_eq_true_iff.mp h
  have pos := of_decide_eq_true h1
  refine ⟨pos,?_⟩
  intro d hd
  have dp := Nat.le_of_dvd (show 0 < p by omega) hd
  have pd := Nat.pos_of_dvd_of_pos hd (by omega)
  by_cases eq : d = p
  · exact Or.inr eq
  have m := List.all_eq_true.mp h2 d (List.mem_range.mpr (by omega))
  simp [Nat.mod_eq_zero_of_dvd hd] at m
  omega

theorem prime17 : 1 < 17 ∧ ∀ d : Nat, d ∣ 17 → d = 1 ∨ d = 17 :=
  primeTest_correct 17 (by decide)

theorem prime73 : 1 < 73 ∧ ∀ d : Nat, d ∣ 73 → d = 1 ∨ d = 73 :=
  primeTest_correct 73 (by decide)

theorem roots17 : roots 17 4 = [] ∧ roots 17 2 = [6,11] := by decide
theorem roots73 : roots 73 4 = [18,25,48,55] ∧ roots 73 2 = [32,41] := by decide

theorem counts17 : rootCounts 17 = -2 := by
  rw [rootCounts, roots17.1, roots17.2]; rfl

theorem counts73 : rootCounts 73 = 2 := by
  rw [rootCounts, roots73.1, roots73.2]; rfl

theorem same_slope_distinct_counts :
    17 % 4 = 73 % 4 ∧ rootCounts 17 ≠ rootCounts 73 := by
  rw [counts17, counts73]; decide

end R2D.Quartic

