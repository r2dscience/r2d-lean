import Std

/-!
# The switch tables and their local maps

A word lists the states of the switches. A partial assignment lists fixed
bits and free positions. Every result applies to arbitrary lengths unless
the statement specifies eight. The tables have nonnegative integer entries.
Signed arithmetic enters in comparing them. The local maps are exhibited
over the integers with a positive output multiplier, so one may clear the
multiplier by rescaling a single site over the rationals.
-/

namespace R2DSpectral.Switches

abbrev Table := List Bool → Int
abbrev Pattern := List (Option Bool)

/-- Product of the same one-site vector at all sites of a word. -/
def pureEntry (v : Bool → Int) : Table
  | [] => 1
  | b :: xs => v b * pureEntry v xs

def sign (b : Bool) : Int := if b then -1 else 1
def parity : Table := pureEntry sign
def A : Table := fun _ => 2
def B : Table := fun xs => 2 + parity xs

/-- Count all completions of a partial assignment, summing over free bits. -/
def marginal (f : Table) : Pattern → Int
  | [] => f []
  | some b :: p => marginal (fun xs => f (b :: xs)) p
  | none :: p => marginal (fun xs => f (false :: xs)) p +
                 marginal (fun xs => f (true :: xs)) p

def free : Pattern → Nat
  | [] => 0
  | some _ :: p => free p
  | none :: p => free p + 1

theorem parity_values (xs : List Bool) : parity xs = 1 ∨ parity xs = -1 := by
  induction xs with
  | nil => exact Or.inl rfl
  | cons b xs ih =>
    change sign b * parity xs = 1 ∨ sign b * parity xs = -1
    rcases ih with h | h <;> rw [h] <;> cases b <;> decide

theorem identical_support (xs : List Bool) : 0 < A xs ∧ 0 < B xs := by
  unfold A B
  rcases parity_values xs with h | h <;> omega

theorem marginal_add (f g : Table) (p : Pattern) :
    marginal (fun xs => f xs + g xs) p = marginal f p + marginal g p := by
  induction p generalizing f g with
  | nil => rfl
  | cons u p ih =>
    cases u with
    | some b => exact ih (fun xs => f (b :: xs)) (fun xs => g (b :: xs))
    | none =>
      simp only [marginal]
      rw [ih (fun xs => f (false :: xs)) (fun xs => g (false :: xs)),
          ih (fun xs => f (true :: xs)) (fun xs => g (true :: xs))]
      omega

theorem marginal_scale (k : Int) (f : Table) (p : Pattern) :
    marginal (fun xs => k * f xs) p = k * marginal f p := by
  induction p generalizing f with
  | nil => rfl
  | cons u p ih =>
    cases u with
    | some b => exact ih (fun xs => f (b :: xs))
    | none =>
      simp only [marginal]
      rw [ih (fun xs => f (false :: xs)), ih (fun xs => f (true :: xs)), Int.mul_add]

theorem marginal_constant (k : Int) (p : Pattern) :
    marginal (fun _ => k) p = k * 2 ^ free p := by
  induction p with
  | nil => simp [free, marginal]
  | cons u p ih =>
    cases u with
    | some _ => exact ih
    | none =>
      simp only [marginal, free, ih, Int.pow_succ, ← Int.mul_assoc]
      omega

/-- One unread switch is enough to cancel the full signed contrast. -/
theorem parity_cancels (p : Pattern) (h : none ∈ p) : marginal parity p = 0 := by
  induction p with
  | nil => simp at h
  | cons u p ih =>
    cases u with
    | some b =>
      change marginal (fun xs => sign b * parity xs) p = 0
      rw [marginal_scale, ih (by simpa using h), Int.mul_zero]
    | none =>
      change marginal (fun xs => sign false * parity xs) p +
        marginal (fun xs => sign true * parity xs) p = 0
      rw [marginal_scale, marginal_scale]
      simp [sign] <;> omega

theorem proper_marginals (p : Pattern) (h : none ∈ p) :
    marginal A p = 2 * 2 ^ free p ∧ marginal B p = marginal A p := by
  refine ⟨marginal_constant 2 p, ?_⟩
  change marginal (fun xs => A xs + parity xs) p = _
  rw [marginal_add, parity_cancels p h, Int.add_zero]

theorem all_free (n : Nat) : free (List.replicate n none) = n := by
  induction n with
  | zero => rfl
  | succ n ih => simp [List.replicate_succ, free, ih]

theorem contrast (n : Nat) :
    let p := List.replicate (n+1) none
    marginal (fun xs => parity xs * A xs) p = 0 ∧
    marginal (fun xs => parity xs * B xs) p = 2 ^ (n+1) := by
  intro p
  have hp : none ∈ p := by simp [p, List.replicate_succ]
  have hc := parity_cancels p hp
  have ha : (fun xs => parity xs * A xs) = (fun xs => 2 * parity xs) := by
    funext xs; exact Int.mul_comm _ _
  have hb : (fun xs => parity xs * B xs) = (fun xs => 2 * parity xs + 1) := by
    funext xs
    unfold B
    rcases parity_values xs with h | h <;> rw [h] <;> decide
  rw [ha, hb, marginal_add (fun xs => 2 * parity xs) (fun _ => 1), marginal_scale,
      hc, marginal_constant]
  simp [p, all_free]

theorem eight_switch_counts :
    let p := List.replicate 8 none
    marginal A p = 512 ∧ marginal B p = 512 ∧
    marginal (fun xs => parity xs * A xs) p = 0 ∧
    marginal (fun xs => parity xs * B xs) p = 256 := by
  intro p
  obtain ⟨ha, hb⟩ := proper_marginals p (by simp [p, List.replicate_succ])
  rw [hb, ha, all_free]
  exact ⟨by decide, by decide, contrast 7⟩


/-! ## Counting assignments without repetition -/

/-- All partial assignments, including the complete ones. -/
def assignments : Nat → List Pattern
  | 0 => [[]]
  | n+1 =>
    let ps := assignments n
    ps.map (none :: ·) ++ ps.map (some false :: ·) ++ ps.map (some true :: ·)

def properAssignments (n : Nat) : List Pattern :=
  (assignments n).filter (fun p => p.contains none)

theorem mem_assignments (p : Pattern) (n : Nat) :
    p ∈ assignments n ↔ p.length = n := by
  induction n generalizing p with
  | zero => simp [assignments]
  | succ n ih =>
    cases p with
    | nil => simp [assignments]
    | cons u p =>
      cases u with
      | none => simp [assignments, ih]
      | some b => cases b <;> simp [assignments, ih]

theorem mem_proper (p : Pattern) (n : Nat) :
    p ∈ properAssignments n ↔ p.length = n ∧ none ∈ p := by
  simp [properAssignments, mem_assignments]

theorem assignments_nodup (n : Nat) : (assignments n).Nodup := by
  induction n with
  | zero => simp [assignments]
  | succ n ih =>
    simp [assignments, List.Nodup, List.pairwise_append, List.pairwise_map, List.mem_map] at *
    refine ⟨ih, ?_⟩
    intro a _ b hb
    rcases hb with ⟨s, _, rfl⟩ | ⟨s, _, rfl⟩ <;> simp

theorem proper_nodup (n : Nat) : (properAssignments n).Nodup := by
  exact List.Pairwise.filter _ (assignments_nodup n)

theorem count_assignments (n : Nat) : (assignments n).length = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [assignments, List.length_append, List.length_map, ih, Nat.pow_succ]
    omega

theorem count_proper (n : Nat) : (properAssignments n).length + 2 ^ n = 3 ^ n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold properAssignments at *
    have h0 : (fun p : Pattern => (none :: p).contains none) = fun _ => true := by
      funext p; simp
    have h1 (b : Bool) : (fun p : Pattern => (some b :: p).contains none) =
        fun p => p.contains none := by
      funext p; simp
    have hall : (assignments n).filter (fun _ => true) = assignments n := by
      exact List.filter_eq_self.mpr (by simp)
    simp only [assignments, List.filter_append, List.filter_map, List.length_append,
      List.length_map, Function.comp_def, h0, h1, hall, count_assignments, Nat.pow_succ]
    omega

theorem eight_proper_assignments :
    (properAssignments 8).length = 6305 ∧ (properAssignments 8).Nodup ∧
    ∀ p ∈ properAssignments 8, marginal A p = marginal B p := by
  have h := count_proper 8
  refine ⟨by omega, proper_nodup 8, ?_⟩
  intro p hp
  exact (proper_marginals p ((mem_proper p 8).mp hp).2).2.symm

/-! ## Local linear maps, evaluated entry by entry -/

abbrev Matrix := Bool → Bool → Int

/-- For matching lengths, this is the tensor product of the listed matrices
applied to the table. Each output bit is a row, each input bit a column.
The zero cases make the function total on words of other lengths. -/
def applyLocal : List Matrix → Table → Table
  | [], f, [] => f []
  | M :: ms, f, y :: ys =>
      M y false * applyLocal ms (fun xs => f (false :: xs)) ys +
      M y true  * applyLocal ms (fun xs => f (true :: xs)) ys
  | _, _, _ => 0

theorem apply_add (ms : List Matrix) (f g : Table) (ys : List Bool) :
    applyLocal ms (fun xs => f xs + g xs) ys = applyLocal ms f ys + applyLocal ms g ys := by
  induction ms generalizing f g ys with
  | nil => cases ys <;> rfl
  | cons M ms ih =>
    cases ys with
    | nil => rfl
    | cons y ys =>
      simp only [applyLocal]
      rw [ih (fun xs => f (false :: xs)) (fun xs => g (false :: xs)),
          ih (fun xs => f (true :: xs)) (fun xs => g (true :: xs))]
      simp only [Int.mul_add]
      omega

theorem apply_scale (ms : List Matrix) (k : Int) (f : Table) (ys : List Bool) :
    applyLocal ms (fun xs => k * f xs) ys = k * applyLocal ms f ys := by
  induction ms generalizing f ys with
  | nil => cases ys <;> simp [applyLocal]
  | cons M ms ih =>
    cases ys with
    | nil => simp [applyLocal]
    | cons y ys =>
      simp only [applyLocal]
      rw [ih (fun xs => f (false :: xs)), ih (fun xs => f (true :: xs))]
      rw [Int.mul_left_comm (M y false) k, Int.mul_left_comm (M y true) k, Int.mul_add]

def row (M : Matrix) (v : Bool → Int) (b : Bool) : Int :=
  M b false * v false + M b true * v true

theorem apply_pure_head (M : Matrix) (ms : List Matrix) (v : Bool → Int)
    (y : Bool) (ys : List Bool) :
    applyLocal (M :: ms) (pureEntry v) (y :: ys) =
    row M v y * applyLocal ms (pureEntry v) ys := by
  simp only [applyLocal, pureEntry, row, apply_scale, Int.add_mul, Int.mul_assoc]

theorem apply_power (M : Matrix) (v w : Bool → Int) (k : Int)
    (h : ∀ b, row M v b = k * w b) (ys : List Bool) :
    applyLocal (List.replicate ys.length M) (pureEntry v) ys =
    k ^ ys.length * pureEntry w ys := by
  induction ys with
  | nil => rfl
  | cons y ys ih =>
    simp only [List.length_cons, List.replicate_succ, apply_pure_head, h, ih,
      Int.pow_succ, pureEntry, Int.mul_comm, Int.mul_left_comm, Int.mul_assoc]

def unit (b y : Bool) : Int := if b = y then 1 else 0
def ones : Bool → Int := fun _ => 1

/-- A single surviving coordinate, padded with one unused coordinate. -/
def D1 : Table := pureEntry (unit false)
/-- A common binary index at every site. -/
def D2 : Table := fun xs => D1 xs + pureEntry (unit true) xs

def H : Matrix := fun y b => if b then sign y else 1
def firstForward : Matrix := fun y b => if b then sign y else 2
def firstReverse : Matrix := fun y b => if y then 2 * sign b else 1

theorem ones_entry (xs : List Bool) : pureEntry ones xs = 1 := by
  induction xs with
  | nil => rfl
  | cons b xs ih => simp [pureEntry, ones, ih]

private theorem pow_one_base (n : Nat) : (1 : Int) ^ n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [Int.pow_succ, ih, Int.one_mul]

theorem forward_single (y : Bool) (ys : List Bool) :
    applyLocal (firstForward :: List.replicate ys.length H) D1 (y :: ys) = A (y :: ys) := by
  have h : ∀ b, row H (unit false) b = 1 * ones b := by decide
  rw [D1, apply_pure_head, apply_power H _ _ _ h, ones_entry]
  have h' : row firstForward (unit false) y = 2 := by cases y <;> decide
  simp [h', A, pow_one_base]

theorem forward_binary (y : Bool) (ys : List Bool) :
    applyLocal (firstForward :: List.replicate ys.length H) D2 (y :: ys) = B (y :: ys) := by
  have h : ∀ b, row H (unit true) b = 1 * sign b := by decide
  unfold D2
  rw [apply_add, forward_single, apply_pure_head, apply_power H _ _ _ h]
  have h' : row firstForward (unit true) y = sign y := by cases y <;> decide
  simp [h', A, B, parity, pureEntry, pow_one_base]


theorem reverse_single (y : Bool) (ys : List Bool) :
    applyLocal (firstReverse :: List.replicate ys.length H) A (y :: ys) =
    (4 * 2 ^ ys.length) * D1 (y :: ys) := by
  have a : A = fun xs => 2 * pureEntry ones xs := by funext xs; simp [ones_entry, A]
  have h : ∀ b, row H ones b = 2 * unit false b := by decide
  have h' : row firstReverse ones y = 2 * unit false y := by cases y <;> decide
  rw [a, apply_scale, apply_pure_head, apply_power H _ _ _ h, h', D1, pureEntry]
  cases y <;> simp [unit, Int.mul_assoc] <;> omega

theorem reverse_binary (y : Bool) (ys : List Bool) :
    applyLocal (firstReverse :: List.replicate ys.length H) B (y :: ys) =
    (4 * 2 ^ ys.length) * D2 (y :: ys) := by
  have h : ∀ b, row H sign b = 2 * unit true b := by decide
  have h' : row firstReverse sign y = 4 * unit true y := by cases y <;> decide
  change applyLocal _ (fun xs => A xs + pureEntry sign xs) _ = _
  rw [apply_add, reverse_single, apply_pure_head, apply_power H _ _ _ h, h']
  unfold D2
  rw [Int.mul_add, pureEntry]
  cases y <;> simp [unit, Int.mul_assoc]


/-- The local maps produce a common positive integer multiple of the target,
independent of the output word. Only the length-n slice is considered. -/
def Supplies (n : Nat) (f g : Table) : Prop :=
  ∃ (ms : List Matrix) (k : Int), ms.length = n ∧ 0 < k ∧
    ∀ ys : List Bool, ys.length = n → applyLocal ms f ys = k * g ys

def Equivalent (n : Nat) (f g : Table) : Prop :=
  Supplies n f g ∧ Supplies n g f

private theorem package_maps (n : Nat) (f d : Table)
    (hf : ∀ y ys, applyLocal (firstForward :: List.replicate ys.length H) d (y :: ys) =
      f (y :: ys))
    (hr : ∀ y ys, applyLocal (firstReverse :: List.replicate ys.length H) f (y :: ys) =
      (4 * 2 ^ ys.length) * d (y :: ys)) :
    Equivalent (n+1) f d := by
  constructor
  · refine ⟨firstReverse :: List.replicate n H, 4 * 2 ^ n, by simp,
      Int.mul_pos (by decide) (Int.pow_pos (by decide)), ?_⟩
    intro ws hw
    cases ws with
    | nil => simp at hw
    | cons y ys =>
      have e : ys.length = n := by simpa using hw
      rw [← e]
      exact hr y ys
  · refine ⟨firstForward :: List.replicate n H, 1, by simp, by decide, ?_⟩
    intro ws hw
    cases ws with
    | nil => simp at hw
    | cons y ys =>
      have e : ys.length = n := by simpa using hw
      rw [← e, Int.one_mul]
      exact hf y ys

theorem diagonal_equivalences (n : Nat) :
    Equivalent (n+1) A D1 ∧ Equivalent (n+1) B D2 :=
  ⟨package_maps n A D1 forward_single reverse_single,
    package_maps n B D2 forward_binary reverse_binary⟩

/-- The numerical consequence assumes invariance under the exhibited class
of two-way local maps. The geometry fixing the values on D1 and D2 is external. -/
theorem spectral_values {V : Type} (n : Nat) (value : Table → V) (zero width : V)
    (invariant : ∀ f g, Equivalent (n+1) f g → value f = value g)
    (simple : value D1 = zero) (shared : value D2 = width) :
    value A = zero ∧ value B = width := by
  obtain ⟨h₁, h₂⟩ := diagonal_equivalences n
  exact ⟨(invariant _ _ h₁).trans simple, (invariant _ _ h₂).trans shared⟩

/-- Even knowing every proper marginal does not determine such a reading. -/
theorem eight_switch_separation {V : Type} (value : Table → V)
    (invariant : ∀ f g, Equivalent 8 f g → value f = value g)
    (distinct : value D1 ≠ value D2) :
    (∀ p : Pattern, p.length = 8 → none ∈ p → marginal A p = marginal B p) ∧
    value A ≠ value B := by
  obtain ⟨ha, hb⟩ := spectral_values 7 value _ _ invariant rfl rfl
  exact ⟨fun p _ h => (proper_marginals p h).2.symm, by rwa [ha, hb]⟩

end R2DSpectral.Switches

