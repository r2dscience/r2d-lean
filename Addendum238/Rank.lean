/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Returns
import TransferCount

/-!
From the vector returns to the occupancy classification.

The scalar multiplications of an ambient vector space are represented by
a family of additive maps. Only the dimension tests for nonzero sectors
and sectors of dimension at most one are needed. They are stated as
hypotheses, as are the grading, cancellation and local transfer laws.
No count inequality or determinant condition is assumed.
-/
namespace R2D.Addendum238.Rank

open R2D.Addendum238.Returns R2D.Addendum238.TransferCount

universe u
variable {V : Type u} [Space V] {d : Nat → Nat}

/-- Two proportional columns have equal cross products. Represent the scalar
taking the second column to the first by an additive endomorphism S. -/
theorem proportional_cross {p : Nat} {v u w : V} {P Q S : V → V}
    (faithful : ∀ m n, copies m v = copies n v → m = n)
    (pu : P u = copies (2*(p-1)) v) (pw : P w = copies (p-1) v)
    (qu : Q u = copies (p-1) v) (qw : Q w = copies p v)
    (add : Additive S) (sp : ∀ z, P (S z) = S (P z)) (sq : ∀ z, Q (S z) = S (Q z))
    (line : S w = u) : Cross p := by
  have first : copies (2*(p-1)) v = copies (p-1) (S v) := by
    rw [← pu, ← line, sp, pw, add.map_copies]
  have second : copies (p-1) v = copies p (S v) := by
    rw [← qu, ← line, sq, qw, add.map_copies]
  unfold Cross
  apply faithful
  rw [Nat.mul_comm (2*(p-1)) p, ← mul_copies, first, mul_copies,
      Nat.mul_comm p (p-1), ← mul_copies, ← second, mul_copies]

/-- The isolated-mode comparison. The product dimension is used through
two elementary consequences: existence of a nonzero vector and the test
for all vectors to be multiples of each nonzero one. -/
structure Modes (V : Type u) [Space V] (d : Nat → Nat) where
  vacuum : d 0 = 1
  single : d 1 = 1
  grade : Nat → Nat → Nat → V → Prop
  scalar : (V → V) → Prop
  X : V → V
  x : V → V
  available : ∀ a b c, 0 < d a * d b * d c ↔ ∃ v, grade a b c v ∧ v ≠ 0
  small : ∀ a b c, d a * d b * d c ≤ 1 ↔
    ∀ u w, grade a b c u → grade a b c w → w ≠ 0 → ∃ S, scalar S ∧ S w = u
  scalar_add : ∀ S, scalar S → Additive S
  commutes_x : ∀ S, scalar S → ∀ z, x (S z) = S (x z)
  addX : Additive X
  addx : Additive x
  moves : ∀ n z, grade (n+1) 0 0 z → grade n 1 0 (X z)
  empty : ∀ n z, grade (n+1) 0 0 z → x z = 0
  balance : ∀ n z, grade (n+1) 0 0 z → Balance X x (n+1) z
  cancel : ∀ n (v w : V), copies (n+1) v = copies (n+1) w → v = w

/-- On the isolated upper occupation, reversing the first transfer
returns m copies of the input. -/
theorem isolated_return (M : Modes V d) (n : Nat) {v : V}
    (hv : M.grade (n+1) 0 0 v) : M.x (M.X v) = copies (n+1) v :=
  reverse_forward (M.balance n v hv) M.addX (M.empty n v hv)

theorem copies_zero (n : Nat) : copies n (0 : V) = 0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [copies, ih, Space.zero_add]

theorem isolated_nonzero (M : Modes V d) (n : Nat) {v : V}
    (hv : M.grade (n+1) 0 0 v) (nz : v ≠ 0) : M.x (M.X v) ≠ 0 := by
  intro h
  apply nz
  apply M.cancel n
  rw [← isolated_return M n hv, h, copies_zero]

/-- If the destination has at most one direction, all source vectors
are proportional to any chosen nonzero source vector. Apply x to a
proportionality of images and cancel n+1 to recover it at the source. -/
theorem dimension_step (M : Modes V d) (n : Nat) (bound : d n ≤ 1) :
    d (n+1) ≤ d n := by
  have dst : d n * d 1 * d 0 ≤ 1 := by simpa only [M.vacuum, M.single, Nat.mul_one]
  have one : d (n+1) * d 0 * d 0 ≤ 1 := by
    apply (M.small (n+1) 0 0).mpr
    intro u w hu hw nz
    have nonzero : M.X w ≠ 0 := by
      intro h
      exact isolated_nonzero M n hw nz (by rw [h, M.addx.map_zero])
    obtain ⟨S,hS,eq⟩ := (M.small n 1 0).mp dst _ _ (M.moves n u hu) (M.moves n w hw) nonzero
    refine ⟨S,hS,M.cancel n _ _ ?_⟩
    rw [← (M.scalar_add S hS).map_copies, ← isolated_return M n hw,
        ← M.commutes_x S hS, eq, isolated_return M n hu]
  simp only [M.vacuum, Nat.mul_one] at one
  by_cases pos : 0 < d (n+1)
  · obtain ⟨v,hv,nz⟩ := (M.available (n+1) 0 0).mp (by simpa only [M.vacuum, Nat.mul_one])
    have nz' : M.X v ≠ 0 := by
      intro h
      exact isolated_nonzero M n hv nz (by rw [h, M.addx.map_zero])
    have prev := (M.available n 1 0).mpr ⟨_,M.moves n v hv,nz'⟩
    simp only [M.vacuum, M.single, Nat.mul_one] at prev
    omega
  · omega

theorem dimension_bound (M : Modes V d) (n : Nat) : d n ≤ 1 := by
  induction n with
  | zero => exact Nat.le_of_eq M.vacuum
  | succ n ih => exact Nat.le_trans (dimension_step M n ih) ih

theorem decreasing (M : Modes V d) (n : Nat) : d (n+1) ≤ d n :=
  dimension_step M n (dimension_bound M n)

/-- The two-mode singlet test needs only a nonzero vector of grade
(1,1,0) annihilated by x, and the isolated-mode hypotheses. -/
theorem singlet_excludes_two (M : Modes V d) {s : V} (hs : M.grade 1 1 0 s)
    (nz : s ≠ 0) (singlet : M.x s = 0) : d 2 = 0 := by
  apply Classical.byContradiction
  intro pos
  obtain ⟨v,hv,hne⟩ := (M.available 2 0 0).mp (by simp only [M.vacuum, Nat.mul_one]; omega)
  have dst : d 1 * d 1 * d 0 ≤ 1 := by simp only [M.single, M.vacuum, Nat.mul_one, Nat.le_refl]
  obtain ⟨S,hS,eq⟩ := (M.small 1 1 0).mp dst _ s (M.moves 1 v hv) hs nz
  apply isolated_nonzero M 1 hv hne
  rw [← eq, M.commutes_x S hS, singlet, (M.scalar_add S hS).map_zero]

theorem singlet_binary (M : Modes V d) {s : V} (hs : M.grade 1 1 0 s)
    (nz : s ≠ 0) (singlet : M.x s = 0) : d = binary := by
  have stop : ∀ n, d (n+2) = 0 := by
    intro n
    induction n with
    | zero => exact singlet_excludes_two M hs nz singlet
    | succ n ih =>
      exact Nat.eq_zero_of_le_zero (Nat.le_trans (decreasing M (n+2)) (Nat.le_of_eq ih))
  funext n
  match n with
  | 0 => exact M.vacuum
  | 1 => exact M.single
  | n+2 => simp [binary, stop]

/-- The third mode adds two routes to the same final grade. Local
balance and mixed commutation apply whenever the reverse is blocked.
The integer coefficients of a nonzero vector are distinguishable. -/
structure Three (V : Type u) [Space V] (d : Nat → Nat) extends Modes V d where
  Y : V → V
  y : V → V
  commutes_y : ∀ S, scalar S → ∀ z, y (S z) = S (y z)
  faithful : ∀ v : V, v ≠ 0 → ∀ m n, copies m v = copies n v → m = n
  back : ∀ p v, grade p 1 0 v → grade (p+1) 0 0 (x v)
  relations : ∀ p v, 0 < p → grade p 1 0 v → x v = 0 → Relations p X Y x y v
  first : ∀ p v, 0 < p → grade p 1 0 v → grade (p-1) 1 1 (Y (X v))
  second : ∀ p v, 0 < p → grade p 1 0 v → grade (p-1) 1 1 (X (Y v))

theorem last_cross (T : Three V d) {p : Nat} (pos : 0 < p)
    (present : 0 < d p) (absent : d (p+1) = 0) : Cross p := by
  obtain ⟨v,hv,nz⟩ := (T.available p 1 0).mp (by simpa only [T.vacuum, T.single, Nat.mul_one])
  have blocked : T.x v = 0 := by
    apply Classical.byContradiction
    intro nonzero
    have available := (T.available (p+1) 0 0).mpr ⟨T.x v,T.back p v hv,nonzero⟩
    simp [absent] at available
  have h := T.relations p v pos hv blocked
  have table := return_table h
  have wnz : T.X (T.Y v) ≠ 0 := by
    intro z
    have eq := table.yx_XY
    rw [z, h.addx.map_zero, h.addy.map_zero] at eq
    have q := T.faithful v nz p 0 eq.symm
    omega
  have bound : d (p-1) * d 1 * d 1 ≤ 1 := by
    simpa only [T.single, Nat.mul_one] using dimension_bound T.toModes (p-1)
  obtain ⟨S,hS,eq⟩ := (T.small (p-1) 1 1).mp bound _ _ (T.first p v pos hv) (T.second p v pos hv) wnz
  exact proportional_cross (P := fun z => T.x (T.y z)) (Q := fun z => T.y (T.x z))
    (T.faithful v nz) table.xy_YX table.xy_XY table.yx_YX table.yx_XY
    (T.scalar_add S hS)
    (fun z => by simp only [T.commutes_y S hS, T.commutes_x S hS])
    (fun z => by simp only [T.commutes_x S hS, T.commutes_y S hS]) eq

theorem transfer_laws (T : Three V d) : Transfer d :=
  ⟨T.vacuum, T.single, decreasing T.toModes, fun _ pos present absent _ =>
    last_cross T pos present absent⟩

theorem alternatives (T : Three V d) : d = binary ∨ d = repeatable :=
  dichotomy (transfer_laws T)

theorem finite_capacity (T : Three V d) (missing : ∃ n, d n = 0) : d = binary :=
  absent_forces_binary (transfer_laws T) missing

/-- Separate composition extended to an arbitrary finite record. -/
def jointDimension (d : Nat → Nat) : List Nat → Nat
  | [] => 1
  | m :: ms => d m * jointDimension d ms

/-- Under the singlet criterion the product dimension is zero whenever
any complete mode is occupied at least twice, whatever the other entries. -/
theorem singlet_record (M : Modes V d) {s : V} (hs : M.grade 1 1 0 s)
    (nz : s ≠ 0) (singlet : M.x s = 0) (ms : List Nat) (m : Nat)
    (mem : m ∈ ms) (twice : 2 ≤ m) : jointDimension d ms = 0 := by
  have stop : d m = 0 := by
    rw [singlet_binary M hs nz singlet]
    simp [binary, show ¬ m ≤ 1 by omega]
  induction ms with
  | nil => simp at mem
  | cons a rest ih =>
    rw [jointDimension]
    rcases List.mem_cons.mp mem with h | h
    · rw [← h, stop, Nat.zero_mul]
    · rw [ih h, Nat.mul_zero]

end R2D.Addendum238.Rank
