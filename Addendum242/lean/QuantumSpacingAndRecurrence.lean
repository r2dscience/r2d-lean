/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# R²D Addendum 242 · Quantum spacing and the recovery of recurrence

December 28, 2026. Counting arguments following Addendum 241.
Standalone Lean 4.19.0 check

    lean -DwarningAsError=true QuantumSpacingAndRecurrence.lean

## Which recurrence is measured?

Part I §3.7 defines rho = N/L on one comparison domain. Part III §§2.9
and 4.21 distinguish the cyclic frequency from the integer occupation
of a class. Assume, for this test, the strongest frequency identification
of interest. The proposed mode measures the very directed recurrence
whose readability is at issue. One counted completion is one cycle and
the two frequencies have one clock calibration. With L > 0 we have

    f_enclosing / f_local = N/L.
    E_m = m h f_enclosing,     E_m / (h f_local) = m N / L.

If L and the local reference are readable, the exact dimensionless
reading at one level is equivalently y = L E_m / (h f_local) = m N.
All arithmetic below uses that natural number. The frequency assignment,
the Planck calibration and which comparisons are physically possible
are hypotheses. The proofs need no assertion about a black-hole spectrum.

Fix an attained record containing all other observations, including L.
A candidate count and an occupation are admitted together only when
the enclosing comparison permits that pair. An unlabelled reading
provides the total y without separately providing the occupation m.
Theorems about such a record do not apply when another observation
already distinguishes the alternatives.

Published definitions and the two example passages
https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/canon/part-i.md#L1651-L1693
https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/canon/part-iii.md#L625-L636
https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/canon/part-iii.md#L1849-L1889
https://github.com/r2dscience/r2d-canon-publication/blob/292a2ca3ceee8a6962ac679f04bd7b90026c756c/addenda/addendum-241-gravitational-area-and-the-unreadability-of-its-recurrence.md#L159-L178
-/

namespace R2D.QuantumSpacing

def level (N m : Nat) : Nat := N * m

/-- Equality of rates at the same local tally, expressed without division. -/
theorem rate_at_fixed_local {L N K : Nat} (hL : 0 < L) :
    N * L = K * L ↔ N = K :=
  ⟨Nat.mul_right_cancel hL, fun e => by rw [e]⟩

/-- S N m encodes every allowed pair after fixing the other observations. -/
def Supported (S : Nat → Nat → Prop) (N y : Nat) :=
  ∃ m, S N m ∧ y = level N m

def Determines (S : Nat → Nat → Prop) :=
  ∀ N K m n, S N m → S K n → level N m = level K n → N = K

/-- Necessary and sufficient condition for one exact reading to suffice. -/
theorem separation_iff (S : Nat → Nat → Prop) :
    Determines S ↔
      ∀ N K, N ≠ K → ¬∃ y, Supported S N y ∧ Supported S K y := by
  constructor
  · rintro det N K ne ⟨y, ⟨m, hm, e⟩, ⟨n, hn, f⟩⟩
    exact ne (det N K m n hm hn (e.symm.trans f))
  · intro sep N K m n hm hn eq
    exact Classical.byContradiction fun ne =>
      sep N K ne ⟨level N m, ⟨m, hm, rfl⟩, ⟨n, hn, eq⟩⟩

/-- The 241.6 schedules have a common local tally of four and distinct
rates. Assigning m = 2 and m = 1 is a new test assumption here. -/
theorem four_closures :
    (1:Nat) * 4 ≠ 2 * 4 ∧ level 1 2 = 2 ∧ level 2 1 = 2 ∧
    level 1 1 ≠ level 2 1 := by decide

/-- Two unrestricted positive ladders always overlap. At counts N and K,
choose occupations K and N respectively. The common level is positive. -/
theorem positive_overlap {N K : Nat} (hN : 0 < N) (hK : 0 < K) :
    ∃ m n, 0 < m ∧ 0 < n ∧ 0 < level N m ∧ level N m = level K n :=
  ⟨K, N, hK, hN, Nat.mul_pos hN hK, Nat.mul_comm N K⟩

/-- With independent unrestricted positive occupations, adding a single
unlabelled total restores no lost separation on positive count classes. -/
theorem all_positive_iff (P : Nat → Prop) (pos : ∀ N, P N → 0 < N) :
    Determines (fun N m => P N ∧ 0 < m) ↔ ∀ N K, P N → P K → N = K := by
  constructor
  · intro det N K a b
    exact det N K K N ⟨a,pos K b⟩ ⟨b,pos N a⟩ (Nat.mul_comm N K)
  · intro unique N K m n a b _
    exact unique N K a.1 b.1

/-! ## Accessible tests and native steps

Suppose each repeat of the same external test advances occupation by
a fixed positive integer, possibly different in the two histories.
The mode and the local reference stay fixed within either history.
The test count r is visible. A hidden step size is part of that
history's response law. These are assumptions for a comparison. Whether
a physical horizon permits such a test is a separate question.
-/

def trace (N step r : Nat) := level N (step*r)

/-- The entire trace determines precisely the product of the directed
count and the number of native occupation steps made per test. -/
theorem same_trace_iff {N K a b : Nat} :
    (∀ r, trace N a r = trace K b r) ↔ N*a = K*b := by
  constructor
  · intro t
    simpa only [trace, level, Nat.mul_one] using t 1
  · intro h r
    simp only [trace, level, ← Nat.mul_assoc, h]

/-- Records start at the same zero. At every positive test count r,
both histories yield 2r. Even the first observed spacing is the same.
Their native single-occupation spacings are 1 and 2. -/
theorem matching_repeated_tests :
    (∀ r, trace 1 2 r = trace 2 1 r) ∧ level 1 1 ≠ level 2 1 :=
  ⟨same_trace_iff.mpr (by decide), by decide⟩

/-- The same construction works for arbitrary counts N and K. -/
theorem interchangeable_steps (N K : Nat) :
    ∀ r, trace N K r = trace K N r :=
  same_trace_iff.mpr (Nat.mul_comm N K)

/-- If a given test changes occupancy by the SAME positive amount in
both histories, equality of all observations forces equal counts.
The common number of steps need not be known to prove uniqueness. -/
theorem common_step_separates {N K a : Nat} (ha : 0 < a)
    (same : ∀ r, trace N a r = trace K a r) : N = K :=
  Nat.mul_right_cancel ha (same_trace_iff.mp same)

/-- Occupation independently fixed or read, with a nonzero signal. -/
theorem known_occupation {m N K : Nat} (hm : 0 < m)
    (eq : level N m = level K m) : N = K :=
  Nat.mul_right_cancel hm eq

/-- With the extra identification m = N, y = N^2 fixes N. -/
theorem occupation_counts_cycles {N K : Nat}
    (eq : level N N = level K K) : N = K := by
  apply (Nat.pow_left_inj (by decide : 2 ≠ 0)).mp
  simpa only [Nat.pow_two] using eq

/-- Occupations can start at any index. A known change gives the spacing
even when the starting index is unobserved. N and the calibration are
assumed stable across the two observations. -/
theorem spacing (N m d : Nat) :
    level N (m+d) - level N m = N*d := by
  unfold level
  rw [Nat.mul_add]
  omega

theorem one_step (N m : Nat) : level N (m+1) - level N m = N := by
  rw [spacing, Nat.mul_one]

theorem known_step_recovers {d N K m n : Nat} (hd : 0 < d)
    (eq : level N (m+d) - level N m = level K (n+d) - level K n) : N = K := by
  rw [spacing, spacing] at eq
  exact Nat.mul_right_cancel hd eq

/-- A complete occupation ladder starts at N, positive whenever N is positive. -/
def Ladder (N y : Nat) := ∃ m, 0 < m ∧ y = level N m

theorem first_level {N y : Nat} (hy : Ladder N y) : N ≤ y := by
  obtain ⟨m,hm,rfl⟩ := hy
  simpa only [Nat.mul_one] using Nat.mul_le_mul_left N (show 1 ≤ m from hm)

theorem complete_ladder_recovers {N K : Nat}
    (same : ∀ y, Ladder N y ↔ Ladder K y) : N = K := by
  have start : ∀ i, Ladder i i := fun i => ⟨1, by decide, (Nat.mul_one i).symm⟩
  exact Nat.le_antisymm (first_level ((same K).mpr (start K)))
    (first_level ((same N).mp (start N)))

/-- Two occupation differences known to be coprime suffice without naming
either difference individually. Both comparisons use the same N.
Observing two arbitrary levels does not certify coprimality. -/
theorem coprime_gaps (N m n a b : Nat) (primitive : Nat.gcd a b = 1) :
    Nat.gcd (level N (m+a) - level N m) (level N (n+b) - level N n) = N := by
  rw [spacing, spacing, Nat.gcd_mul_left, primitive, Nat.mul_one]

/-- If only the total y survives, any positive divisor of y is a candidate
under free positive occupation. Other surviving constraints can narrow it. -/
theorem divisor_test {N y : Nat} (hy : 0 < y) : Ladder N y ↔ N ∣ y := by
  constructor
  · rintro ⟨m,_,eq⟩
    exact ⟨m,eq⟩
  · rintro ⟨m,rfl⟩
    refine ⟨m,?_,rfl⟩
    cases m with
    | zero => simp at hy
    | succ _ => exact Nat.succ_pos _

/-- Compare two calibrated spacings after a common rescaling. No absolute
calibration is required. The shared factor may differ between histories. -/
theorem matched_spacings {N L K J a b : Nat} (ha : 0 < a)
    (enclosing : a*N = b*K) (localEq : a*L = b*J) : N*J = K*L := by
  apply Nat.mul_left_cancel ha
  calc
    a*(N*J) = a*N*J := by ac_rfl
    _ = b*K*J := by rw [enclosing]
    _ = K*(b*J) := by ac_rfl
    _ = K*(a*L) := by rw [localEq]
    _ = a*(K*L) := by ac_rfl

end R2D.QuantumSpacing
