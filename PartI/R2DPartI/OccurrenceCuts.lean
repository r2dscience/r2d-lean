import R2DPartI.Alternating

/-!
# Which occurrence boundaries are forced by successive occupied positions?

Here a fixed enclosure supplies a finite **ordered** record of occupied
positions, each with one readable class. An occurrence is a nonempty
consecutive block carrying a single class. The record starts at a block
boundary and omits no occupied positions. A class change forces a new
occurrence. Within a run of equal readings an independent completion
can begin a new occurrence. No microstate is followed between positions.

The optional cuts represent every choice of such completions. These
hypotheses about order, exhaustive observation and consecutive blocks
are a model to test, not a definition of every carry in Part I.
-/

set_option autoImplicit false

namespace R2D.PartI.OccurrenceCuts

variable {X : Type} [DecidableEq X]

/-- The predecessor class is absent at the initial boundary. A true bit
records an independently known restart. Missing bits default to false.
A mark `some x` opens a new token of class x and `none` continues it. -/
def marks (p : Option X) : List X → List Bool → List (Option X)
  | [], _ => []
  | x :: xs, bits =>
      (if p ≠ some x ∨ bits.head? = some true then some x else none) ::
        marks (some x) xs bits.tail

/-- Occurrence count, distinct from the number of occupied positions. -/
def tokens (p : Option X) (xs : List X) (bits : List Bool) (z : X) :=
  (marks p xs bits).count (some z)

theorem step (p : Option X) (x : X) (xs : List X) (bits : List Bool) (z : X) :
    tokens p (x :: xs) bits z =
      tokens (some x) xs bits.tail z +
        if x = z ∧ (p ≠ some x ∨ bits.head? = some true) then 1 else 0 := by
  by_cases h : p ≠ some x ∨ bits.head? = some true <;>
    simp [tokens, marks, List.count_cons, h]

/-- Empty and full restart masks attain the two endpoints simultaneously. -/
theorem full (p : Option X) (xs : List X) :
    marks p xs (List.replicate xs.length true) = xs.map some := by
  induction xs generalizing p with
  | nil => rfl
  | cons x xs ih => simp [marks, List.replicate_succ, ih]

theorem maximum (p : Option X) (xs : List X) (z : X) :
    tokens p xs (List.replicate xs.length true) z = xs.count z := by
  rw [tokens, full]
  induction xs with
  | nil => rfl
  | cons x xs ih => simp [List.count_cons, ih]

theorem bounds (p : Option X) (xs : List X) (bits : List Bool) (z : X) :
    tokens p xs [] z ≤ tokens p xs bits z ∧ tokens p xs bits z ≤ xs.count z := by
  induction xs generalizing p bits with
  | nil => simp [tokens, marks]
  | cons x xs ih =>
    have h := ih (some x) bits.tail
    rw [step, step, List.count_cons]
    by_cases e : x = z
    · subst z
      by_cases g : p = some x <;> by_cases c : bits.head? = some true <;>
        simp [g, c] <;> omega
    · simpa [e] using h

/-- Exact attainment of every class profile inside the bounds, all classes
at once. Use one restart bit at the present place if needed, then pass
the remaining demand to the suffix. -/
theorem attain (p : Option X) (xs : List X) (d : X → Nat)
    (h : ∀ z, tokens p xs [] z ≤ d z ∧ d z ≤ xs.count z) :
    ∃ bits, bits.length = xs.length ∧ ∀ z, tokens p xs bits z = d z := by
  induction xs generalizing p d with
  | nil =>
    refine ⟨[], rfl, fun z => ?_⟩
    exact Nat.eq_zero_of_le_zero (h z).2 |>.symm
  | cons x xs ih =>
    let cut := decide (p ≠ some x ∨ tokens (some x) xs [] x < d x)
    let used := fun z => if x = z ∧ (p ≠ some x ∨ cut = true) then 1 else 0
    have feasible : ∀ z, tokens (some x) xs [] z + used z ≤ d z ∧
        d z ≤ xs.count z + used z := by
      intro z
      have hz := h z
      rw [step, List.count_cons] at hz
      by_cases e : x = z
      · subst z
        have ub := (bounds (some x) xs [] x).2
        by_cases g : p = some x <;> by_cases hcut : tokens (some x) xs [] x < d x <;>
          simp [used, cut, g, hcut] at hz ⊢ <;> omega
      · simpa [used, e] using hz
    obtain ⟨bits, len, eq⟩ := ih (some x) (fun z => d z - used z) (by
      intro z
      have := feasible z
      dsimp only
      omega)
    refine ⟨cut :: bits, by simp [len], fun z => ?_⟩
    rw [step]
    simp only [List.head?_cons, List.tail_cons, Option.some.injEq]
    change tokens (some x) xs bits z + used z = d z
    rw [eq]
    have := feasible z
    omega

/-- No neighboring labels coincide, including the comparison with the
preceding position when there is one. -/
def Separated (p : Option X) : List X → Prop
  | [] => True
  | x :: xs => p ≠ some x ∧ Separated (some x) xs

theorem forced (p : Option X) (xs : List X) (h : Separated p xs)
    (bits : List Bool) : marks p xs bits = xs.map some := by
  induction xs generalizing p bits with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨ne, tail⟩ := h
    simp [marks, ne, ih (some x) tail]

/-- The counts of every class are determined precisely when all cuts
are forced. In a longer run, the positions of any optional cuts
require further comparison. -/
theorem identified_iff (p : Option X) (xs : List X) :
    (∀ a b z, tokens p xs a z = tokens p xs b z) ↔ Separated p xs := by
  constructor
  · intro h
    have eq : ∀ z, tokens p xs [] z = xs.count z :=
      fun z => (h [] _ z).trans (maximum p xs z)
    clear h
    induction xs generalizing p with
    | nil => trivial
    | cons x xs ih =>
      have ne : p ≠ some x := by
        intro e
        have hx := eq x
        have ub := (bounds (some x) xs [] x).2
        simp [step, List.count_cons, e] at hx
        omega
      refine ⟨ne, ih (some x) (fun z => ?_)⟩
      have hz := eq z
      simpa [step, List.count_cons, ne] using hz
  · intro H a b z
    simp only [tokens, forced p xs H]

theorem cuts_iff (p : Option X) (xs : List X) :
    (∀ a b, marks p xs a = marks p xs b) ↔ Separated p xs := by
  constructor
  · intro h
    apply (identified_iff p xs).mp
    intro a b z
    rw [tokens, tokens, h a b]
  · intro h a b
    rw [forced p xs h a, forced p xs h b]

private theorem later (p : Option X) (xs : List X) (bits : List Bool) (x : X)
    (ne : p ≠ some x) (h : x ∈ xs) : 0 < tokens p xs bits x := by
  induction xs generalizing p bits with
  | nil => contradiction
  | cons y ys ih =>
    rw [step]
    by_cases he : y = x
    · simp [he, ne]
    · have q := ih (some y) bits.tail (by simpa using he)
        ((List.mem_cons.mp h).resolve_left (Ne.symm he))
      omega

/-- A return to the same class after visiting a different class must
begin another occurrence, even with no optional restart signals. -/
theorem fresh_on_return (x y : X) (ne : y ≠ x) (as bs cs : List X)
    (bits : List Bool) :
    2 ≤ tokens none (x :: (as ++ y :: (bs ++ x :: cs))) bits x := by
  have aux (p : Option X) (f : List Bool) :
      0 < tokens p (as ++ y :: (bs ++ x :: cs)) f x := by
    induction as generalizing p f with
    | nil =>
      rw [List.nil_append, step]
      have := later (some y) (bs ++ x :: cs) f.tail x (by simpa using ne) (by simp)
      omega
    | cons t ts ih =>
      rw [List.cons_append, step]
      have := ih (some t) f.tail
      omega
  rw [step]
  have := aux (some x) bits.tail
  simp
  omega

/-! ## The alternating comparison at the scale of exchange sources -/

open Alternating ReplacementBalance

theorem separated_sources {a b : Bool} {xs : List Tag} (h : Admitted Step a xs b)
    (p : Option Bool) (ne : p ≠ some a) : Separated p (xs.map Tag.fromH) := by
  induction h generalizing p with
  | nil => trivial
  | @cons u t v ts w first _ ih =>
    obtain ⟨rfl, rfl⟩ := first
    refine ⟨ne, ih _ ?_⟩
    simp

/-- Here every source in the exchange list supplies one occupied position.
The final cut contributes no duplicate position. -/
theorem sources_count {a b : Bool} {xs : List Tag} (h : Admitted Step a xs b)
    (bits : List Bool) :
    tokens none (xs.map Tag.fromH) bits true = total visitH xs ∧
      tokens none (xs.map Tag.fromH) bits false = total visitL xs := by
  have sep := separated_sources h none (by simp)
  simp only [tokens, forced none _ sep]
  clear h sep
  induction xs with
  | nil => simp [total]
  | cons t ts ih =>
    obtain ⟨h₁,h₂⟩ := ih
    cases q : t.fromH <;>
      simp [total, List.count_cons, visitH, visitL, q, Nat.add_comm] at h₁ h₂ ⊢ <;>
      omega

theorem tour_forced (bits : List Bool) :
    let xs := tour.map Tag.fromH
    marks none xs bits = xs.map some ∧ tokens none xs bits true = 8 ∧
      tokens none xs bits false = 8 := by
  obtain ⟨u, v⟩ := sources_count tour_closed bits
  exact ⟨forced none _ (separated_sources tour_closed none (by simp)) bits,
    u.trans tour_counts.2.1, v.trans tour_counts.2.2⟩

/-- The occurrence ratio stays 1 at every positive number of repetitions.
The native ratio is 2. The discrepancy survives even when every cut is
determined and no independent restart signals are supplied. -/
theorem repeated_error (n : ℕ) (hn : 0 < n) (bits : List Bool) :
    let xs := (List.replicate n tour).flatten.map Tag.fromH
    tokens none xs bits true = n * 8 ∧ tokens none xs bits false = n * 8 ∧
      |Real.log ((tokens none xs bits false : ℝ) / tokens none xs bits true) -
        Real.log ((owner.W false : ℝ) / owner.W true)| = Real.log 2 := by
  obtain ⟨h, s, t, _⟩ := replication n
  obtain ⟨u, v⟩ := sources_count h bits
  have ha := u.trans s
  have hb := v.trans t
  exact ⟨ha, hb, log_error (ha.symm ▸ Nat.mul_pos hn (by decide)) (ha.trans hb.symm)⟩

/-! ## A finer occupied record with exactly the same exchange order -/

/-- Four successive occupied positions in each exchange context. -/
def occupied : List Bool := tour.flatMap fun t => List.replicate 4 t.fromH

theorem occupied_bounds :
    occupied.length = 64 ∧ occupied.count true = 32 ∧ occupied.count false = 32 ∧
    tokens none occupied [] true = 8 ∧ tokens none occupied [] false = 8 := by
  decide +kernel

/-- When the total number of occurrences is fixed to 48, the occupancy
record still allows exactly 17 different ordered pairs of class totals. -/
theorem feasible_48 (a b : ℕ) (sum : a + b = 48) :
    (∃ bits, bits.length = 64 ∧ tokens none occupied bits true = a ∧
        tokens none occupied bits false = b) ↔ 16 ≤ a ∧ a ≤ 32 := by
  obtain ⟨len, hi, lo, hi', lo'⟩ := occupied_bounds
  constructor
  · rintro ⟨bits, _, rfl, rfl⟩
    have ha := bounds none occupied bits true
    have hb := bounds none occupied bits false
    omega
  · intro h
    obtain ⟨bits, size, eq⟩ := attain none occupied (fun z => if z then a else b) (by
      intro z
      cases z <;> simp only [Bool.false_eq_true, if_false, if_true] <;> omega)
    exact ⟨bits, size.trans len, eq true, eq false⟩

/-- Three starts in every four positions, or two for A and four for B.
Both use all 64 positions without inserting a single hidden position. -/
theorem two_completions :
    let fixed := tour.flatMap fun _ => [true, true, true, false]
    let varying := tour.flatMap fun t => [true, true, !t.fromH, !t.fromH]
    fixed.length = occupied.length ∧ varying.length = occupied.length ∧
      tokens none occupied fixed true = 24 ∧ tokens none occupied fixed false = 24 ∧
      tokens none occupied varying true = 16 ∧ tokens none occupied varying false = 32 := by
  decide +kernel

/-- Only one of the feasible count pairs gives the exact native ratio.
This identifies a pair of totals and does not identify the individual cuts. -/
theorem native_48 (a b : ℕ) (sum : a + b = 48) :
    a * owner.W false = b * owner.W true ↔ a = 16 ∧ b = 32 := by
  rw [native_counts.1, native_counts.2]
  omega

/-- Even the proportional totals leave the individual cuts open. In each
four-position A run one mask makes blocks of length 1 and 3, the other
makes two blocks of length 2. The B runs are identical. -/
theorem same_totals_distinct_cuts :
    let u := tour.flatMap fun t => [true, true, !t.fromH, !t.fromH]
    let v := tour.flatMap fun t => [true, !t.fromH, true, !t.fromH]
    tokens none occupied u true = 16 ∧ tokens none occupied u false = 32 ∧
      tokens none occupied v true = 16 ∧ tokens none occupied v false = 32 ∧
      marks none occupied u ≠ marks none occupied v := by
  decide +kernel

end R2D.PartI.OccurrenceCuts
