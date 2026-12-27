import Std

/-!
# Which return does the orbital record count?

A finite clock with p + 1 ordered marks reports one lap on each return to
mark 0. Both models have the same two possible tag values. At the cut
between laps, one rule preserves the initial tag and the other reverses it.
A full return here requires the reference mark and the initial tag.

The visible readings may include arbitrarily many quantities at every
mark of every lap. They exclude the tag. We also allow a measured product
of a contribution per full return and the number of such returns.
Positive natural units suffice to disprove unique recovery in this class.

These are finite counting statements. The meaning of a full return and
the availability of alternative contribution scales are hypotheses.
No physical orbit, chemical process or unobserved tag is postulated.
-/

namespace R2D215.Returns

inductive Rule where
  | keep
  | flip
  deriving DecidableEq, Repr

/-- The tag at the start of lap n, after n ordinary laps. -/
def tag : Rule → Nat → Bool
  | .keep, _ => false
  | .flip, n => Nat.rec false (fun _ t => !t) n

/-- Mark and tag constitute the full state of the finite clock. -/
def state {p : Nat} (r : Rule) (n : Nat) (i : Fin (p + 1)) :=
  (i, tag r n)

theorem within_lap {p : Nat} (r : Rule) (n : Nat) (i j : Fin (p + 1)) :
    (state r n i).2 = (state r n j).2 := rfl

theorem keep_at_cut (n : Nat) : tag .keep (n + 1) = tag .keep n := rfl

theorem flip_at_cut (n : Nat) : tag .flip (n + 1) = !(tag .flip n) := rfl

theorem full_return_iff (p : Nat) (r : Rule) (n : Nat) :
    let zero : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
    state r n zero = state r 0 zero ↔ tag r n = false := by
  have h₀ : tag r 0 = false := by cases r <;> rfl
  exact ⟨fun h => (congrArg Prod.snd h).trans h₀,
    fun h => congrArg (Prod.mk (⟨0, Nat.zero_lt_succ p⟩ : Fin (p + 1))) (h.trans h₀.symm)⟩

/-- Count arrivals back at mark 0 with the initial tag. Exclude time 0. -/
def returns (r : Rule) : Nat → Nat
  | 0 => 0
  | n + 1 => returns r n + if tag r (n + 1) then 0 else 1

theorem period_one_vs_two (p : Nat) :
    let zero : Fin (p + 1) := ⟨0, Nat.zero_lt_succ p⟩
    state .keep 1 zero = state .keep 0 zero ∧
    state .flip 1 zero ≠ state .flip 0 zero ∧
    state .flip 2 zero = state .flip 0 zero := by
  exact ⟨rfl, fun h => Bool.noConfusion (congrArg Prod.snd h), rfl⟩

theorem returns_keep (n : Nat) : returns .keep n = n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg Nat.succ ih

theorem returns_flip (k : Nat) : returns .flip (2 * k) = k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change returns .flip (2*k + 1 + 1) = k + 1
    rw [returns, returns, ih, flip_at_cut (2*k+1), flip_at_cut (2*k)]
    cases tag .flip (2*k) <;> rfl

variable {p : Nat} {α : Type}

/-- Each entry may itself be a tuple of visible measurements. -/
abbrev Record (p : Nat) (α : Type) := Nat → Fin (p + 1) → α

/-- Project the state to its mark before reading the supplied data. -/
def visible (read : Record p α) (r : Rule) : Record p α :=
  fun n i => read n (state r n i).1

theorem identical_records (read : Record p α) :
    visible read .keep = visible read .flip := rfl

/-- Visible records agree even if we add the bridge product for 2k laps. -/
theorem same_data_different_counts (read : Record p α) {k u : Nat}
    (hk : 0 < k) (hu : 0 < u) :
    visible read .keep = visible read .flip ∧
    returns .keep (2*k) ≠ returns .flip (2*k) ∧
    0 < u * returns .keep (2*k) ∧
    u * returns .keep (2*k) = (2*u) * returns .flip (2*k) := by
  rw [returns_keep, returns_flip]
  have hk' : k < 2*k := by
    rw [Nat.two_mul]
    exact Nat.lt_add_of_pos_right hk
  exact ⟨identical_records read, Nat.ne_of_gt hk', Nat.mul_pos hu (Nat.lt_trans hk hk'),
    by rw [Nat.two_mul, Nat.mul_add, Nat.two_mul, Nat.mul_comm (u + u),
           Nat.mul_add, Nat.mul_comm k]⟩

/-- The decoder even receives the ordinary lap count. It lacks an
    independent calibration of the contribution per enclosing return. -/
theorem no_universal_decoder (read : Record p α) {k : Nat} (hk : 0 < k) :
    ¬ ∃ decode : Record p α → Nat → Nat → Nat,
      ∀ (r : Rule) (u : Nat), 0 < u →
        decode (visible read r) (2*k) (u * returns r (2*k)) =
          returns r (2*k) := by
  rintro ⟨decode, h⟩
  obtain ⟨hread, hne, _, hprod⟩ :=
    same_data_different_counts read hk (show 0 < 1 by decide)
  have ha := h .keep 1 (by decide)
  have hb := h .flip (2*1) (by decide)
  rw [hread, hprod, hb] at ha
  exact hne ha.symm

/-- Keeping just one additional observation separates these two rules. -/
theorem first_cut_separates : tag .keep 1 ≠ tag .flip 1 := by decide

/-- Alternatively, an independently fixed positive contribution suffices. -/
theorem fixed_contribution {u n m : Nat} (hu : 0 < u)
    (h : u * n = u * m) : n = m :=
  Nat.eq_of_mul_eq_mul_left hu h

/-- Two equivalent representatives are assumed to have one common
    weighted total. If the first performs q times as many closures,
    the second's contribution per closure must be q times as large.
    The hypotheses do not follow from a shared Kepler coefficient. -/
theorem equivalent_peers {a b m n q total : Nat} (hn : 0 < n)
    (hcount : m = q * n) (ha : a * m = total) (hb : b * n = total) :
    b = q * a := by
  apply Nat.eq_of_mul_eq_mul_right hn
  rw [hb, ← ha, hcount, Nat.mul_comm (q * a) n, Nat.mul_comm a (q*n), Nat.mul_comm q n]
  clear ha
  induction a with
  | zero => rfl
  | succ a ih =>
    rw [Nat.mul_succ q, Nat.mul_add n, Nat.mul_succ (n*q), ih]

end R2D215.Returns
