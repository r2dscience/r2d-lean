/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 243, §§1–3. What remains after forgetting the constant coefficient?

Laurent coefficients are integers. Analytic facts about the full modular group
are explicit parameters of the reduction below. The arithmetic consequences
and counterexamples use no modular hypotheses.
-/

namespace R2D243.Spectrum

abbrev Series := Int → Int
abbrev Counts := Nat → Nat

/-- Exponent -1 is the simple vacuum pole, exponent 0 the free term.
The input at index zero of w is unused. -/
def series (w : Counts) (s : Nat) (e : Int) : Int :=
  if 0 < e then ↑(w e.toNat) else if e = 0 then ↑s else if e = -1 then 1 else 0

def VacuumPart (Z : Series) (s : Nat) : Prop :=
  Z 0 = ↑s ∧ ∀ e, e < 0 → Z e = if e = -1 then 1 else 0

theorem prescribed_part (w : Counts) (s : Nat) : VacuumPart (series w s) s := by
  refine ⟨by simp [series], ?_⟩
  intro e he
  simp [series, show ¬ 0 < e by omega, show e ≠ 0 by omega]

/-- External analytic inputs in coefficient form. Membership in the family
stands for modular invariance and holomorphy away from the cusp. The second
field expresses constancy for an element with no negative coefficients. -/
structure ModularFacts (family : Series → Prop) : Prop where
  sub : ∀ {f g}, family f → family g → family (fun e => f e - g e)
  regular : ∀ {f}, family f → (∀ e, e < 0 → f e = 0) → ∀ e, e ≠ 0 → f e = 0

/-- Proposition 243.1. Remove the pole by subtracting J. -/
theorem fixed_by_principal_part {family : Series → Prop} {w : Counts}
    (facts : ModularFacts family) (J : family (series w 0)) {Z : Series}
    (hZ : family Z) {s : Nat} (part : VacuumPart Z s) : Z = series w s := by
  have regular := facts.regular (facts.sub hZ J) (by
    intro e he
    change Z e - series w 0 e = 0
    rw [part.2 e he, (prescribed_part w 0).2 e he, Int.sub_self])
  funext e
  by_cases h : e = 0
  · subst e
    simpa [series] using part.1
  · have eq : Z e = series w 0 e := by
      have a : Z e - series w 0 e = 0 := regular e h
      omega
    simp [eq, series, h]

theorem extremal_unique {family : Series → Prop} {w : Counts}
    (facts : ModularFacts family) (J : family (series w 0)) {Z : Series}
    (hZ : family Z) (vac : VacuumPart Z 0) : Z = series w 0 :=
  fixed_by_principal_part facts J hZ vac

theorem positive_agreement (w : Counts) (s t n : Nat) (hn : 0 < n) :
    series w s n = series w t n := by
  simp [series, hn]

theorem full_series_eq_iff (w : Counts) (s t : Nat) :
    series w s = series w t ↔ s = t := by
  constructor
  · intro h
    exact Int.ofNat_inj.mp (by simpa [series] using congrFun h 0)
  · intro h
    rw [h]

/-- Full weight-two dimension, one stress tensor, s descendants from
weight one and p primaries. This predicate prevents truncated subtraction. -/
def Split (s p : Nat) : Prop := 1 + s + p = 196884

theorem split_iff (s p : Nat) :
    Split s p ↔ s ≤ 196883 ∧ p = 196883 - s := by
  unfold Split
  omega

theorem recover_constant {s t p r : Nat} (hs : Split s p) (ht : Split t r) :
    p = r ↔ s = t := by
  unfold Split at *
  omega

theorem monster_split : Split 0 196883 := by unfold Split; decide
theorem leech_split : Split 24 196859 := by unfold Split; decide

theorem change_by_twenty_four {p r : Nat} (hp : Split 0 p) (hr : Split 24 r) :
    p = r + 24 := by
  unfold Split at *
  omega

/-- One-based positive cycle table. Rows and columns are indexed from 0 in
Lean, so cell (i,j) represents the bidegree (i+1,j+1). -/
abbrev Table := Nat → Nat → Nat

def table (Z : Series) : Table :=
  fun i j => (Z (↑((i+1)*(j+1)))).toNat

theorem table_entry (w : Counts) (s i j : Nat) :
    table (series w s) i j = w ((i+1)*(j+1)) := by
  have hp := Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j)
  unfold table series
  rw [if_pos (Int.ofNat_pos.mpr hp)]
  rfl

theorem first_row (w : Counts) (s n : Nat) :
    table (series w s) 0 n = w (n+1) := by
  rw [table_entry, Nat.one_mul]

/-- Corollary 243.2.1. No information about *positive* coefficients is lost. -/
theorem table_iff_positives (w v : Counts) (s t : Nat) :
    table (series w s) = table (series v t) ↔ ∀ n, 0 < n → w n = v n := by
  constructor
  · intro h n hn
    cases n with
    | zero => omega
    | succ k => rw [← first_row w s k, h, first_row]
  · intro h
    funext i j
    rw [table_entry, table_entry]
    exact h _ (Nat.mul_pos (Nat.succ_pos i) (Nat.succ_pos j))

theorem same_table (w : Counts) (s t : Nat) :
    table (series w s) = table (series w t) :=
  (table_iff_positives w w s t).mpr (fun _ _ => rfl)

theorem recover_series_with_zero (w v : Counts) (s t : Nat)
    (eq : table (series w s) = table (series v t))
    (zero : series w s 0 = series v t 0) : series w s = series v t := by
  have hs : s = t := Int.ofNat_inj.mp (by simpa [series] using zero)
  subst t
  funext e
  by_cases he : 0 < e
  · have hw := (table_iff_positives w v s s).mp eq e.toNat (by omega)
    simp [series, he, hw]
  · simp [series, he]

/-- D sees *all* positive bidegrees. Even this does not suffice to recover p. -/
theorem no_primary_decoder (w : Counts) :
    ¬ ∃ D : Table → Nat, ∀ s p, Split s p → D (table (series w s)) = p := by
  rintro ⟨D,h⟩
  have a := h _ _ monster_split
  have b := h _ _ leech_split
  rw [same_table w 0 24] at a
  omega

theorem no_extremality_test (w : Counts) :
    ¬ ∃ f : Table → Prop, ∀ s, f (table (series w s)) ↔ s = 0 := by
  rintro ⟨f,h⟩
  have a := (h 0).mpr rfl
  rw [same_table w 0 24] at a
  exact (by decide : 24 ≠ 0) ((h 24).mp a)

end R2D243.Spectrum
