/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Pairings

/-!
Consequences of a stipulated spatial reading. Counts of positions are
expressed in one fixed unit. This file does not assign physical area.
-/
namespace R2D.Addendum232.Area
open R2D.Addendum232.Renewals R2D.Addendum232.Profiles R2D.Addendum232.Pairings

theorem four_positions :
    (2^2 ≤ 4 ∧ ¬2^3 ≤ 4) ∧ (2^4 ≤ 2^4 ∧ ¬2^5 ≤ 2^4) := by decide

theorem growth_factors (m : Nat) :
    bg (m+3) = 2*bg (m+2) ∧ 2^(m+1) = 2*2^m ∧
    2^(m+2+1) = 8*2^m := by
  refine ⟨(renewal_count (m+2)).1, ?_, background_after_block m⟩
  rw [Nat.pow_succ, Nat.mul_comm]

/-- Any fixed bound on area fails eventually if it gives a uniform
finite bound on the number of available spatial reports and the required
number of rows eventually exceeds every such bound. -/
theorem no_bounded_area (D K n : Nat → Nat)
    (fits : ∀ t, D t ≤ K t)
    (finite : ∀ N, ∃ L, ∀ t, n t ≤ N → K t ≤ L)
    (grows : ∀ L, ∃ t₀, ∀ t ≥ t₀, L < D t) :
    ∀ N, ∃ t₀, ∀ t ≥ t₀, N < n t := by
  intro N
  obtain ⟨L,bound⟩ := finite N
  obtain ⟨t₀,large⟩ := grows L
  refine ⟨t₀, ?_⟩
  intro t ht
  exact Nat.lt_of_not_ge (fun h =>
    Nat.not_lt_of_ge (Nat.le_trans (fits t) (bound t h)) (large t ht))

theorem paired_growth (L : Nat) : ∃ m₀, ∀ m ≥ m₀, L < 2^m :=
  ⟨L, fun _ h => Nat.lt_of_le_of_lt h Nat.lt_two_pow_self⟩

/-- The fixed triple does not select a new area from the four marks.
A fixed supply of reports eventually fails for the additional test. -/
theorem fixed_supply_fails (K : Nat) :
    ∀ m ≥ K, ¬ ∃ r : Fin (2^m) → Fin K, Suffices r paired := by
  intro m h
  rw [selected_mark]
  exact Nat.not_le_of_gt (Nat.lt_of_le_of_lt h Nat.lt_two_pow_self)

/-- Equal macrostate always gives equal area if the area factors through
the classification. The converse fails even with a nonconstant map. -/
theorem factorization {X I A : Type} (π : X → I) (f : I → A)
    (x y : X) (eq : π x = π y) : f (π x) = f (π y) := congrArg f eq

def exampleArea (i : Fin 3) := if i.val = 2 then 2 else 1

theorem equal_area_different_states :
    (0 : Fin 3) ≠ 1 ∧ exampleArea 0 = exampleArea 1 ∧ exampleArea 1 ≠ exampleArea 2 := by
  decide

def report226 (u v w z : Int) :=
  (u+v+w+z, u+v-w-z, u-v+w-z, u-v-w+z)

theorem common_change (k : Int) : report226 k k k k = (4*k,0,0,0) := by
  simp only [report226, Prod.mk.injEq]
  omega

/-- List the cases of one renewed label by mark, including every mark
once. An independent bound on each entry bounds the entire row. -/
theorem row_bound (counts : List Nat) (c : Nat) (h : ∀ u ∈ counts, u ≤ c) :
    counts.sum ≤ c * counts.length := by
  induction counts with
  | nil => simp
  | cons u us ih =>
    have hu := h u (by simp)
    have tail := ih (fun v hv => h v (List.mem_cons_of_mem _ hv))
    rw [List.sum_cons, List.length_cons, Nat.mul_succ]
    omega

theorem fixed_pair_unbounded (c : Nat) :
    ∃ t, c < (words t).length :=
  ⟨c, by rw [words_length]; exact Nat.lt_two_pow_self⟩

end R2D.Addendum232.Area
