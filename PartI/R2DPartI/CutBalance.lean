import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Zify
import Mathlib.Tactic.Ring
import R2DPartI.Divisions

/-!
# All balanced records of the fixed passage in Addendum 171 §171.5

One entry of w counts how often the corresponding complete division is
used. Cut j receives one count in that copy precisely when j is selected.
This counts incidences with cuts, retaining the division until the last
reading. The comparison standard gives one unit to each bare cut.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8192
namespace R2D.PartI.CutBalance
open Divisions

abbrev Weights := Fin 16 → ℕ

def weights (w : Weights) : List ℕ := (List.finRange 16).map w

def hits (w : Weights) (j : ℕ) : ℕ :=
  (divisions.zip (weights w)).foldr
    (fun row n => if j ∈ row.1 then row.2 + n else n) 0

def counts (w : Weights) : List ℕ := (List.range 15).map (hits w)

def EqualCuts (w : Weights) (n : ℕ) : Prop :=
  counts w = List.replicate 15 n

/-- A kernel-checked expansion of the incidence matrix. -/
theorem matrix (w : Weights) : counts w =
    [w 0 + (w 1 + (w 2 + (w 3 + (w 4 + (w 5 + (w 6 + 0)))))),
     w 0 + (w 1 + (w 7 + (w 8 + 0))),
     w 0 + (w 1 + (w 7 + (w 8 + (w 9 + 0)))),
     w 2 + (w 3 + (w 4 + (w 5 + (w 7 + (w 8 + (w 9 + 0)))))),
     w 2 + (w 7 + (w 10 + (w 11 + 0))),
     w 2 + (w 7 + (w 10 + (w 11 + (w 12 + 0)))),
     w 3 + (w 4 + (w 8 + (w 9 + (w 10 + (w 11 + (w 12 + 0)))))),
     w 6 + (w 9 + (w 10 + (w 13 + 0))),
     w 6 + (w 9 + (w 10 + (w 13 + (w 14 + 0)))),
     w 3 + (w 6 + (w 8 + (w 11 + (w 12 + (w 13 + (w 14 + 0)))))),
     w 5 + (w 12 + (w 13 + (w 15 + 0))),
     w 0 + (w 5 + (w 12 + (w 13 + (w 15 + 0)))),
     w 0 + (w 3 + (w 5 + (w 6 + (w 11 + (w 14 + (w 15 + 0)))))),
     w 1 + (w 4 + (w 14 + (w 15 + 0))),
     w 1 + (w 2 + (w 4 + (w 14 + (w 15 + 0))))] := by rfl

/-- Each admissible complete division is counted once. -/
theorem all_once :
    counts (fun _ => 1) = [7,4,5,7,4,5,7,4,5,7,4,5,7,4,5] := by
  rw [matrix]

/-- Every division containing 1 contains 2. Exactly one more division
contains 2, namely row 9, with cuts 2,3,6,7,8. -/
theorem imbalance (w : Weights) : hits w 2 = hits w 1 + w 9 := by
  change w 0 + (w 1 + (w 7 + (w 8 + (w 9 + 0)))) =
    (w 0 + (w 1 + (w 7 + (w 8 + 0)))) + w 9
  omega

theorem no_full_support (w : Weights) (allUsed : ∀ i, 0 < w i) (n : ℕ) :
    ¬ EqualCuts w n := by
  intro h
  have h₁ : hits w 1 = n := congrArg (fun c : List ℕ => c[1]!) h
  have h₂ : hits w 2 = n := congrArg (fun c : List ℕ => c[2]!) h
  have e := imbalance w
  have pos := allUsed 9
  omega

/-- All solutions have two nonnegative integer parameters. a counts
copies of the 15-division record, b copies of the 6-division record.
Their common counts per cut are respectively 5 and 2. -/
def pattern (a b : ℕ) : List ℕ :=
  [0, 2*a+b, 0, b, a, a, a, 2*a+b, a, 0, 2*a+b, a, 0, 2*a+b, 0, 2*a+b]

/-- Two comparisons in the same incidence table. The bare cut domain
assigns one unit to each of the fifteen cuts. The incidence domain counts
all pairs of a division and one of its selected cuts. It assigns 7,4,5
units in a repeating pattern. k and n scale these counts respectively. -/
def target (k n : ℕ) : List ℕ :=
  (List.replicate 5 [7*k+n,4*k+n,5*k+n]).flatten

/-- The four types of divisions have counts k, w 1, w 3, w 4.
The last two equalities express the required common totals. -/
def Form (w : Weights) (k n : ℕ) : Prop :=
  w 0 = k ∧ w 1 + 2*k = 2*w 4 + w 3 ∧ w 2 = k ∧
  w 5 = w 4 ∧ w 6 = w 4 ∧ w 7 = w 1 ∧ w 8 = w 4 ∧ w 9 = k ∧
  w 10 = w 1 ∧ w 11 = w 4 ∧ w 12 = k ∧ w 13 = w 1 ∧ w 14 = k ∧
  w 15 = w 1 ∧ n + 7*k = 5*w 4 + 2*w 3

/-- Solve all fifteen equations, without any bound on repetitions.
The linear combinations are checked over the integers. Multiplication
by five clears denominators in the elimination. -/
theorem classification (w : Weights) (k n : ℕ) :
    counts w = target k n ↔ Form w k n := by
  rw [matrix]
  change _ = [7*k+n, 4*k+n, 5*k+n, 7*k+n, 4*k+n, 5*k+n, 7*k+n, 4*k+n, 5*k+n, 7*k+n, 4*k+n, 5*k+n, 7*k+n, 4*k+n, 5*k+n] ↔ _
  simp only [Form, List.cons.injEq, and_true, Nat.add_zero]
  constructor
  · rintro ⟨h0, h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14⟩
    zify at *
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · linear_combination -h10 + h11
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination 2*h0 + 2*h1 + 7*h2 - 8*h3 + 2*h4 - 3*h5 + 2*h6 - 8*h7 + 7*h8 - 3*h9 + 17*h10 - 13*h11 + 2*h12 - 13*h13 + 7*h14
    · linear_combination -h13 + h14
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination 2*h0 + 2*h1 + 2*h2 - 3*h3 + 2*h4 - 3*h5 + 2*h6 - 8*h7 + 7*h8 - 3*h9 + 12*h10 - 8*h11 + 2*h12 - 8*h13 + 2*h14
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination -h0 + 4*h1 - h2 - h3 - 6*h4 + 4*h5 - h6 + 4*h7 - h8 - h9 + 4*h10 - 6*h11 + 4*h12 - 6*h13 + 4*h14
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination -4*h0 + h1 - 4*h2 + 6*h3 - 4*h4 + 6*h5 - 4*h6 + 6*h7 - 4*h8 + h9 - 9*h10 + 6*h11 + h12 + 6*h13 - 4*h14
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination -2*h0 + 8*h1 - 2*h2 - 2*h3 - 2*h4 - 2*h5 + 3*h6 - 2*h7 + 3*h8 - 2*h9 + 8*h10 - 7*h11 + 3*h12 - 12*h13 + 8*h14
    · linear_combination -h1 + h2
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination -3*h0 + 7*h1 - 8*h2 + 2*h3 - 3*h4 + 2*h5 + 2*h6 + 2*h7 + 2*h8 - 3*h9 - 3*h10 + 2*h11 + 2*h12 - 3*h13 + 2*h14
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination h0 - 4*h1 + 6*h2 - 4*h3 + 6*h4 - 4*h5 + h6 - 4*h7 + h8 + h9 + 6*h10 - 4*h11 + h12 - 4*h13 + h14
    · linear_combination -h4 + h5
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination -2*h0 - 2*h1 - 2*h2 + 3*h3 + 3*h4 - 2*h5 - 2*h6 + 3*h7 - 2*h8 + 3*h9 - 7*h10 + 8*h11 - 2*h12 + 3*h13 - 2*h14
    · linear_combination -h7 + h8
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination -6*h0 + 4*h1 - 6*h2 + 4*h3 - 6*h4 + 4*h5 - h6 + 9*h7 - 6*h8 - h9 - 6*h10 + 4*h11 + 4*h12 - h13 + 4*h14
    · apply mul_left_cancel₀ (by decide : (5 : ℤ) ≠ 0)
      linear_combination -2*h0 + 8*h1 + 8*h2 - 12*h3 - 2*h4 - 2*h5 + 3*h6 - 12*h7 + 13*h8 - 7*h9 + 28*h10 - 22*h11 + 8*h12 - 32*h13 + 18*h14
  · rintro ⟨h0, hp, h2, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hn⟩
    simp only [h0,h2,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15]
    clear h0 h2 h5 h6 h7 h8 h9 h10 h11 h12 h13 h14 h15
    repeat' apply And.intro
    all_goals omega

theorem balance_iff (w : Weights) (n : ℕ) :
    EqualCuts w n ↔
    weights w = pattern (w 4) (w 3) ∧ n = 5 * w 4 + 2 * w 3 := by
  have ht : target 0 n = List.replicate 15 n := by
    have hz (a : ℕ) : a * 0 + n = n := by simp
    unfold target
    simp only [hz]
    rfl
  unfold EqualCuts
  rw [← ht, classification]
  have expand : weights w = [w 0, w 1, w 2, w 3, w 4, w 5, w 6, w 7, w 8, w 9, w 10, w 11, w 12, w 13, w 14, w 15] := rfl
  rw [expand]
  simp only [pattern, Form, List.cons.injEq, and_true, Nat.mul_zero, Nat.add_zero]
  constructor
  · rintro ⟨h0, h1, h2, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15, hn⟩
    simp [h0,h1,h2,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,hn]
  · rintro ⟨⟨h0, h1, h2, _, _, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14, h15⟩, hn⟩
    simp [h0,h1,h2,h5,h6,h7,h8,h9,h10,h11,h12,h13,h14,h15,hn]

/-- A record can preserve the native 7,4,5 ratios without using all
divisions equally often. Every division occurs. -/
def alternate : Weights := fun i =>
  ([6,5,6,1,8,8,8,5,8,6,5,8,6,5,6,5] : List ℕ)[i.val]!

theorem two_equal_readings :
    (∀ i, 0 < alternate i) ∧ alternate ≠ (fun _ => 6) ∧
    counts alternate = target 6 0 ∧ counts (fun _ => 6) = target 6 0 ∧
    (weights alternate).sum = 96 := by
  rw [classification, classification]
  refine ⟨by decide, fun h => ?_, by unfold Form; decide, by unfold Form; decide, by decide⟩
  have hh := congrFun h 3
  exact (by decide : (1 : ℕ) ≠ 6) hh

/-- Every pair of parameters is attainable. -/
def record (a b : ℕ) : Weights := fun i => (pattern a b)[i.val]!

theorem realize (a b : ℕ) :
    EqualCuts (record a b) (5*a + 2*b) ∧
    (weights (record a b)).sum = 15*a + 6*b := by
  constructor
  · rw [balance_iff]
    exact ⟨rfl, rfl⟩
  · change (pattern a b).sum = _
    simp only [pattern, List.sum_cons, List.sum_nil]
    ring

/-- For a balanced record the coefficients are unique, since they are
individual weights (zero-based rows 4 and 3). -/
theorem total_formula {w : Weights} {n : ℕ} (h : EqualCuts w n) :
    (weights w).sum = 15*w 4 + 6*w 3 ∧ n = 5*w 4 + 2*w 3 := by
  obtain ⟨q,e⟩ := (balance_iff w n).mp h
  rw [q]
  exact ⟨(realize (w 4) (w 3)).2, e⟩

/-- The least positive balanced record has six entries.
The fifteen-division generator cannot be composed of six-entry ones. -/
theorem minimum :
    (∃ w, EqualCuts w 2 ∧ (weights w).sum = 6) ∧
    (∀ w n, EqualCuts w n → 0 < n → 6 ≤ (weights w).sum) := by
  refine ⟨⟨record 0 1, realize 0 1⟩, ?_⟩
  intro w n h hpos
  obtain ⟨hs,hn⟩ := total_formula h
  omega

/-- Every division is represented. The difference between the largest
and smallest cut counts stays at three while the common added count
grows without bound. -/
def diluted (m : ℕ) : Weights := fun j => 1 + record 0 m j

theorem near_balance (m : ℕ) :
    (∀ i, 0 < diluted m i) ∧ counts (diluted m) = target 1 (2*m) := by
  refine ⟨fun i => Nat.add_pos_left (by decide) _, ?_⟩
  rw [classification]
  have l : weights (record 0 m) = pattern 0 m := rfl
  change [record 0 m 0, record 0 m 1, record 0 m 2, record 0 m 3,
    record 0 m 4, record 0 m 5, record 0 m 6, record 0 m 7,
    record 0 m 8, record 0 m 9, record 0 m 10, record 0 m 11,
    record 0 m 12, record 0 m 13, record 0 m 14, record 0 m 15] = _ at l
  simp only [pattern, List.cons.injEq, and_true, Nat.mul_zero, Nat.zero_add] at l
  unfold Form diluted
  repeat' apply And.intro
  all_goals omega

/-- A scale preserving all 7,4,5 ratios in integer counts is an integer.
The count at cut 2 minus the count at cut 1 gives that scale, which
equals the weight of row 9 by the imbalance theorem. -/
def ProportionalCuts (w : Weights) : Prop :=
  (counts w).map (fun v => 4 * v) = target (hits w 1) 0

theorem proportional_iff (w : Weights) :
    ProportionalCuts w ↔ Form w (w 9) 0 := by
  rw [← classification]
  have e := imbalance w
  have he (ys : List ℕ) : (ys.map (fun v => 4*v))[2]? = (ys[2]?).map (fun v => 4*v) :=
    List.getElem?_map ..
  constructor
  · intro h
    have hh := congrArg (fun c : List ℕ => c[2]?) h
    change ((counts w).map _)[2]? = _ at hh
    rw [he] at hh
    change some (4 * hits w 2) = some (5 * hits w 1 + 0) at hh
    have ht : hits w 1 = 4 * w 9 := by
      have := Option.some.inj hh
      omega
    apply List.map_injective_iff.mpr (show Function.Injective (fun v : ℕ => 4*v) from
      fun _ _ eq => Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) eq)
    unfold ProportionalCuts at h
    rw [h, ht]
    unfold target
    simp only [List.map_flatten, List.map_replicate, List.map_cons, List.map_nil]
    simp only [Nat.add_zero, List.cons.injEq, and_true]
    congr 2
    ring_nf
  · intro h
    have t : hits w 1 = 4 * w 9 + 0 := congrArg (fun c : List ℕ => c[1]!) h
    unfold ProportionalCuts
    rw [h, t]
    unfold target
    simp only [List.map_flatten, List.map_replicate, List.map_cons, List.map_nil]
    simp only [Nat.add_zero, List.cons.injEq, and_true]
    congr 2
    ring_nf

end R2D.PartI.CutBalance
