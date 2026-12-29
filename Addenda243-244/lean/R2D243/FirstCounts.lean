/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 243, §§2–3. Low coefficients and the first two-passage cycles

Truncate q*j = E4^3 ∏(1-q^n)^(-24) after q^5. Jet is an ordered list of
coefficients from q^0 up. The formulas for E4 and j are inputs. All low
coefficients are evaluated in the kernel. No modular library is assumed.
-/
namespace R2D243.FirstCounts

abbrev Jet := List Nat

def conv (f g : Jet) : Jet :=
  (List.range 6).map fun n =>
    ((List.range (n+1)).map fun k => f[k]?.getD 0 * g[n-k]?.getD 0).sum

def e4 : Jet :=
  1 :: ((List.range 5).map fun n =>
    240 * (((List.range (n+1)).map fun k =>
      if (k+1) ∣ (n+1) then (k+1)^3 else 0).sum))

/-- Through degree five, (1-q)^(-24) has these six coefficients.
The recurrence is checked below. -/
def binomialRow : Jet := [1, 24, 300, 2600, 17550, 98280]

theorem binomial_recurrence : binomialRow[0]? = some 1 ∧
    ∀ i : Fin 5, (i.val + 1) * binomialRow[i.val+1]?.getD 0 =
      (24 + i.val) * binomialRow[i.val]?.getD 0 := by decide

def factor (k : Nat) : Jet :=
  (List.range 6).map fun i => if k ∣ i then binomialRow[i/k]?.getD 0 else 0

def qj : Jet := [1,2,3,4,5].foldl (fun f n => conv f (factor n)) (conv (conv e4 e4) e4)

theorem eisenstein_terms : e4 = [1,240,2160,6720,17520,30240] := by decide

set_option maxHeartbeats 1500000 in
theorem first_coefficients :
    qj = [1,744,196884,21493760,864299970,20245856256] := by decide

/-- The dimension W_n is the coefficient of q^(n+1) in q*j for n > 0. -/
def Matches (W : Nat → Nat) : Prop :=
  ∀ n, 1 ≤ n → n ≤ 4 → qj[n+1]? = some (W n)

theorem first_four {W : Nat → Nat} (h : Matches W) :
    W 1 = 196884 ∧ W 2 = 21493760 ∧ W 3 = 864299970 ∧ W 4 = 20245856256 := by
  have a := h 1 (by decide) (by decide)
  have b := h 2 (by decide) (by decide)
  have c := h 3 (by decide) (by decide)
  have d := h 4 (by decide) (by decide)
  rw [first_coefficients] at a b c d
  exact ⟨(Option.some.inj a).symm, (Option.some.inj b).symm,
    (Option.some.inj c).symm, (Option.some.inj d).symm⟩

/-- Two labels give a primitive word exactly when they differ.
Choose their increasing order as a representative modulo rotation. -/
def canonical (a b : Nat) := if a < b then (a,b) else (b,a)

theorem rotation_classes (a b c d : Nat) :
    canonical a b = canonical c d ↔ (a = c ∧ b = d) ∨ (a = d ∧ b = c) := by
  unfold canonical
  split <;> split <;> simp only [Prod.mk.injEq] <;> omega

theorem increasing_iff (a b : Nat) :
    (canonical a b).1 < (canonical a b).2 ↔ a ≠ b := by
  unfold canonical
  split <;> simp only <;> omega

/-- Enumerate the distinct increasing representatives by their larger label. -/
def pairs (n : Nat) := (List.range n).flatMap fun j =>
  (List.range j).map fun i => (i,j)

theorem pairs_spec {i j n : Nat} : (i,j) ∈ pairs n ↔ i < j ∧ j < n := by
  constructor
  · intro h
    obtain ⟨a, ha, hu⟩ := List.mem_flatMap.mp h
    obtain ⟨b, hb, e⟩ := List.mem_map.mp hu
    cases e
    exact ⟨List.mem_range.mp hb, List.mem_range.mp ha⟩
  · rintro ⟨h,k⟩
    exact List.mem_flatMap.mpr ⟨j, List.mem_range.mpr k,
      List.mem_map.mpr ⟨i, List.mem_range.mpr h, rfl⟩⟩

theorem append_row (n : Nat) :
    pairs (n+1) = pairs n ++ (List.range n).map (fun i => (i,n)) := by
  simp [pairs, List.range_succ]

theorem no_duplicate_pairs (n : Nat) : (pairs n).Nodup := by
  induction n with
  | zero => simp [pairs]
  | succ n ih =>
    rw [append_row, List.Nodup, List.pairwise_append]
    refine ⟨ih, ?_, ?_⟩
    · rw [List.pairwise_map]
      exact List.Pairwise.imp (fun h eq => h (congrArg Prod.fst eq)) List.nodup_range
    rintro ⟨i,j⟩ hin
    have hj := (pairs_spec.mp hin).2
    intro same hs eq
    obtain ⟨k, _, rfl⟩ := List.mem_map.mp hs
    have : j = n := congrArg Prod.snd eq
    omega

theorem twice_length (n : Nat) : 2 * (pairs n).length + n = n*n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [append_row, List.length_append, List.length_map, List.length_range,
      Nat.add_mul, Nat.mul_add n, Nat.one_mul, Nat.mul_one]
    omega

theorem triangular (n : Nat) : (pairs n).length = n*(n-1)/2 := by
  cases n with
  | zero => rfl
  | succ k =>
    have t := twice_length (k+1)
    rw [Nat.mul_add, Nat.mul_one] at t
    rw [Nat.add_sub_cancel]
    omega

/-- Equation (243.2) without enumerating nineteen billion representatives. -/
theorem two_passage_count {W : Nat → Nat} (h : Matches W) :
    (pairs (W 1)).length = 19381556286 ∧ W 3 + (pairs (W 1)).length = W 4 := by
  obtain ⟨a,_,c,d⟩ := first_four h
  rw [triangular, a, c, d]
  decide

/-- A one-passage class at (1,4) and a class at (2,2) may have the
same total size, but even a map preserving length is impossible. -/
inductive Square (W : Nat → Nat) where
  | one (x : Fin (W 3))
  | two (i j : Nat) (lt : i < j) (bound : j < W 1)

def length22 {W : Nat → Nat} : Square W → Nat
  | .one _ => 1
  | .two .. => 2

def length14 {W : Nat → Nat} (_ : Fin (W 4)) : Nat := 1

theorem no_length_preserving_map {W : Nat → Nat} (h : Matches W) :
    ¬ ∃ f : Square W → Fin (W 4), ∀ s, length22 s = length14 (W := W) (f s) := by
  have h1 := (first_four h).1
  rintro ⟨_, eq⟩
  have bad : 2 = 1 := eq (.two 0 1 (by decide) (by omega))
  contradiction

end R2D243.FirstCounts
