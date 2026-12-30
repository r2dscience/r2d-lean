import Std

/-!
# Counting forward from a positive integer

The entry at zero of a reading is never used. An entire continuation includes
the value now and the answer after every possible number of unit advances.
The codomain need not be finite.
-/
namespace R2D247

variable {A : Type} {F : Nat → A}

def profile (F : Nat → A) (n : Nat) : Nat → A := fun t => F (n + t)

/-- A finite list covers every continuation from a positive start. -/
def FiniteProfiles (F : Nat → A) : Prop :=
  ∃ rows : List (Nat → A), ∀ n, 0 < n → profile F n ∈ rows

def From (F : Nat → A) (i d : Nat) : Prop :=
  ∀ n, i ≤ n → F (n + d) = F n

def Period (F : Nat → A) (d : Nat) : Prop := 0 < d ∧ From F 1 d

def LeastPeriod (F : Nat → A) (M : Nat) : Prop :=
  Period F M ∧ ∀ d, Period F d → M ≤ d

/-- A finite range on a tail forces two equal values in that tail. -/
theorem repeat_on_tail {X : Type} (g : Nat → X) (xs : List X) (k : Nat)
    (h : ∀ n, k ≤ n → g n ∈ xs) :
    ∃ i j, k ≤ i ∧ i < j ∧ g i = g j := by
  induction xs generalizing k with
  | nil => exact False.elim (List.not_mem_nil (h k (Nat.le_refl k)))
  | cons x xs ih =>
    by_cases hx : ∃ n, k ≤ n ∧ g n = x
    · obtain ⟨n, hn, he⟩ := hx
      by_cases hy : ∃ m, n < m ∧ g m = x
      · obtain ⟨m, hm, hf⟩ := hy
        exact ⟨n, m, hn, hm, he.trans hf.symm⟩
      · obtain ⟨i, j, hi, hij, hEq⟩ := ih (n+1) (by
          intro m hm
          exact (List.mem_cons.mp (h m (by omega))).resolve_left
            (fun e => hy ⟨m, hm, e⟩))
        exact ⟨i, j, by omega, hij, hEq⟩
    · apply ih k
      intro n hn
      exact (List.mem_cons.mp (h n hn)).resolve_left (fun e => hx ⟨n, hn, e⟩)

theorem from_equal_profiles {i j : Nat} (hij : i < j) (h : profile F i = profile F j) :
    From F i (j-i) := by
  intro n hn
  have e : F (i + (n-i)) = F (j + (n-i)) := congrFun h (n-i)
  rwa [show i + (n-i) = n by omega, show j + (n-i) = n + (j-i) by omega, eq_comm] at e

theorem finite_implies_eventual (h : FiniteProfiles F) :
    ∃ i d, 0 < i ∧ 0 < d ∧ From F i d := by
  obtain ⟨rows, hc⟩ := h
  obtain ⟨i, j, hi, hij, he⟩ := repeat_on_tail (profile F) rows 1 hc
  exact ⟨i, j-i, hi, by omega, from_equal_profiles hij he⟩

theorem From.multiples {i d : Nat} (h : From F i d) {n : Nat} (hn : i ≤ n) (k : Nat) :
    F (n + d*k) = F n := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ← Nat.add_assoc, h _ (by omega), ih]

theorem Period.congruent {d n m : Nat} (h : Period F d) (hn : 0 < n) (hm : 0 < m)
    (e : n % d = m % d) : F n = F m := by
  have hn' := h.2.multiples hn (m / d)
  have hm' := h.2.multiples hm (n / d)
  have key : n + d*(m/d) = m + d*(n/d) := by
    have := Nat.mod_add_div n d
    have := Nat.mod_add_div m d
    omega
  exact hn'.symm.trans ((congrArg F key).trans hm')

theorem Period.same_profile {d n m : Nat} (h : Period F d) (hn : 0 < n) (hm : 0 < m)
    (e : n % d = m % d) : profile F n = profile F m := by
  funext t
  apply h.congruent (Nat.add_pos_left hn t) (Nat.add_pos_left hm t)
  rw [← Nat.mod_add_mod n, e, Nat.mod_add_mod]

theorem Period.finite {d : Nat} (h : Period F d) : FiniteProfiles F := by
  refine ⟨(List.range d).map (fun r => profile F (r+d)), ?_⟩
  intro n hn
  apply List.mem_map.mpr
  refine ⟨n % d, List.mem_range.mpr (Nat.mod_lt n h.1), ?_⟩
  exact h.same_profile (Nat.add_pos_right _ h.1) hn (by rw [Nat.add_mod_right, Nat.mod_mod])

theorem exists_least_period {d : Nat} (h : Period F d) : ∃ M, LeastPeriod F M := by
  induction d using Nat.strongRecOn with
  | ind d ih =>
    by_cases h' : ∃ k, k < d ∧ Period F k
    · obtain ⟨k, hk, hp⟩ := h'
      exact ih k hk hp
    · exact ⟨d, h, fun k hp => Nat.le_of_not_lt (fun he => h' ⟨k, he, hp⟩)⟩

theorem LeastPeriod.divides {M d : Nat} (h : LeastPeriod F M) (p : Period F d) :
    M ∣ d := by
  apply Nat.dvd_of_mod_eq_zero
  by_cases hz : d % M = 0
  · exact hz
  have pr : Period F (d % M) := by
    refine ⟨by omega, ?_⟩
    intro n hn
    have e := h.1.2.multiples (show 1 ≤ n + d % M by omega) (d / M)
    rw [Nat.add_assoc, Nat.mod_add_div, p.2 n hn] at e
    exact e.symm
  exact False.elim (Nat.not_le_of_lt (Nat.mod_lt d h.1.1) (h.2 _ pr))

/-- If a period is already known, a return in the tail works at every start. -/
theorem Period.promote {M i d : Nat} (h : Period F M) (hd : 0 < d)
    (p : From F i d) : Period F d := by
  refine ⟨hd, ?_⟩
  intro n hn
  have hle := Nat.le_mul_of_pos_left i h.1
  have e := p (n + M*i) (by omega)
  rw [show n + M*i + d = n + d + M*i by omega,
      h.2.multiples (show 1 ≤ n + d by omega), h.2.multiples hn] at e
  exact e

theorem LeastPeriod.of_equal_profiles {M n m : Nat} (h : LeastPeriod F M)
    (hnm : n < m) (he : profile F n = profile F m) : n % M = m % M := by
  have hd := h.divides (h.1.promote (by omega) (from_equal_profiles hnm he))
  obtain ⟨k, hk⟩ := hd
  have hw : m = n + M*k := by omega
  rw [hw, Nat.add_mul_mod_self_left]

/-- Exactly M distinct rows, classified by the ordinary residues. -/
theorem LeastPeriod.profile_iff {M n m : Nat} (h : LeastPeriod F M)
    (hn : 0 < n) (hm : 0 < m) : profile F n = profile F m ↔ n % M = m % M := by
  refine ⟨fun e => ?_, h.1.same_profile hn hm⟩
  rcases Nat.lt_trichotomy n m with lt | eq | gt
  · exact h.of_equal_profiles lt e
  · rw [eq]
  · exact (h.of_equal_profiles gt e.symm).symm

end R2D247
