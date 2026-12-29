/-
  R²D Addendum 240. The distinction that gravitational quantization must preserve.
  Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
All finite means and ratios are represented by their numerators and
positive denominators. Equalities between ratios use cross multiplication.
The maps below are maps on native realizations. The physical choice of
one such map is a separate identification.
-/
namespace R2D.A240

section Counting

variable {m n p w v : Nat}

/-- Sum over a finite interval, with each index counted once. -/
def tally : (k : Nat) → (Fin k → Nat) → Nat
  | 0, _ => 0
  | k+1, f => f 0 + tally k (fun x => f x.succ)

theorem tally_const (n k : Nat) : tally n (fun _ => k) = n*k := by
  induction n with
  | zero => simp [tally]
  | succ n ih => rw [tally, ih, Nat.succ_mul, Nat.add_comm]

theorem tally_add (f g : Fin n → Nat) :
    tally n (fun i => f i + g i) = tally n f + tally n g := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [tally, tally, tally, ih]
    omega

theorem transpose (f : Fin n → Fin m → Nat) :
    tally n (fun i => tally m (f i)) = tally m (fun j => tally n (fun i => f i j)) := by
  induction n with
  | zero =>
    simp only [tally]
    rw [tally_const, Nat.mul_zero]
  | succ n ih =>
    simp only [tally]
    rw [tally_add, ih]

theorem tally_le (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i) :
    tally n f ≤ tally n g := by
  induction n with
  | zero => exact Nat.le_refl _
  | succ n ih =>
    rw [tally, tally]
    exact Nat.add_le_add (h 0) (ih _ _ (fun i => h i.succ))

theorem equal_terms (f g : Fin n → Nat) (h : ∀ i, f i ≤ g i)
    (ht : tally n f = tally n g) : ∀ i, f i = g i := by
  induction n with
  | zero => intro i; exact Fin.elim0 i
  | succ n ih =>
    rw [tally, tally] at ht
    have h0 := h 0
    have hl := tally_le _ _ (fun i : Fin n => h i.succ)
    exact Fin.cases (by omega) (ih _ _ (fun i => h i.succ) (by omega))

theorem single_term (i : Fin n) :
    tally n (fun j => if j = i then 1 else 0) = 1 := by
  induction n with
  | zero => exact Fin.elim0 i
  | succ n ih =>
    cases i using Fin.cases with
    | zero =>
      simp only [tally, Fin.succ_ne_zero, if_true, if_false]
      rw [tally_const, Nat.mul_zero]
    | succ i =>
      simp only [tally, Ne.symm (Fin.succ_ne_zero i), if_false, Fin.succ_inj, Nat.zero_add]
      exact ih i

def pairs (f : Fin w × Fin p → Nat) : Nat :=
  tally w (fun x => tally p (fun a => f (x,a)))

theorem pair_unit (u : Fin w × Fin p) :
    pairs (fun v => if v = u then 1 else 0) = 1 := by
  unfold pairs
  have e : (fun x : Fin w => tally p (fun a => if (x,a) = u then 1 else 0)) =
      fun x => if x = u.1 then 1 else 0 := by
    funext x
    rcases u with ⟨i,j⟩
    by_cases h : x = i
    · simp only [Prod.mk.injEq, h, true_and, if_true]
      exact single_term j
    · simp only [Prod.mk.injEq, h, false_and, if_false]
      rw [tally_const, Nat.mul_zero]
  rw [e, single_term]

theorem pair_le (f g : Fin w × Fin p → Nat) (h : ∀ u, f u ≤ g u) :
    pairs f ≤ pairs g :=
  tally_le _ _ (fun x => tally_le _ _ (fun a => h (x,a)))

theorem pair_equal_terms (f g : Fin w × Fin p → Nat) (h : ∀ u, f u ≤ g u)
    (e : pairs f = pairs g) : ∀ u, f u = g u := by
  have t := equal_terms _ _ (fun x => tally_le _ _ (fun a => h (x,a))) e
  exact fun u => equal_terms _ _ (fun a => h (u.1,a)) (t u.1) u.2

/-- The size of the identification class over y. -/
def fiber (F : Fin w × Fin p → Fin v) (y : Fin v) : Nat :=
  pairs (fun u => if y = F u then 1 else 0)

def Covers (F : Fin w × Fin p → Fin v) := ∀ y, ∃ u, F u = y
def Separates (F : Fin w × Fin p → Fin v) := ∀ u z, F u = F z → u = z

/-- The mean fiber size μ is exactly (w * p) / v. -/
theorem fiber_total (F : Fin w × Fin p → Fin v) :
    tally v (fiber F) = w*p := by
  unfold fiber pairs
  rw [transpose]
  have h : ∀ x : Fin w, tally v (fun y => tally p
      (fun a => if y = F (x,a) then 1 else 0)) = p := by
    intro x
    rw [transpose]
    simp only [single_term]
    rw [tally_const, Nat.mul_one]
  simp only [h]
  exact tally_const _ _

theorem fiber_lower (F : Fin w × Fin p → Fin v) (onto : Covers F) :
    ∀ y, 1 ≤ fiber F y := by
  intro y
  obtain ⟨u,rfl⟩ := onto y
  rw [← pair_unit u]
  apply pair_le
  intro z
  by_cases h : z = u
  · simp [h]
  · simp [h]

theorem count_bound (F : Fin w × Fin p → Fin v) (onto : Covers F) : v ≤ w*p := by
  have h := tally_le (fun _ => 1) (fiber F) (fiber_lower F onto)
  rwa [tally_const, Nat.mul_one, fiber_total] at h

theorem constant_fibers (F : Fin w × Fin p → Fin v)
    (k : Nat) (h : ∀ y, fiber F y = k) : v*k = w*p := by
  have t := fiber_total F
  rwa [show fiber F = fun _ => k from funext h, tally_const] at t

/-- Equal means at a common positive p are equivalent to equal growth
    ratios. Both means are evaluated on actual finite maps. -/
theorem same_mean_iff_same_gain {w' v' : Nat} (hp : 0 < p)
    (F : Fin w × Fin p → Fin v) (G : Fin w' × Fin p → Fin v') :
    tally v (fiber F)*v' = tally v' (fiber G)*v ↔ v*w' = v'*w := by
  rw [fiber_total, fiber_total, Nat.mul_right_comm w p v',
      Nat.mul_right_comm w' p v, Nat.mul_comm w v', Nat.mul_comm w' v]
  exact ⟨fun h => (Nat.mul_right_cancel hp h).symm,
         fun h => congrArg (· * p) h.symm⟩

theorem maximal_iff_separates (F : Fin w × Fin p → Fin v) (onto : Covers F) :
    v = w*p ↔ Separates F := by
  constructor
  · intro eq
    have allone := equal_terms (fun _ => 1) (fiber F) (fiber_lower F onto)
      (by rw [tally_const, Nat.mul_one, fiber_total, eq])
    intro u z e
    have terms := pair_equal_terms
      (fun a => if a = z then 1 else 0)
      (fun a => if F z = F a then 1 else 0)
      (by intro a; by_cases h : a = z <;> simp [h])
      ((pair_unit z).trans (allone (F z))) u
    by_cases h : u = z
    · exact h
    simp [e,h] at terms
  · intro h
    have singleton : ∀ y, fiber F y = 1 := by
      intro y
      obtain ⟨u,rfl⟩ := onto y
      have t : (fun a => if F u = F a then 1 else 0) =
          fun a => if a = u then 1 else 0 := by
        funext a
        by_cases e : a = u
        · simp [e]
        · simp [e, show F u ≠ F a from fun k => e (h _ _ k).symm]
      unfold fiber
      rw [t, pair_unit]
    simpa using constant_fibers F 1 singleton

theorem doubling_iff (F : Fin w × Fin 2 → Fin v) (onto : Covers F) :
    v = 2*w ↔ Separates F := by
  rw [Nat.mul_comm 2]
  exact maximal_iff_separates F onto

end Counting

section Records

/-- All ordered binary choices, generated with no repetition. -/
def words : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => ((words n).map (false :: ·)) ++ ((words n).map (true :: ·))

theorem ordered_count (n : Nat) : (words n).length = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [words, List.length_append, List.length_map, List.length_map, ih, Nat.pow_succ]
    omega

theorem ordered_distinct (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    rw [words]
    apply List.pairwise_append.mpr
    refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
    · exact List.Pairwise.imp (fun d h => d (List.cons.inj h).2) ih
    · exact List.Pairwise.imp (fun d h => d (List.cons.inj h).2) ih
    · intro xs hx ys hy
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp hx
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hy
      intro e
      cases e

theorem ordered_exact (n : Nat) (xs : List Bool) :
    xs ∈ words n ↔ xs.length = n := by
  induction n generalizing xs with
  | zero => simp [words]
  | succ n ih =>
    cases xs with
    | nil => simp [words]
    | cons b xs => cases b <;> simp [words, ih]

def ones (xs : List Bool) : Nat := xs.count true

theorem retained_total_stable {xs ys : List Bool} (e : ones xs = ones ys)
    (finish : List Bool) : ones (xs ++ finish) = ones (ys ++ finish) := by
  unfold ones at *
  simp only [List.count_append, e]

theorem total_exact (n t : Nat) :
    t ∈ (words n).map ones ↔ t ∈ List.range (n+1) := by
  rw [List.mem_map, List.mem_range]
  constructor
  · rintro ⟨xs,h,rfl⟩
    have e := (ordered_exact n xs).mp h
    have k : ones xs ≤ xs.length := List.count_le_length
    omega
  · intro bound
    refine ⟨List.replicate t true ++ List.replicate (n-t) false,
      (ordered_exact _ _).mpr ?_, ?_⟩
    · simp only [List.length_append, List.length_replicate]
      omega
    · simp [ones,List.count_replicate]

theorem distinct_totals (n : Nat) :
    (List.range (n+1)).Nodup ∧ (List.range (n+1)).length = n+1 ∧
    (∀ t, t ∈ (words n).map ones ↔ t ∈ List.range (n+1)) :=
  ⟨List.nodup_range, List.length_range, total_exact n⟩

/-- Same setting at each cut. The next state is the running sum
    with the latest bit added. -/
def addBit (n : Nat) : Fin (n+1) × Fin 2 → Fin (n+2)
  | (i,j) => ⟨i.val+j.val, by omega⟩

theorem addBit_covers (n : Nat) : Covers (addBit n) := by
  intro y
  by_cases h : y.val ≤ n
  · exact ⟨(⟨y.val,by omega⟩,0), Fin.ext (by simp [addBit])⟩
  · exact ⟨(⟨n,by omega⟩,1), Fin.ext (by simp [addBit]; omega)⟩

theorem addBit_gain_is_variable (n : Nat) :
    (n+2)*(n+2) > (n+3)*(n+1) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

/-- For any positive comparison unit 1/k the excess of the next
    ratio (n+2)/(n+1) over one falls below 1/k as soon as n ≥ k. -/
theorem arbitrarily_small (n k : Nat) (h : k ≤ n) :
    (n+2)*k < (n+1)*(k+1) := by
  simp only [Nat.add_mul, Nat.mul_add]
  omega

end Records

section Repetition

/-- Reduced rational change a/b, repeated from a single whole starting
    size. This isolates the argument in Addendum 228, §§6–7. -/
theorem denominator_at_depth {a b s t n : Nat} (red : Nat.gcd b a = 1)
    (eq : b^n * t = a^n * s) : b^n ∣ s := by
  have g : Nat.gcd (b^n) (a^n) = 1 :=
    Nat.gcd_pow_right_of_gcd_eq_one (Nat.gcd_pow_left_of_gcd_eq_one red)
  have h := Nat.dvd_gcd (Nat.dvd_mul_right (b^n) s)
    (show b^n ∣ a^n*s from ⟨t,eq.symm⟩)
  rwa [Nat.gcd_mul_right,g,Nat.one_mul] at h

/-- Every finite repetition obeys the same cross-multiplied relation. -/
theorem repeated_ratio {a b : Nat} {W : Nat → Nat}
    (step : ∀ i, b * W (i+1) = a * W i) (n : Nat) :
    b^n * W n = a^n * W 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_assoc, step,
        ← Nat.mul_assoc, Nat.mul_right_comm _ a _, ih, Nat.mul_right_comm]

theorem repeatable_integral {a b : Nat} {W : Nat → Nat}
    (red : Nat.gcd b a = 1) (hb : 0 < b) (start : 0 < W 0)
    (step : ∀ i, b * W (i+1) = a * W i) : b = 1 := by
  have divides := denominator_at_depth red (repeated_ratio step (W 0))
  have bound := Nat.le_of_dvd start divides
  by_cases h : 2 ≤ b
  · have lower := Nat.pow_le_pow_left h (W 0)
    have gap := Nat.lt_two_pow_self (n := W 0)
    omega
  · omega

theorem repeated_increase {a b : Nat} {W : Nat → Nat}
    (red : Nat.gcd b a = 1) (hb : 0 < b) (start : 0 < W 0)
    (step : ∀ i, b * W (i+1) = a * W i) (grow : a > b) :
    b = 1 ∧ 2 ≤ a := by
  exact ⟨repeatable_integral red hb start step, by omega⟩

theorem finite_capacity {W : Nat → Nat} (E : Nat)
    (increase : ∀ n, W n < W (n+1)) (bounded : ∀ n, W n < E) : False := by
  have lower : ∀ n, n ≤ W n := by
    intro n
    induction n with
    | zero => omega
    | succ n ih =>
      have h := increase n
      omega
  exact Nat.not_lt_of_ge (lower E) (bounded E)

/-- If k is prime, a k-fold growth cannot be decomposed into two
    nontrivial uniform refinements. -/
theorem prime_no_intermediate {x y z k a b : Nat}
    (start : 0 < x) (prime : ∀ d, d ∣ k → d = 1 ∨ d = k)
    (first : y = x*a) (second : z = y*b) (all : z = x*k) :
    y = x ∨ y = z := by
  have e : x*k = x*(a*b) := by rw [←all,second,first,Nat.mul_assoc]
  have div : a ∣ k := ⟨b,Nat.mul_left_cancel start e⟩
  rcases prime a div with u | v
  · left; rw [first,u,Nat.mul_one]
  · right; rw [first,v,all]

end Repetition

section OrderFree

/-- Pascal recursion, including the vanishing region k > n. -/
def choose : Nat → Nat → Nat
  | _, 0 => 1
  | 0, _+1 => 0
  | n+1, k+1 => choose n k + choose n (k+1)

theorem choose_above (n k : Nat) (h : n < k) : choose n k = 0 := by
  induction n generalizing k with
  | zero =>
    cases k with
    | zero => omega
    | succ j => rfl
  | succ n ih =>
    cases k with
    | zero => omega
    | succ j =>
      rw [choose,ih j (by omega),ih (j+1) (by omega)]

theorem choose_self (n : Nat) : choose n n = 1 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [choose, ih, choose_above n _ (by omega)]

def raiseFirst : List Nat → List Nat
  | [] => []
  | a :: t => (a+1) :: t

/-- p+1 bins, n occurrences. Zero first count and positive first
    count give disjoint lists. -/
def profiles : Nat → Nat → List (List Nat)
  | 0, n => [[n]]
  | p+1, 0 => [List.replicate (p+2) 0]
  | p+1, n+1 => ((profiles p (n+1)).map (0 :: ·)) ++
      ((profiles (p+1) n).map raiseFirst)

theorem profiles_count (p n : Nat) : (profiles p n).length = choose (p+n) p := by
  induction p generalizing n with
  | zero => simp [profiles,choose]
  | succ p ih =>
    induction n with
    | zero => simp only [profiles, List.length_cons,List.length_nil,Nat.add_zero,choose_self]
    | succ n hn =>
      rw [profiles, List.length_append, List.length_map, List.length_map, ih, hn,
        Nat.add_succ (p+1) n, choose, show p+(n+1) = p+1+n by omega]

theorem covers_profiles (p n : Nat) (xs : List Nat)
    (len : xs.length = p+1) (sum : xs.sum = n) : xs ∈ profiles p n := by
  induction p generalizing n xs with
  | zero =>
    cases xs with
    | nil => contradiction
    | cons a t =>
      have t0 : t = [] := List.length_eq_zero_iff.mp (by simp_all)
      subst t
      simp at sum
      simp [profiles,sum]
  | succ p ih =>
    induction n generalizing xs with
    | zero =>
      have zeros : ∀ v : List Nat, v.sum = 0 → v = List.replicate v.length 0 := by
        intro v
        induction v with
        | nil => simp
        | cons x r ir =>
          intro h
          rw [List.sum_cons] at h
          rw [List.length_cons, List.replicate_succ]
          exact List.cons.injEq _ _ _ _ |>.mpr ⟨by omega, ir (by omega)⟩
      rw [profiles, List.mem_singleton, ←len]
      exact zeros xs sum
    | succ n hn =>
      rw [profiles, List.mem_append]
      cases xs with
      | nil => contradiction
      | cons a t =>
        rw [List.length_cons] at len
        rw [List.sum_cons] at sum
        cases a with
        | zero =>
          left
          exact List.mem_map.mpr ⟨t, ih _ _ (by omega) (by omega), rfl⟩
        | succ a =>
          right
          refine List.mem_map.mpr ⟨a::t, hn _ ?_ ?_, rfl⟩
          · rw [List.length_cons]; omega
          · rw [List.sum_cons]; omega

theorem profiles_polynomial (p n : Nat) : (profiles p n).length ≤ (n+1)^p := by
  induction p generalizing n with
  | zero => simp [profiles]
  | succ p ih =>
    induction n with
    | zero => simp [profiles]
    | succ n hn =>
      rw [profiles, List.length_append, List.length_map, List.length_map,
          Nat.pow_succ _ p, Nat.mul_succ, Nat.add_comm]
      refine Nat.add_le_add ?_ (ih _)
      rw [Nat.pow_succ] at hn
      exact Nat.le_trans hn (Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (by omega) p))

theorem covered_size {xs ys : List Nat} (distinct : xs.Nodup)
    (cover : ∀ a ∈ xs, a ∈ ys) : xs.length ≤ ys.length := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    have ha := cover a (List.mem_cons_self ..)
    obtain ⟨fresh,nd⟩ := List.nodup_cons.mp distinct
    have tail := ih (ys := ys.erase a) nd (by
      intro b hb
      have d : b ≠ a := by rintro rfl; exact fresh hb
      exact (List.mem_erase_of_ne d).mpr (cover b (List.mem_cons_of_mem _ hb)))
    rw [List.length_erase_of_mem ha] at tail
    have pos := List.length_pos_of_mem ha
    rw [List.length_cons]
    omega

/-- Every attained native identity is a function of its vector of
    p+1 totals. Some profiles may be absent or identified with others. -/
def TotalsOnly (p n W : Nat) :=
  ∃ readout : List Nat → Nat, ∀ i < W, ∃ xs : List Nat,
      xs.length = p+1 ∧ xs.sum = n ∧ readout xs = i

theorem totals_bound {p n W : Nat} (h : TotalsOnly p n W) :
    W ≤ choose (p+n) p ∧ choose (p+n) p ≤ (n+1)^p := by
  obtain ⟨f,full⟩ := h
  have u := covered_size (xs := List.range W) (ys := (profiles p n).map f)
    List.nodup_range (by
      intro i hi
      obtain ⟨xs,len,sum,e⟩ := full i (List.mem_range.mp hi)
      exact List.mem_map.mpr ⟨xs,covers_profiles p n xs len sum,e⟩)
  rw [List.length_range, List.length_map] at u
  rw [←profiles_count]
  exact ⟨u,profiles_polynomial p n⟩

theorem power_margin (k : Nat) :
    (2*k+2+1)*k + 2 ≤ 2^(2*k+2) := by
  induction k with
  | zero => decide
  | succ k ih =>
    rw [show 2*(k+1)+2 = 2*k+2+2 by omega, Nat.pow_add]
    simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one] at ih ⊢
    omega

theorem power_after_margin (k t : Nat) (large : 2*k+2 ≤ t) :
    (t+1)*k + 2 ≤ 2^t := by
  obtain ⟨d,rfl⟩ := Nat.le.dest large
  clear large
  induction d with
  | zero => exact power_margin k
  | succ d ih =>
    rw [Nat.add_succ (2*k+2) d, Nat.pow_succ]
    simp only [Nat.succ_mul,Nat.add_mul, Nat.one_mul] at ih ⊢
    omega

theorem polynomial_smaller (k n : Nat) (large : 2^(2*k+2) ≤ n+1) :
    (n+1)^k < 2^n := by
  have h := power_after_margin k (n+1).log2
    ((Nat.le_log2 (show n+1 ≠ 0 by omega)).mpr large)
  have lo := Nat.log2_self_le (show n+1 ≠ 0 by omega)
  have hi : n+1 < 2^((n+1).log2+1) :=
    (Nat.log2_lt (show n+1 ≠ 0 by omega)).mp (by omega)
  apply Nat.lt_of_le_of_lt (Nat.pow_le_pow_left (Nat.le_of_lt hi) k)
  rw [←Nat.pow_mul]
  exact Nat.pow_lt_pow_of_lt (by decide) (by omega)

/-- Integer form of subexponential growth. For any fixed s, eventually
    W^s < 2^n. For W ≥ 1 and s > 0 this yields log W / n < log 2 / s. -/
theorem totals_subexponential {p n W : Nat} (h : TotalsOnly p n W)
    (s : Nat) (large : 2^(2*(p*s)+2) ≤ n+1) : W^s < 2^n := by
  have count := totals_bound h
  have b := Nat.pow_le_pow_left (Nat.le_trans count.1 count.2) s
  rw [← Nat.pow_mul] at b
  exact Nat.lt_of_le_of_lt b (polynomial_smaller _ _ large)

theorem profile_correct (p n : Nat) (xs : List Nat)
    (h : xs ∈ profiles p n) : xs.length = p+1 ∧ xs.sum = n := by
  induction p generalizing n xs with
  | zero =>
    rw [profiles, List.mem_singleton] at h
    subst xs
    simp
  | succ p ih =>
    induction n generalizing xs with
    | zero =>
      rw [profiles, List.mem_singleton] at h
      subst xs
      have z : ∀ d, (List.replicate d (0:Nat)).sum = 0 := by
        intro d
        induction d with
        | zero => rfl
        | succ d rec => rw [List.replicate_succ, List.sum_cons, Nat.zero_add, rec]
      exact ⟨List.length_replicate,z _⟩
    | succ n hn =>
      rw [profiles, List.mem_append] at h
      rcases h with h | h
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        obtain ⟨l,s⟩ := ih _ _ ht
        simp [l,s]
      · obtain ⟨t,ht,rfl⟩ := List.mem_map.mp h
        obtain ⟨l,s⟩ := hn _ ht
        cases t with
        | nil => contradiction
        | cons a t =>
          simp only [List.length_cons,List.sum_cons,raiseFirst] at l s ⊢
          omega

theorem raise_injective {x y : List Nat} (e : raiseFirst x = raiseFirst y) :
    x = y := by
  cases x <;> cases y <;> simp [raiseFirst] at e ⊢ <;> simp [e]

theorem profiles_distinct (p n : Nat) : (profiles p n).Nodup := by
  induction p generalizing n with
  | zero => simp [profiles]
  | succ p ih =>
    induction n with
    | zero => simp [profiles]
    | succ n hn =>
      rw [profiles]
      apply List.pairwise_append.mpr
      refine ⟨List.pairwise_map.mpr ?_,List.pairwise_map.mpr ?_,?_⟩
      · exact List.Pairwise.imp (fun d h => d (List.cons.inj h).2) (ih _)
      · exact List.Pairwise.imp (fun d h => d (raise_injective h)) hn
      · intro xs hx ys hy
        obtain ⟨a,_,rfl⟩ := List.mem_map.mp hx
        obtain ⟨b,_,rfl⟩ := List.mem_map.mp hy
        cases b <;> simp [raiseFirst]

/-- No fixed growing rational multiplier persists in a count of
    realizations indexed by the totals alone. -/
theorem no_fixed_increase {p a b : Nat} {W : Nat → Nat}
    (totals : ∀ n, TotalsOnly p n (W n))
    (start : 0 < W 0) (red : Nat.gcd b a = 1) (hb : 0 < b)
    (step : ∀ i, b * W (i+1) = a * W i) (grow : a > b) : False := by
  obtain ⟨rfl,a2⟩ := repeated_increase red hb start step grow
  let n := 2^(2*(p*1)+2)
  have h := totals_subexponential (totals n) 1 (Nat.le_succ n)
  rw [Nat.pow_one] at h
  have eq := repeated_ratio step n
  rw [Nat.one_pow,Nat.one_mul] at eq
  have low := Nat.mul_le_mul (Nat.pow_le_pow_left a2 n) start
  rw [Nat.mul_one,←eq] at low
  exact Nat.not_lt_of_ge low h

/-- A single total profile supports at least the average number of identities.
    Choose one supporting word for each of the W identities and let slot
    give the index of its profile. The profile need not determine the identity. -/
theorem many_same_profile {W B : Nat} (hb : 0 < B) (slot : Fin W → Fin B) :
    ∃ j, W ≤ B * tally W (fun i => if j = slot i then 1 else 0) := by
  let freq (j : Fin B) := tally W (fun i => if j = slot i then 1 else 0)
  have sum : tally B freq = W := by
    unfold freq
    rw [transpose]
    simp only [single_term, tally_const, Nat.mul_one]
  have scale : ∀ n (f : Fin n → Nat), tally n (fun i => B * f i) = B * tally n f := by
    intro n
    induction n with
    | zero => intro f; simp [tally]
    | succ n ih =>
      intro f
      rw [tally, tally, Nat.mul_add, ← ih (fun i => f i.succ)]
  apply Classical.byContradiction
  intro no
  have strict : ∀ j, B * freq j + 1 ≤ W := fun j => Nat.lt_of_not_ge (fun h => no ⟨j,h⟩)
  have total := tally_le (fun j => B * freq j + 1) (fun _ => W) strict
  rw [tally_add (fun j => B * freq j) (fun _ => 1), scale B freq,
    sum, tally_const, Nat.mul_one, tally_const] at total
  omega

end OrderFree
end R2D.A240
