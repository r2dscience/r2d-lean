import Std

/-!
Arithmetic cost of a geometric distinction.
The two coordinates at an ordinary position are forced by swapping those
at the preceding position. At the seam the swap is followed by doubling.
We enumerate the initial pairs. The recurrence then fixes the whole record.
All depth comparisons below use units of log 3 and cleared denominators.
-/
namespace R2D.Addendum254

def walk {A : Type} : Nat → A × A → A × A
  | 0, z => z
  | k+1, z => (walk k z).swap

def seam {A : Type} (d : A → A) (z : A × A) := (d z.2, d z.1)

def closed {A : Type} (d : A → A) (D : Nat) (z : A × A) : Prop :=
  z = seam d (walk (D-1) z)

theorem walk_even {A : Type} (k : Nat) (z : A × A) :
    walk (2*k) z = z := by
  induction k with
  | zero => simp [walk]
  | succ k ih => rw [Nat.mul_succ, walk, walk, ih]; rfl

theorem odd_stage (n : Nat) : ∃ k, 3^n = 2*k+1 := by
  induction n with
  | zero => exact ⟨0, rfl⟩
  | succ n ih =>
    obtain ⟨k, hk⟩ := ih
    exact ⟨3*k+1, by rw [Nat.pow_succ,hk]; omega⟩

theorem closure_iff {A : Type} (d : A → A) (n : Nat) (z : A × A) :
    closed d (3^n) z ↔ z.2 = d z.1 ∧ d (d z.1) = z.1 := by
  obtain ⟨k, hk⟩ := odd_stage n
  rcases z with ⟨a,b⟩
  rw [closed, hk, Nat.add_sub_cancel, walk_even]
  simp only [seam, Prod.mk.injEq]
  constructor
  · rintro ⟨ha,hb⟩
    exact ⟨hb, by rw [← hb, ← ha]⟩
  · rintro ⟨hb,ha⟩
    exact ⟨by rw [hb,ha], hb⟩

theorem integral_intersection (n : Nat) (z : Int × Int) :
    closed (fun x => 2*x) (3^n) z ↔ z = (0,0) := by
  rcases z with ⟨x,y⟩
  rw [closure_iff]
  simp only [Prod.mk.injEq]
  omega

def dbl (m x : Nat) := 2*x % m

theorem double_twice {x m : Nat} (hx : x < m) :
    dbl m (dbl m x) = x ↔ x = 0 ∨ 3*x = m ∨ 3*x = 2*m := by
  unfold dbl
  rw [Nat.mul_mod_mod, ← Nat.mul_assoc]
  by_cases h : 4*x < m
  · rw [Nat.mod_eq_of_lt (show 2*2*x < m by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (show 2*2*x ≥ m by omega)]
  by_cases h' : 4*x - m < m
  · rw [Nat.mod_eq_of_lt (show 2*2*x-m < m by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (show 2*2*x-m ≥ m by omega)]
  by_cases h'' : 4*x - m - m < m
  · rw [Nat.mod_eq_of_lt (show 2*2*x-m-m < m by omega)]
    omega
  rw [Nat.mod_eq_sub_mod (show 2*2*x-m-m ≥ m by omega)]
  rw [Nat.mod_eq_of_lt (show 2*2*x-m-m-m < m by omega)]
  omega

def intersection (n m : Nat) (z : Nat × Nat) : Prop :=
  z.1 < m ∧ z.2 < m ∧ closed (dbl m) (3^n) z

theorem residue_iff (n m x y : Nat) :
    intersection n m (x,y) ↔
    x < m ∧ y = dbl m x ∧ (x = 0 ∨ 3*x = m ∨ 3*x = 2*m) := by
  unfold intersection
  rw [closure_iff]
  constructor
  · rintro ⟨hx,_,hy,he⟩
    exact ⟨hx,hy,(double_twice hx).mp he⟩
  · rintro ⟨hx,hy,he⟩
    exact ⟨hx, hy.symm ▸ Nat.mod_lt _ (Nat.zero_lt_of_lt hx), hy,
      (double_twice hx).mpr he⟩

def HasCount {A : Type} (P : A → Prop) (c : Nat) : Prop :=
  ∃ l : List A, l.Nodup ∧ (∀ z, P z ↔ z ∈ l) ∧ l.length = c

theorem three_residues (n q : Nat) (hq : 0 < q) :
    HasCount (intersection n (3*q)) 3 := by
  refine ⟨[(0,0), (q,dbl (3*q) q), (2*q,dbl (3*q) (2*q))], ?_, ?_, rfl⟩
  · simp [List.Nodup]; omega
  · rintro ⟨x,y⟩
    rw [residue_iff]
    simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq]
    have hz : dbl (3*q) 0 = 0 := by simp [dbl]
    constructor
    · rintro ⟨hx,hy,h⟩
      rcases show x = 0 ∨ x = q ∨ x = 2*q by omega with h0|h1|h2
      · exact Or.inl ⟨h0,by rw [hy,h0,hz]⟩
      · exact Or.inr (Or.inl ⟨h1,by rw [hy,h1]⟩)
      · exact Or.inr (Or.inr ⟨h2,by rw [hy,h2]⟩)
    · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> simp [hz] <;> omega

theorem single_residue (n m : Nat) (hm : 0 < m) (h : m % 3 ≠ 0) :
    HasCount (intersection n m) 1 := by
  refine ⟨[(0,0)], by simp, ?_, rfl⟩
  rintro ⟨x,y⟩
  rw [residue_iff]
  simp only [List.mem_singleton, Prod.mk.injEq]
  have hz : dbl m 0 = 0 := by simp [dbl]
  constructor
  · rintro ⟨hx,hy,he⟩
    have : x = 0 := by omega
    exact ⟨this,by rw [hy,this,hz]⟩
  · rintro ⟨rfl,rfl⟩
    exact ⟨hm,hz.symm,Or.inl rfl⟩

theorem intersection_count (n m : Nat) (hm : 0 < m) :
    HasCount (intersection n m) (if m % 3 = 0 then 3 else 1) := by
  split
  · rename_i h
    obtain ⟨q,rfl⟩ := Nat.dvd_of_mod_eq_zero h
    exact three_residues n q (by omega)
  · exact single_residue n m hm ‹_›

theorem prime_three_tower (n j : Nat) :
    HasCount (intersection n (3^(j+1))) 3 := by
  rw [Nat.pow_succ, Nat.mul_comm]
  exact three_residues _ _ (Nat.pow_pos (by decide))

/-- Multiplication by a positive integer does not repeat a listed coefficient. -/
theorem nodup_multiples (m : Nat) (hm : 0 < m) {l : List Nat} (h : l.Nodup) :
    (l.map (fun i => m*i)).Nodup := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨h₀,h₁⟩ := List.nodup_cons.mp h
    rw [List.map_cons,List.nodup_cons]
    refine ⟨?_, ih h₁⟩
    intro hx
    obtain ⟨y,hy,he⟩ := List.mem_map.mp hx
    exact h₀ ((Nat.mul_left_cancel hm he) ▸ hy)

theorem count_multiples (m b : Nat) (hm : 0 < m) :
    HasCount (fun x => x < m*b ∧ m ∣ x) b := by
  refine ⟨(List.range b).map (fun i => m*i),
    nodup_multiples m hm List.nodup_range, ?_, by simp⟩
  intro x
  rw [List.mem_map]
  constructor
  · rintro ⟨hlt,⟨y,rfl⟩⟩
    exact ⟨y, List.mem_range.mpr (Nat.lt_of_mul_lt_mul_left hlt), rfl⟩
  · rintro ⟨y,hy,rfl⟩
    exact ⟨Nat.mul_lt_mul_of_pos_left (List.mem_range.mp hy) hm, Nat.dvd_mul_right _ _⟩

/-- In digit coordinates on the P-adic quotient, r shifts append r zero digits. -/
def blind (j r x : Nat) := x < 3^j ∧ 3^j ∣ 3^r*x

theorem blind_iff (j r x : Nat) :
    blind j r x ↔ x < 3^(j-r)*3^(min j r) ∧ 3^(j-r) ∣ x := by
  unfold blind
  rw [← Nat.pow_add, show j-r + min j r = j by omega]
  by_cases h : j ≤ r
  · rw [Nat.sub_eq_zero_of_le h, Nat.pow_zero]
    have hw : 3^j ∣ 3^r := by
      refine ⟨3^(r-j), ?_⟩
      rw [← Nat.pow_add, Nat.add_sub_of_le h]
    exact ⟨fun h₀ => ⟨h₀.1, Nat.one_dvd _⟩,
      fun h₀ => ⟨h₀.1,Nat.dvd_trans hw (Nat.dvd_mul_right _ _)⟩⟩
  · have h₁ : 3^j = 3^r*3^(j-r) := by
      rw [← Nat.pow_add, Nat.add_sub_of_le (by omega : r ≤ j)]
    constructor
    · rintro ⟨hx,hd⟩
      rw [h₁] at hd
      exact ⟨hx,Nat.dvd_of_mul_dvd_mul_left (Nat.pow_pos (by decide)) hd⟩
    · rintro ⟨hx,hd⟩
      refine ⟨hx, ?_⟩
      rw [h₁]
      exact Nat.mul_dvd_mul_left _ hd

theorem fractional_kernel (j r : Nat) :
    HasCount (blind j r) (3^(min j r)) := by
  have h : blind j r = (fun x => x < 3^(j-r)*3^(min j r) ∧ 3^(j-r) ∣ x) :=
    funext fun x => propext (blind_iff j r x)
  rw [h]
  exact count_multiples _ _ (Nat.pow_pos (by decide))

/-- Numerator of the rank distance at depth u/v. Denominator is 3^n * u. -/
def visible (n u v : Nat) := 3^n*u - v

theorem half_recovery (n u v : Nat) (hu : 0 < u) :
    3^n*u ≤ 2 * visible n u v ↔ 2*v ≤ 3^n*u := by
  have : 0 < 3^n*u := Nat.mul_pos (Nat.pow_pos (by decide)) hu
  unfold visible
  omega

theorem scale_covariance (n u v : Nat) :
    visible (n+1) u (3*v) = 3 * visible n u v := by
  unfold visible
  rw [Nat.pow_succ, Nat.mul_comm (3^n), Nat.mul_assoc, Nat.mul_sub]

theorem stage_lower_bound (n : Nat) : n < 3^n := by
  induction n with
  | zero => decide
  | succ n ih => rw [Nat.pow_succ]; omega

/-- A fixed depth loses less than 1/N of the generic distance for all late stages. -/
theorem fixed_depth_recovers (u v N n : Nat) (hu : 0 < u) (hn : N*v ≤ n) :
    N * (3^n*u - visible n u v) < 3^n*u := by
  have h1 : 3^n*u - visible n u v ≤ v := by unfold visible; omega
  have h2 := Nat.mul_le_mul_left N h1
  have h3 := Nat.mul_le_mul_left (3^n) (show 1 ≤ u from hu)
  have h4 := stage_lower_bound n
  omega

/-- At every fixed stage a whole interval of small positive depths is blind. -/
theorem fixed_stage_blind (n u v : Nat) (h : 3^n*u ≤ v) :
    visible n u v = 0 := Nat.sub_eq_zero_of_le h

/-- At depth j/(D*r), the formula for visible distance has exactly the
numerator dictated by the r-shift kernel, up to the common denominator D. -/
theorem depth_from_digits (n j r : Nat) :
    visible n j (3^n*r) = 3^n * (j - min j r) := by
  unfold visible
  rw [show j - min j r = j-r by omega,Nat.mul_sub]

/-- Multiplying the lost fraction by the depth leaves min(j,r)/(D*r).
After clearing the denominator, the optimum r is reached exactly for j ≥ r. -/
theorem cost_optimum (j r : Nat) :
    j - (j - min j r) ≤ r ∧ (j - (j - min j r) = r ↔ r ≤ j) := by omega

/-- In units of log(3)/2, the normalized optimum is less than 1/N for n ≥ N. -/
theorem cost_vanishes (N n r : Nat) (hr : 0 < r) (hN : N ≤ n) :
    N * min r r < 3^n * r := by
  rw [Nat.min_self]
  exact Nat.mul_lt_mul_of_pos_right (Nat.lt_of_le_of_lt hN (stage_lower_bound n)) hr

end R2D.Addendum254
