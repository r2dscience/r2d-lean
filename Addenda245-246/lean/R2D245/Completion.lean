/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 245. The last position of a complete group

Integer coefficients retain the exact count before any reduction.
The coefficient at i is the coefficient of q^i. The first occurrence is at i=0.
Here Φₚ is substitution q ↦ qᵖ. It represents arithmetic Frobenius on
coefficients reduced to the prime field when p is prime. The identities in
this file require only positive integral block lengths.
-/

namespace R2D245.Completion

abbrev Series := Nat → Int

def blank : Series := fun _ => 0
def plus (f g : Series) : Series := fun i => f i + g i
def scale (c : Int) (f : Series) : Series := fun i => c * f i
def mono (i : Nat) : Series := fun k => if k = i then 1 else 0
def shift (r : Nat) (f : Series) : Series := fun k => if r ≤ k then f (k-r) else 0

/-- [n]q = 1 + q + ... + q^(n-1), with [0]q = 0. -/
def record (n : Nat) : Series := fun i => if i < n then 1 else 0

/-- Φₚ f = f(qᵖ) on coefficients. -/
def phi (p : Nat) (f : Series) : Series :=
  fun k => if k % p = 0 then f (k / p) else 0

/-- Multiply a series by [n]q by adding each of its n translates. -/
def timesBlock : Nat → Series → Series
  | 0, _ => blank
  | n+1, f => plus (timesBlock n f) (shift n f)

/-- Index of the last subordinate position of group j, with j starting at 0. -/
def endpoint (p j : Nat) := j * p + (p-1)

/-- Cartier section at residue p-1. -/
def complete (p : Nat) (f : Series) : Series := fun j => f (endpoint p j)

variable {p : Nat}

theorem shift_phi (hp : 0 < p) (f : Series) (k r : Nat) (hr : r < p) :
    shift r (phi p f) k = if k % p = r then f (k / p) else 0 := by
  unfold shift phi
  by_cases e : k % p = r
  · have h := Nat.div_add_mod k p
    rw [e] at h
    rw [if_pos (by omega : r ≤ k), if_pos e,
        show k-r = p * (k / p) by omega, Nat.mul_mod_right, if_pos rfl,
        Nat.mul_div_cancel_left _ hp]
  · rw [if_neg e]
    split
    · rename_i le
      apply if_neg
      intro h
      have eq : k = r + p * ((k-r) / p) := by
        have := Nat.div_add_mod (k-r) p
        omega
      apply e
      calc
        k % p = (r + p * ((k-r) / p)) % p := congrArg (· % p) eq
        _ = r := by rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hr]
    · rfl

theorem partial_expansion (hp : 0 < p) (f : Series) (k n : Nat) (hn : n ≤ p) :
    timesBlock n (phi p f) k = if k % p < n then f (k / p) else 0 := by
  induction n with
  | zero => simp [timesBlock, blank]
  | succ n ih =>
    rw [timesBlock, plus, ih (by omega), shift_phi hp f k n (by omega)]
    repeat' first | split | omega

/-- [p]q Φₚ f repeats each coefficient of f exactly p times. -/
theorem expansion (hp : 0 < p) (f : Series) (k : Nat) :
    timesBlock p (phi p f) k = f (k / p) := by
  rw [partial_expansion hp f k p (Nat.le_refl _), if_pos (Nat.mod_lt k hp)]

theorem endpoint_div (hp : 0 < p) (j : Nat) : endpoint p j / p = j := by
  apply Nat.div_eq_of_lt_le
  · unfold endpoint
    omega
  · rw [Nat.succ_mul]
    unfold endpoint
    omega

/-- Cₚ([p]q Φₚ f) = f. No assumption of constant coefficients. -/
theorem completion_identity (hp : 0 < p) (f : Series) :
    complete p (timesBlock p (phi p f)) = f := by
  funext j
  rw [complete, expansion hp, endpoint_div hp]

/-- Substitution alone places marks at block beginnings. For p > 1 the
completion section sees none, so it is not the inverse of Φₚ alone. -/
theorem substitution_alone (hp : 1 < p) (f : Series) :
    complete p (phi p f) = blank := by
  funext k
  have e : endpoint p k % p = p-1 := by
    unfold endpoint
    rw [Nat.mul_comm, Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  simp only [complete, phi, blank, e, if_neg (show p-1 ≠ 0 by omega)]

theorem expanded_record (hp : 0 < p) (n : Nat) :
    timesBlock p (phi p (record n)) = record (n*p) := by
  funext k
  rw [expansion hp]
  simp only [record, Nat.div_lt_iff_lt_mul hp]

/-- At the final cut of an arbitrary record, the residual positions follow
the complete blocks. The formula holds over ℤ, prior to taking residues. -/
theorem record_decomposition (hp : 0 < p) (n : Nat) :
    record n = plus (timesBlock p (phi p (record (n / p))))
                    (shift (n / p * p) (record (n % p))) := by
  have e : n / p * p + n % p = n := by rw [Nat.mul_comm, Nat.div_add_mod]
  rw [expanded_record hp]
  funext k
  simp only [plus, shift, record]
  repeat' first | split | omega

theorem complete_record (hp : 0 < p) (n : Nat) :
    complete p (record n) = record (n / p) := by
  funext j
  have e : endpoint p j < n ↔ j < n / p := by
    change endpoint p j < n ↔ j+1 ≤ n / p
    rw [Nat.le_div_iff_mul_le hp, Nat.succ_mul]
    unfold endpoint
    omega
  simp only [complete, record, e]

/-- Reading every b-th completion at the a-th endpoint, or reversing
the two assignments, selects the same original positions. -/
theorem complete_comp {a b : Nat} (ha : 0 < a) (hb : 0 < b) (f : Series) :
    complete a (complete b f) = complete (a*b) f := by
  funext j
  unfold complete
  apply congrArg f
  unfold endpoint
  have prod := Nat.mul_pos ha hb
  rw [Nat.add_mul, Nat.mul_sub_right_distrib, Nat.one_mul, Nat.mul_assoc]
  have bound := Nat.mul_le_mul_right b (show 1 ≤ a from ha)
  rw [Nat.one_mul] at bound
  omega

theorem order_independent {a b : Nat} (ha : 0 < a) (hb : 0 < b) (f : Series) :
    complete a (complete b f) = complete b (complete a f) := by
  rw [complete_comp ha hb, complete_comp hb ha, Nat.mul_comm a b]

theorem complete_shift (hp : 0 < p) (f : Series) :
    complete p (shift p f) = shift 1 (complete p f) := by
  funext j
  cases j with
  | zero => simp [complete, shift, endpoint, show ¬ p ≤ p - 1 by omega]
  | succ j =>
    have e : endpoint p (j+1) = endpoint p j + p := by
      simp only [endpoint, Nat.succ_mul]
      omega
    simp [complete, shift, e]

/-- A finite record has no nonzero terms past some bound. -/
def Polynomial (f : Series) : Prop := ∃ n, ∀ i, n ≤ i → f i = 0

/-- Only finite inputs constrain the candidate linear operator. -/
structure Laws (p : Nat) (T : Series → Series) : Prop where
  additive : ∀ f g, Polynomial f → Polynomial g → T (plus f g) = plus (T f) (T g)
  homogeneous : ∀ c f, Polynomial f → T (scale c f) = scale c (T f)
  unfinished : ∀ n, n < p → T (record n) = blank
  normalized : T (record p) = record 1
  advance : ∀ f, Polynomial f → T (shift p f) = shift 1 (T f)

theorem complete_laws (hp : 0 < p) : Laws p (complete p) where
  additive _ _ _ _ := rfl
  homogeneous _ _ _ := rfl
  unfinished n hn := by
    rw [complete_record hp, Nat.div_eq_of_lt hn]
    funext k
    simp [record, blank]
  normalized := by rw [complete_record hp, Nat.div_self hp]
  advance f _ := complete_shift hp f

theorem record_poly (n : Nat) : Polynomial (record n) := by
  exact ⟨n, fun _ h => if_neg (Nat.not_lt_of_le h)⟩

theorem mono_poly (n : Nat) : Polynomial (mono n) := by
  exact ⟨n+1, fun _ h => if_neg (by omega)⟩

theorem record_succ (n : Nat) : record (n+1) = plus (record n) (mono n) := by
  funext k
  unfold plus record mono
  repeat' first | split | omega

variable {T : Series → Series}

theorem agree_short (hp : 0 < p) (L : Laws p T) {n : Nat} (hn : n ≤ p) :
    T (record n) = complete p (record n) := by
  rcases Nat.eq_or_lt_of_le hn with rfl | h
  · rw [L.normalized, (complete_laws hp).normalized]
  · rw [L.unfinished n h, (complete_laws hp).unfinished n h]

theorem agree_mono (hp : 0 < p) (L : Laws p T) (n : Nat) :
    T (mono n) = complete p (mono n) := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases h : n < p
    · have e := agree_short hp L (n := n+1) h
      rw [record_succ, L.additive _ _ (record_poly _) (mono_poly _),
          (complete_laws hp).additive _ _ (record_poly _) (mono_poly _),
          agree_short hp L (Nat.le_of_lt h)] at e
      funext k
      have ek := congrFun e k
      unfold plus at ek
      omega
    · have sh : mono n = shift p (mono (n-p)) := by
        funext k
        simp only [shift, mono]
        repeat' first | split | omega
      rw [sh, L.advance _ (mono_poly _), complete_shift hp,
          ih (n-p) (by omega)]

def truncate (f : Series) (n : Nat) : Series :=
  fun k => if k < n then f k else 0

theorem truncate_poly (f : Series) (n : Nat) : Polynomial (truncate f n) := by
  exact ⟨n, fun _ h => if_neg (Nat.not_lt_of_le h)⟩

theorem truncate_succ (f : Series) (n : Nat) :
    truncate f (n+1) = plus (truncate f n) (scale (f n) (mono n)) := by
  funext k
  by_cases e : k = n
  · simp [truncate, plus, scale, mono, e]
  · simp [truncate, plus, scale, mono, e, show k < n+1 ↔ k < n by omega]

theorem agree_truncate (hp : 0 < p) (L : Laws p T) (f : Series) (n : Nat) :
    T (truncate f n) = complete p (truncate f n) := by
  induction n with
  | zero =>
    have e : truncate f 0 = record 0 := by funext k; simp [truncate, record]
    rw [e, agree_short hp L (Nat.zero_le p)]
  | succ n ih =>
    have h : Polynomial (scale (f n) (mono n)) := by
      obtain ⟨m, hm⟩ := mono_poly n
      exact ⟨m, fun k hk => by simp [scale, hm k hk]⟩
    rw [truncate_succ, L.additive _ _ (truncate_poly _ _) h,
        (complete_laws hp).additive _ _ (truncate_poly _ _) h, ih,
        L.homogeneous _ _ (mono_poly _), (complete_laws hp).homogeneous _ _ (mono_poly _),
        agree_mono hp L]

/-- Among integer-linear rules with these boundary conditions, the endpoint
section is unique on every finite record, including signed comparisons. -/
theorem complete_unique (hp : 0 < p) (L : Laws p T) {f : Series} (hf : Polynomial f) :
    T f = complete p f := by
  obtain ⟨n, hn⟩ := hf
  have e : truncate f n = f := by
    funext i
    by_cases hi : i < n
    · simp [truncate, hi]
    · simp [truncate, hi, hn i (by omega)]
  exact e ▸ agree_truncate hp L f n

end R2D245.Completion
