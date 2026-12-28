/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import PrimeWeight
import Recurrence
import Joining

/-!
# Addendum 235. The smallest nonconstant classification

A record here classifies hidden changes themselves. Equal labels must still
agree after a common addition or rotation. This holds in particular for
continuation rows with a rotation-invariant test and every hidden ending.
We only count labels, allowing unused ones.
-/

namespace R2D.A235.Minimum

open Weight

variable {m p N : Nat} {R : Vec → Fin N} {x y : Vec}

structure Compatible (m p : Nat) (R : Vec → Fin N) : Prop where
  append : ∀ {x y t}, Hidden m p x → Hidden m p y → Hidden m p t →
    R x = R y → R (add x t) = R (add y t)
  rotate : ∀ {x y}, Hidden m p x → Hidden m p y →
    R x = R y → R (shift x) = R (shift y)

def Fixed (m p : Nat) (R : Vec → Fin N) : Prop :=
  ∀ x, Hidden m p x → R x = R (shift x)

def Nonconstant (m p : Nat) (R : Vec → Fin N) : Prop :=
  ∃ x, Hidden m p x ∧ R x ≠ R (fun _ => 0)

/-- When individual records are fixed, every first-level difference is invisible. -/
theorem fixed_absorbs (hR : Compatible m p R) (hf : Fixed m p R)
    (hx : Hidden m p x) (hy : Hidden m p y) :
    R (add x (delta y)) = R x := by
  have he := hR.append hy hy.shift_closed (hx.sub_closed hy.shift_closed) (hf y hy)
  rw [show add y (sub x (shift y)) = add x (delta y) by
    funext i; simp only [add, sub, delta]; omega,
    show add (shift y) (sub x (shift y)) = x by funext i; simp only [add, sub]; omega] at he
  exact he

theorem fixed_factors (hR : Compatible m p R) (hf : Fixed m p R)
    (hy : Hidden m p y) (he : sameRow m p 1 x y) : R x = R y := by
  obtain ⟨w, hw, hw'⟩ := (sameRow_iff hy 1).mp he
  change sub x y = delta w at hw'
  rw [show x = add y (delta w) by
    rw [← hw']; funext i; simp only [add, sub]; omega]
  exact fixed_absorbs hR hf hy hw

theorem digit_zero (m p : Nat) : digit m p 0 = fun _ => 0 := by
  funext i
  simp [digit, delta, sub, scale, shift]

theorem digit_add (m p i j : Nat) :
    digit m p (i+j) = add (digit m p i) (digit m p j) := by
  funext k
  simp only [digit, add, delta, sub, shift, scale, Int.natCast_add, Int.add_mul]
  omega

theorem digit_wrap (hm : 0 < m) (hp : 0 < p) :
    depth m p 1 (digit m p p) := by
  refine ⟨sub (scale p (carry m p)) (fun _ => 1), ?_, ?_⟩
  · intro i
    rw [block_sub, block_scale, carry_one hm hp, block_constant, Int.sub_self]
  · change digit m p p = delta (sub (scale p (carry m p)) (fun _ => 1))
    rw [delta_sub]
    funext i
    simp only [digit, sub, delta, shift]
    omega

theorem digit_step (hm : 0 < m) (hp : 0 < p) (hR : Compatible m p R) (i j : Nat)
    (he : R (digit m p i) = R (digit m p j)) :
    R (digit m p (i+1)) = R (digit m p (j+1)) := by
  rw [digit_add, digit_add]
  exact hR.append (digit_hidden hm hp i) (digit_hidden hm hp j) (digit_hidden hm hp 1) he

theorem fixed_generator (hm : 0 < m) (hp : 0 < p) (hR : Compatible m p R)
    (hf : Fixed m p R) (hn : Nonconstant m p R) :
    R (digit m p 0) ≠ R (digit m p 1) := by
  intro h
  have all : ∀ i, R (digit m p i) = R (digit m p 0) := by
    intro i
    induction i with
    | zero => rfl
    | succ i ih => exact (digit_step hm hp hR i 0 ih).trans h.symm
  obtain ⟨x,hx,hne⟩ := hn
  obtain ⟨d,_,v,hv,eq⟩ := split_digit hm hp hx
  apply hne
  rw [eq, fixed_absorbs hR hf (digit_hidden hm hp d) hv, all d, digit_zero]

theorem fixed_period (hm : 0 < m) (hp : 0 < p) (hR : Compatible m p R)
    (hf : Fixed m p R) (i : Nat) : R (digit m p (i+p)) = R (digit m p i) := by
  obtain ⟨w, hw, eq⟩ := digit_wrap hm hp
  change digit m p p = delta w at eq
  rw [digit_add, eq, fixed_absorbs hR hf (digit_hidden hm hp i) hw]

theorem fixed_separates (hm : 0 < m) (hp : Prime p) (hR : Compatible m p R)
    (hf : Fixed m p R) (hn : Nonconstant m p R)
    (i j : Fin p) (he : R (digit m p i.val) = R (digit m p j.val)) : i = j := by
  have h : 0 < p := Nat.lt_trans (by decide) hp.1
  exact Join.orbit_sep (fun i => R (digit m p i)) (fixed_generator hm h hR hf hn)
    (digit_step hm h hR) (fixed_period hm h hR hf) hp.1
    (by
      intro d hd hd1
      rcases hp.2 d hd with he | he
      · omega
      · omega) i j he

theorem fixed_bound (hm : 0 < m) (hp : Prime p) (hR : Compatible m p R)
    (hf : Fixed m p R) (hn : Nonconstant m p R) : p ≤ N := by
  let code := fun i : Fin p => (R (digit m p i.val)).val
  have mem : ∀ i, code i ∈ List.range N := fun i =>
    List.mem_range.mpr (R (digit m p i.val)).isLt
  have sep : ∀ i j, code i = code j → i = j := fun i j he =>
    fixed_separates hm hp hR hf hn i j (Fin.ext he)
  simpa only [List.length_range] using code_list_bound _ code mem sep

def rot (x : Vec) (n : Nat) : Vec := fun i => x (i+n)

theorem rot_succ (x : Vec) (n : Nat) : rot x (n+1) = shift (rot x n) := by
  funext i
  simp only [rot, shift]
  rw [show i+(n+1) = i+1+n by omega]

theorem rot_hidden (hx : Hidden m p x) (n : Nat) : Hidden m p (rot x n) := by
  induction n with
  | zero => exact hx
  | succ n ih => rw [rot_succ]; exact ih.shift_closed

theorem rot_period (hx : Hidden m p x) (i : Nat) : rot x (i+p*m) = rot x i := by
  funext j
  simp only [rot, ← Nat.add_assoc, hx.period]

theorem rot_congr (hR : Compatible m p R) (hx : Hidden m p x) (hy : Hidden m p y)
    (he : R x = R y) (i : Nat) : R (rot x i) = R (rot y i) := by
  induction i with
  | zero => exact he
  | succ i ih =>
    rw [rot_succ, rot_succ]
    exact hR.rotate (rot_hidden hx i) (rot_hidden hy i) ih

/-- A moved orbit needs p labels besides the fixed zero label. -/
theorem moved_bound (hp : Prime p) (k : Nat) (hR : Compatible (p^k) p R)
    (hx : Hidden (p^k) p x) (hmoved : R x ≠ R (shift x)) : p < N := by
  have h : 0 < p := Nat.lt_trans (by decide) hp.1
  have hpow : p^(k+1) = p * p^k := Nat.pow_succ'
  let f := fun i => R (rot x i)
  have step : ∀ i j, f i = f j → f (i+1) = f (j+1) := by
    intro i j e
    unfold f
    rw [rot_succ, rot_succ]
    exact hR.rotate (rot_hidden hx i) (rot_hidden hx j) e
  have cyc : ∀ i, f (i+p^(k+1)) = f i := by
    intro i
    unfold f
    rw [hpow, rot_period hx]
  have bd : ∀ d, d ∣ p^(k+1) → 1 < d → p ≤ d := by
    intro d hd hd1
    obtain ⟨j, _, rfl⟩ := divisor_of_prime_power hp (k+1) hd
    have hj : 1 ≤ j := by
      by_cases hz : j = 0
      · simp [hz] at hd1
      · omega
    simpa only [Nat.pow_one] using Nat.pow_le_pow_right h hj
  have sep := Join.orbit_sep f hmoved step cyc (power_gt_one hp k) bd
  let z : Vec := fun _ => 0
  have zero_fixed : R x ≠ R z := by
    intro he
    have hs : R (shift x) = R z := hR.rotate hx (hidden_zero _ _) he
    exact hmoved (he.trans hs.symm)
  let code := fun i : Fin p => (f i.val).val
  have avoid : ∀ i : Fin p, code i ≠ (R z).val := by
    intro i eq
    have hh : R (rot x i.val) = R z := Fin.ext eq
    have lim : i.val < p^(k+1) := Nat.lt_of_lt_of_le i.isLt
      (bd _ (Nat.dvd_refl _) (power_gt_one hp k))
    have e : R (rot (rot x i.val) (p^(k+1)-i.val)) = R z :=
      rot_congr hR (rot_hidden hx i.val) (hidden_zero _ _) hh _
    have er : rot (rot x i.val) (p^(k+1)-i.val) = x := by
      funext j
      simp only [rot]
      rw [show j + (p^(k+1)-i.val) + i.val = j + p^(k+1) by omega,
        hpow, hx.period]
    rw [er] at e
    exact zero_fixed e
  have mem : ∀ i, code i ∈ (List.range N).erase (R z).val := fun i =>
    (List.mem_erase_of_ne (avoid i)).mpr (List.mem_range.mpr (f i.val).isLt)
  have b := code_list_bound _ code mem (fun i j e => sep i j (Fin.ext e))
  rw [List.length_erase_of_mem (List.mem_range.mpr (R z).isLt), List.length_range] at b
  omega

/-- Every nonconstant compatible classification of the prime-power cycle needs p labels. -/
theorem minimum_bound (hp : Prime p) (k : Nat) (hR : Compatible (p^k) p R)
    (hn : Nonconstant (p^k) p R) : p ≤ N := by
  by_cases hf : Fixed (p^k) p R
  · exact fixed_bound (Nat.pow_pos (Nat.lt_trans (by decide) hp.1)) hp hR hf hn
  · apply Classical.byContradiction
    intro h
    apply hf
    intro x hx
    exact Classical.byContradiction fun hm => h (Nat.le_of_lt (moved_bound hp k hR hx hm))

theorem fixed_iff_first (hm : 0 < m) (hp : Prime p) (hR : Compatible m p R)
    (hf : Fixed m p R) (hn : Nonconstant m p R) (hx : Hidden m p x) (hy : Hidden m p y) :
    R x = R y ↔ sameRow m p 1 x y := by
  refine ⟨?_, fixed_factors hR hf hy⟩
  intro e
  have h : 0 < p := Nat.lt_trans (by decide) hp.1
  obtain ⟨d,hd,u,hu,eu⟩ := split_digit hm h hx
  obtain ⟨b,hb,v,hv,ev⟩ := split_digit hm h hy
  rw [eu, ev, fixed_absorbs hR hf (digit_hidden hm h d) hu,
    fixed_absorbs hR hf (digit_hidden hm h b) hv] at e
  have eq : d = b := congrArg Fin.val (fixed_separates hm hp hR hf hn ⟨d,hd⟩ ⟨b,hb⟩ e)
  refine (sameRow_iff hy 1).mpr ⟨sub u v, hu.sub_closed hv, ?_⟩
  change sub x y = delta (sub u v)
  rw [eu, ev, eq, delta_sub]
  funext i
  simp only [sub, add]
  omega

/-- Every nonconstant classification using only p labels recovers exactly the first row. -/
theorem minimum_unique (hp : Prime p) (k : Nat) {R : Vec → Fin p}
    (hR : Compatible (p^k) p R) (hn : Nonconstant (p^k) p R)
    (hx : Hidden (p^k) p x) (hy : Hidden (p^k) p y) :
    R x = R y ↔ sameRow (p^k) p 1 x y := by
  have hf : Fixed (p^k) p R := by
    intro z hz
    exact Classical.byContradiction fun he => (Nat.lt_irrefl p) (moved_bound hp k hR hz he)
  exact fixed_iff_first (Nat.pow_pos (Nat.lt_trans (by decide) hp.1)) hp hR hf hn hx hy

/-- The normalized displacement, taking values in exactly the indicated alphabet. -/
def displacement (m : Nat) (hp : 0 < p) (x : Vec) : Fin p :=
  ⟨(mass m p x % (p : Int)).toNat, by
    have := Int.emod_lt_of_pos (mass m p x) (show 0 < (p : Int) by omega)
    omega⟩

theorem displacement_iff (hp : 0 < p) (hx : Hidden m p x) (hy : Hidden m p y) :
    displacement m hp x = displacement m hp y ↔ sameRow m p 1 x y := by
  rw [sameRow_iff hy, first_iff (hx.sub_closed hy)]
  have he : mass m p (sub x y) = mass m p x - mass m p y := by
    rw [mass, potential_sub, block_sub]
    rfl
  rw [he, ← Int.emod_eq_emod_iff_emod_sub_eq_zero]
  have hxp := Int.emod_nonneg (mass m p x) (show (p : Int) ≠ 0 by omega)
  have hyp := Int.emod_nonneg (mass m p y) (show (p : Int) ≠ 0 by omega)
  constructor
  · intro h
    have e := congrArg Fin.val h
    simp only [displacement] at e
    omega
  · intro h
    exact Fin.ext (congrArg Int.toNat h)

theorem displacement_compatible (m : Nat) (hp : 0 < p) :
    Compatible m p (displacement m hp) := by
  constructor
  · intro x y t hx hy ht he
    exact (displacement_iff hp (hx.add_closed ht) (hy.add_closed ht)).mpr
      (sameRow_join hy ht ((displacement_iff hp hx hy).mp he) (fun _ _ => Iff.rfl))
  · intro x y hx hy he
    exact (displacement_iff hp hx.shift_closed hy.shift_closed).mpr
      (sameRow_shift hy ((displacement_iff hp hx hy).mp he))

theorem displacement_nonconstant (hm : 0 < m) (hp : 1 < p) :
    Nonconstant m p (displacement m (Nat.lt_trans (by decide) hp)) := by
  have h : 0 < p := Nat.lt_trans (by decide) hp
  have hx := digit_hidden hm h 1
  refine ⟨digit m p 1, hx, ?_⟩
  intro he
  have hh := (displacement_iff h hx (hidden_zero _ _)).mp he
  obtain ⟨v,hv,ev⟩ := (sameRow_iff (hidden_zero _ _) _).mp hh
  change sub (digit m p 1) (fun _ => 0) = delta v at ev
  have eq : add (digit m p 1) (delta (fun _ => 0)) = add (digit m p 0) (delta v) := by
    rw [digit_zero, ← ev]
    funext i
    simp only [add, sub, delta, shift]
    omega
  have bad := (digit_unique hm h hp h (hidden_zero _ _) hv eq).1
  omega

/-- The sharp minimum, including a witness that attains it. -/
theorem minimum_exact (hp : Prime p) (k : Nat) :
    (∃ R : Vec → Fin p, Compatible (p^k) p R ∧ Nonconstant (p^k) p R) ∧
    (∀ N, ∀ R : Vec → Fin N, Compatible (p^k) p R → Nonconstant (p^k) p R → p ≤ N) := by
  have h : 0 < p := Nat.lt_trans (by decide) hp.1
  exact ⟨⟨displacement (p^k) h, displacement_compatible _ h,
    displacement_nonconstant (Nat.pow_pos h) hp.1⟩, fun _ _ => minimum_bound hp k⟩

end R2D.A235.Minimum
