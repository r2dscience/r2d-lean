import Std

/-!
# Finite inversion for shared occurrences

`Mask d` is a subset of d background sites, one Boolean per site.
Fix two distinct tested sites i,j, outside these d sites. For a background
U, let k(U) be the exponent of 6 in the cross ratio and let m(H) count
occurrences on exactly {i,j} ∪ H. Then k(U) = ∑_{H ⊆ U} m(H).

The two recursions below are coordinate expansions of the subset formulas.
At a false coordinate only the absent branch survives. At a true coordinate
`zeta` adds both branches. In `mobius` the absent branch is subtracted,
so the term indexed by J ⊆ U has one factor of −1 per element of U ∖ J.
Thus its coefficient is (−1)^(|U|−|J|). No subsets outside U occur.
-/

namespace R2D.Inversion

/-- A Boolean vector of length d. -/
def Mask : Nat → Type
  | 0 => Unit
  | d+1 => Bool × Mask d

/-- Sum of the values at all subsets of the input mask. -/
def zeta : (d : Nat) → (Mask d → Int) → Mask d → Int
  | 0, f => f
  | d+1, f => fun u =>
    let a := zeta d (fun t => f (false,t)) u.2
    let b := zeta d (fun t => f (true,t)) u.2
    if u.1 then b + a else a

/-- Alternating sum over subsets of the input mask. -/
def mobius : (d : Nat) → (Mask d → Int) → Mask d → Int
  | 0, f => f
  | d+1, f => fun u =>
    let a := mobius d (fun t => f (false,t)) u.2
    let b := mobius d (fun t => f (true,t)) u.2
    if u.1 then b - a else a

theorem mobius_add (d : Nat) (f g : Mask d → Int) (u : Mask d) :
    mobius d (fun t => f t + g t) u = mobius d f u + mobius d g u := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Bool × Mask d at u
    rcases u with ⟨b,t⟩
    cases b <;> simp only [mobius, Bool.false_eq_true, if_false, if_true, ih] <;> omega

theorem zeta_sub (d : Nat) (f g : Mask d → Int) (u : Mask d) :
    zeta d (fun t => f t - g t) u = zeta d f u - zeta d g u := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Bool × Mask d at u
    rcases u with ⟨b,t⟩
    cases b <;> simp only [zeta, Bool.false_eq_true, if_false, if_true, ih] <;> omega

theorem mobius_zeta (d : Nat) (m : Mask d → Int) (u : Mask d) :
    mobius d (zeta d m) u = m u := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Bool × Mask d at u
    rcases u with ⟨b,t⟩
    cases b <;> simp only [mobius, zeta, Bool.false_eq_true, if_false, if_true,
      mobius_add, ih, Int.add_sub_cancel]

theorem zeta_mobius (d : Nat) (k : Mask d → Int) (u : Mask d) :
    zeta d (mobius d k) u = k u := by
  induction d with
  | zero => rfl
  | succ d ih =>
    change Bool × Mask d at u
    rcases u with ⟨b,t⟩
    cases b <;> simp only [zeta, mobius, Bool.false_eq_true, if_false, if_true,
      zeta_sub, ih, Int.sub_add_cancel]

/-- If k is a compatible cross-ratio exponent table, this recovers the
multiplicity of the group consisting of i, j and precisely u. -/
theorem recover (d : Nat) (m k : Mask d → Int)
    (h : ∀ u, k u = zeta d m u) (u : Mask d) :
    m u = mobius d k u := by
  rw [funext h, mobius_zeta]

/-- An integer exponent table for a fixed tested pair is realizable by
nonnegative integer group counts exactly when the inversion is nonnegative. -/
theorem realizable_iff (d : Nat) (k : Mask d → Int) :
    (∃ m : Mask d → Nat, ∀ u, k u = zeta d (fun t => Int.ofNat (m t)) u) ↔
      ∀ u, 0 ≤ mobius d k u := by
  constructor
  · rintro ⟨m,h⟩ u
    rw [funext h, mobius_zeta]
    exact Int.ofNat_nonneg _
  · intro h
    refine ⟨fun t => (mobius d k t).toNat, ?_⟩
    intro u
    have e : (fun t => Int.ofNat (mobius d k t).toNat) = mobius d k := by
      funext t
      exact Int.toNat_of_nonneg (h t)
    rw [e, zeta_mobius]

end R2D.Inversion
