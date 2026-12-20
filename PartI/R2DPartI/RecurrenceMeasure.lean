import R2DPartI.Realization
import R2DPartI.Boundary

/-!
# Part I, Postulate 4 from a common additive comparison

T indexes finite contributions selected by the enclosing relation.
The maps to L and U group those contributions by local closure and
enclosing occurrence. Their indices denote instances in a common
comparison domain. They do not index transitions of a persistent
microstate. In an application each counted instance should be attained.

A sufficient hypothesis is a local change of the additive accounting
which cancels on the comparison. The two readings may differ on each
individual contribution. The calibration of the two readings is additional
input. Nowhere do we set the background constraint times the enclosing
interval equal to the background increment of Postulate 5.
-/

set_option autoImplicit false
noncomputable section
open Finset
namespace R2D.PartI.RecurrenceMeasure
open Realization

variable {T L U : Type} [Fintype T] [Fintype L] [Fintype U]
  [DecidableEq L] [DecidableEq U]

/-- Add the contributions assigned to a single completed unit. -/
def block (p : T → L) (f : T → ℝ) (a : L) : ℝ :=
  ∑ t ∈ Finset.univ.filter (fun t => p t = a), f t

/-- The permutation pairs the two appearances of an internal contribution.
The potential and the pairing must be supplied by the application. -/
theorem cancel (f g V : T → ℝ) (σ : Equiv.Perm T)
    (link : ∀ t, f t - g t = V (σ t) - V t) :
    ∑ t, f t = ∑ t, g t := by
  apply sub_eq_zero.mp
  rw [← sum_sub_distrib]
  simp_rw [link]
  rw [sum_sub_distrib, Equiv.sum_comp, sub_self]

/-- The total identity is valid for heterogeneous peers. A reduction
to a single representative requires additional hypotheses. -/
theorem two_partitions (p : T → L) (q : T → U)
    (f g V : T → ℝ) (σ : Equiv.Perm T)
    (link : ∀ t, f t - g t = V (σ t) - V t) :
    ∑ a, block p f a = ∑ b, block q g b := by
  unfold block
  rw [sum_fiberwise, sum_fiberwise]
  exact cancel f g V σ link

/-- P4 in the constant productive constraint case. Each complete peer
closure has the same accumulated possibility and signed local interval.
Each enclosing occurrence has the same enclosing interval. Calibration
compares the local possibility less productive retention with the
enclosing reading under total constraint, up to a canceling difference. -/
theorem from_common_comparison [Nonempty L] (p : T → L) (q : T → U)
    (P x y V : T → ℝ) (σ : Equiv.Perm T)
    (dP dx scale out bg : ℝ)
    (hP : ∀ a, block p P a = dP)
    (hx : ∀ a, block p x a = dx)
    (hy : ∀ b, block q y b = scale)
    (link : ∀ t, (P t - out * x t) - (out + bg) * y t = V (σ t) - V t) :
    RecurrenceLaw (asymmetry dP (out * dx)) out bg scale
      (Fintype.card U) (Fintype.card L) := by
  have h := two_partitions p q (fun t => P t - out * x t)
    (fun t => (out + bg) * y t) V σ link
  have loc (a : L) : block p (fun t => P t - out * x t) a =
      asymmetry dP (out * dx) := by
    unfold block asymmetry
    rw [sum_sub_distrib, ← mul_sum]
    exact congrArg₂ (fun u v : ℝ => u - out * v) (hP a) (hx a)
  have enc (b : U) : block q (fun t => (out + bg) * y t) b =
      (out + bg) * scale := by
    unfold block
    rw [← mul_sum]
    exact congrArg (fun z : ℝ => (out + bg) * z) (hy b)
  apply (weighted_iff Fintype.card_pos).mpr
  simp_rw [loc, enc] at h
  rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul] at h
  exact (mul_comm _ _).trans (h.trans (mul_comm _ _))

/-! ## A finite source of the canceling difference

The paired domains below must count the actual admissible comparisons.
Their product shapes require independent choices in each displayed tuple.
The finite certificate is one sufficient model. It restricts the two
individual readings to logarithms of ratios of finite positive counts.
-/

/-- A joint bijection preserves the two cross products with a possible
context change. Taking logs produces precisely the local correction.
The new context of one comparison is used as the old context of another. -/
theorem finite_exchange {A B C D Z W : Type}
    [Fintype A] [Fintype B] [Fintype C] [Fintype D] [Fintype Z] [Fintype W]
    [Nonempty A] [Nonempty B] [Nonempty C] [Nonempty D] [Nonempty Z] [Nonempty W]
    (e : (A × D × Z) ≃ (C × B × W)) :
    Real.log ((Fintype.card A : ℝ) / Fintype.card B) -
      Real.log ((Fintype.card C : ℝ) / Fintype.card D) =
      Real.log (Fintype.card W) - Real.log (Fintype.card Z) := by
  have pos (S : Type) [Fintype S] [Nonempty S] : (0 : ℝ) < Fintype.card S :=
    Nat.cast_pos.mpr Fintype.card_pos
  have h := Fintype.card_congr e
  simp only [Fintype.card_prod] at h
  have u := congrArg (fun n : ℕ => Real.log (n : ℝ)) h
  simp only [Nat.cast_mul, Real.log_mul (pos A).ne' (mul_pos (pos D) (pos Z)).ne',
    Real.log_mul (pos C).ne' (mul_pos (pos B) (pos W)).ne',
    Real.log_mul (pos D).ne' (pos Z).ne', Real.log_mul (pos B).ne' (pos W).ne'] at u
  rw [Real.log_div (pos A).ne' (pos B).ne', Real.log_div (pos C).ne' (pos D).ne']
  linarith

/-- Local and enclosing log calibrations, independently of the net
recurrence ratio, suffice when all context counts pair reversibly. -/
theorem from_finite_exchange [Nonempty L]
    (p : T → L) (q : T → U) (P x y : T → ℝ) (σ : Equiv.Perm T)
    (dP dx scale out bg : ℝ)
    (hP : ∀ a, block p P a = dP)
    (hx : ∀ a, block p x a = dx)
    (hy : ∀ b, block q y b = scale)
    (A B C D Z : T → Type)
    [∀ t, Fintype (A t)] [∀ t, Fintype (B t)] [∀ t, Fintype (C t)]
    [∀ t, Fintype (D t)] [∀ t, Fintype (Z t)]
    [∀ t, Nonempty (A t)] [∀ t, Nonempty (B t)] [∀ t, Nonempty (C t)]
    [∀ t, Nonempty (D t)] [∀ t, Nonempty (Z t)]
    (lo : ∀ t, P t - out * x t =
      Real.log ((Fintype.card (A t) : ℝ) / Fintype.card (B t)))
    (up : ∀ t, (out + bg) * y t =
      Real.log ((Fintype.card (C t) : ℝ) / Fintype.card (D t)))
    (e : ∀ t, (A t × D t × Z t) ≃ (C t × B t × Z (σ t))) :
    RecurrenceLaw (asymmetry dP (out * dx)) out bg scale
      (Fintype.card U) (Fintype.card L) := by
  apply from_common_comparison p q P x y (fun t => Real.log (Fintype.card (Z t))) σ
    dP dx scale out bg hP hx hy
  intro t
  rw [lo t, up t]
  exact finite_exchange (e t)

/-! ## Sharpness of the additive hypothesis

A freely fitted common table is equivalent to the conclusion. Requiring
a table alone cannot count as an independent physical derivation. Its
entries would have to follow from the actual enclosing comparison.
-/

omit [Fintype T] [DecidableEq L] [DecidableEq U] in
theorem table_iff (L U : Type) [Fintype L] [Fintype U] [Nonempty L] [Nonempty U]
    (dA out bg scale : ℝ) :
    (∃ f : L → U → ℝ, (∀ a, ∑ b, f a b = dA) ∧
      ∀ b, ∑ a, f a b = (out + bg) * scale) ↔
    RecurrenceLaw dA out bg scale (Fintype.card U) (Fintype.card L) := by
  rw [weighted_iff Fintype.card_pos]
  constructor
  · rintro ⟨f, hf, hg⟩
    have h := Finset.sum_comm (s := univ) (t := univ) (f := f)
    simp_rw [hf, hg] at h
    rw [sum_const, sum_const, card_univ, card_univ, nsmul_eq_mul, nsmul_eq_mul] at h
    exact (mul_comm _ _).trans (h.trans (mul_comm _ _))
  · intro h
    have hu : (Fintype.card U : ℝ) ≠ 0 := (Nat.cast_pos.mpr Fintype.card_pos).ne'
    refine ⟨fun _ _ => dA / (Fintype.card U : ℝ), ?_, ?_⟩
    · intro a
      rw [sum_const, card_univ, nsmul_eq_mul, mul_div_cancel₀ _ hu]
    · intro b
      rw [sum_const, card_univ, nsmul_eq_mul, ← mul_div_assoc, mul_comm, h,
        mul_div_cancel_right₀ _ hu]

/-! ## Six contributions, three local returns and two enclosing units

Each return has two opposite local intervals. The possibility increments
are 0 and 2u. With u = log 2 these correspond to extension ratios 1 and 4.
Each enclosing occurrence groups three interval contributions u, 0, u/2.
Both constraints are 1. This is a finite example of the accounting premises.
-/

namespace Six
abbrev Entry := Fin 3 × Bool

def possibility (u : ℝ) (t : Entry) : ℝ := if t.2 then 2*u else 0
def localInterval (u : ℝ) (t : Entry) : ℝ := if t.2 then u else -u
def upperInterval (u : ℝ) (t : Entry) : ℝ :=
  if t.1 = 0 then u else if t.1 = 1 then 0 else u/2

def correction (u : ℝ) (t : Entry) : ℝ := if t.1 = 0 then u else 0
def pairing : Equiv.Perm Entry :=
  Equiv.prodCongr (Equiv.swap (0 : Fin 3) 1) (Equiv.refl Bool)

theorem peer_totals (u : ℝ) (a : Fin 3) :
    block Prod.fst (possibility u) a = 2*u ∧
    block Prod.fst (localInterval u) a = 0 := by
  simp [block, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    possibility, localInterval, ← ite_add_ite]

theorem enclosing_totals (u : ℝ) (b : Bool) :
    block Prod.snd (upperInterval u) b = u + u/2 := by
  cases b <;> simp [block, sum_filter, Fintype.sum_prod_type, Fintype.sum_bool,
    Fin.sum_univ_succ, upperInterval]

theorem joined (u : ℝ) (t : Entry) :
    (possibility u t - 1 * localInterval u t) - (1+1) * upperInterval u t =
      correction u (pairing t) - correction u t := by
  rcases t with ⟨a,b⟩
  have h : a = 0 ∨ a = 1 ∨ a = 2 := by revert a; decide
  rcases h with rfl | rfl | rfl <;> cases b <;>
    norm_num [possibility, localInterval, upperInterval, correction, pairing,
      Equiv.swap_apply_def, show (2 : Fin 3) ≠ 0 by decide,
      show (2 : Fin 3) ≠ 1 by decide] <;> ring

theorem three_to_two (u : ℝ) :
    RecurrenceLaw (asymmetry (2*u) (1*0)) 1 1 (u + u/2) 2 3 := by
  have h := from_common_comparison Prod.fst Prod.snd (possibility u)
    (localInterval u) (upperInterval u) (correction u) pairing
    (2*u) 0 (u + u/2) 1 1 (fun a => (peer_totals u a).1)
    (fun a => (peer_totals u a).2) (enclosing_totals u) (joined u)
  simpa using h

/-- Doubling the upper intervals leaves the partitions and all local data
untouched, including their uniformity. The conclusion is then false.
This isolates the need for an independent across-boundary calibration. -/
theorem doubled_fails (u : ℝ) (hu : 0 < u) :
    (∀ b, block Prod.snd (upperInterval (2*u)) b = 2*u + (2*u)/2) ∧
    ¬ RecurrenceLaw (asymmetry (2*u) (1*0)) 1 1 (2*u + (2*u)/2) 2 3 := by
  refine ⟨enclosing_totals (2*u), ?_⟩
  norm_num [RecurrenceLaw, asymmetry]
  linarith

end Six
end R2D.PartI.RecurrenceMeasure
