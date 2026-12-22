import R2DProofs.BoundaryFamily
import R2DProofs.ReplacementClosure

/-!
# Addendum 185. Recursive replacement, finite resolving power and the two horizons

The comparison is the first completed step at or beyond the common span.
Each reference has the same allowance in a separate comparison. The source
counts can vary independently of the finite classes of the receiver. These
results give classification capacity, not dynamical access or physical units.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.Addendum185
open R2D.PartI CountedContext Filter

def H (d r : ℕ) : ℝ := Real.log (d : ℝ) - Real.log (r : ℝ)

/-- Clear the two denominators in Part I on a common chain of positive
counts. The magnitudes of the initial and final intervals are u and v,
and the recurrence totals are p and q. -/
theorem endpoints {u v p q : ℕ} (hu : 0 < u) (hv : 0 < v) (hp : 0 < p) (hq : 0 < q)
    (m : ℕ) (ρ N : ℕ → ℝ) (hN : ∀ j ≤ m, 0 < N j)
    (start : N 0 = p) (finish : N m = q)
    (ratios : ∀ j < m, ρ j = N (j+1) / N j) :
    Readings.imbalance u v m ρ = H (v*p) (u*q) := by
  have a : (0 : ℝ) < u := by exact_mod_cast hu
  have b : (0 : ℝ) < v := by exact_mod_cast hv
  have c : (0 : ℝ) < p := by exact_mod_cast hp
  have e : (0 : ℝ) < q := by exact_mod_cast hq
  rw [Readings.imbalance_common_domain m ρ N a.ne' b.ne' hN ratios,finish,start,
    abs_of_pos a,abs_of_pos b,Real.log_div b.ne' a.ne',Real.log_div e.ne' c.ne',
    H,Nat.cast_mul,Nat.cast_mul,Real.log_mul b.ne' c.ne',Real.log_mul a.ne' e.ne']
  ring

theorem reverse (d r : ℕ) : H r d = - H d r := (neg_sub _ _).symm

variable {d r K : ℕ}

theorem fits (hd : 0 < d) (hr : 0 < r) (hk : 2 ≤ K) :
    MetricRead.Both (K-1) d r ↔ |H d r| ≤ Real.log ((K-1 : ℕ) : ℝ) := by
  have c := MetricRead.joint (fun _ => d) (fun _ => r) (fun _ => hd) (fun _ => hr) (K-1) 0
  exact c.trans (Relative.joint_stage_iff _ _ (fun _ => hd) (fun _ => hr) _ 0 (by omega))

def needed (d r : ℕ) := 1 + ⌈Real.exp |H d r|⌉₊

theorem minimum (hd : 0 < d) (hr : 0 < r) (hk : 2 ≤ K) :
    MetricRead.Both (K-1) d r ↔ needed d r ≤ K := by
  have h : 0 < K-1 := by omega
  have t : (0 : ℝ) < ((K-1 : ℕ) : ℝ) := by exact_mod_cast h
  rw [fits hd hr hk,Real.le_log_iff_exp_le t,← Nat.ceil_le,needed]
  omega

theorem achieves (hd : 0 < d) (hr : 0 < r) :
    2 ≤ needed d r ∧ MetricRead.Both (needed d r - 1) d r := by
  have g : 2 ≤ needed d r := by
    have a := Nat.ceil_pos.mpr (Real.exp_pos |H d r|)
    unfold needed
    omega
  exact ⟨g,(minimum hd hr g).mpr le_rfl⟩

theorem high (hd : 0 < d) (hr : 0 < r) (hk : 2 ≤ K) :
    MetricRead.OnlyFirst (K-1) d r ↔ Real.log ((K-1 : ℕ) : ℝ) < H d r := by
  have hb : 0 < K-1 := by omega
  have a : (0 : ℝ) < ((K-1 : ℕ) : ℝ) := by exact_mod_cast hb
  have b : (0 : ℝ) < d := by exact_mod_cast hd
  have c : (0 : ℝ) < r := by exact_mod_cast hr
  rw [MetricRead.first_iff hd hr hb,H,lt_sub_iff_add_lt,
    ← Real.log_mul a.ne' c.ne',Real.log_lt_log_iff (mul_pos a c) b]
  exact_mod_cast Iff.rfl

theorem low (hd : 0 < d) (hr : 0 < r) (hk : 2 ≤ K) :
    MetricRead.OnlyFirst (K-1) r d ↔ H d r < - Real.log ((K-1 : ℕ) : ℝ) := by
  rw [high hr hd hk,reverse d r,lt_neg]

/- A fixed-sum count on the attained classes of a nested receiver is
equivalent to the eventual one-sided outcome for every divergent source
family, in either chosen direction. -/
variable {L : ℕ → Type} [∀ n, Fintype (L n)]
def allowance (L : ℕ → Type) [∀ n, Fintype (L n)] (n : ℕ) := Fintype.card (L n) - 1

def Reversed (b : ℕ → ℕ) :=
  ∀ D R : ℕ → ℕ, (∀ n, 0 < D n) → (∀ n, 0 < R n) →
    Tendsto (Relative.contrast D R) atTop atBot →
    ∀ᶠ n in atTop, MetricRead.OnlyFirst (b n) (R n) (D n)

variable (p : (n : ℕ) → L (n+1) → L n) (onto : ∀ n, Function.Surjective (p n))
include onto

theorem total_iff : ConservedSplits.Conserved p ↔ Uniform.Bounded (allowance L) := by
  constructor
  · rintro ⟨w,pos,keep⟩
    exact ⟨_,fun n => (Nat.sub_le _ 1).trans (ConservedSplits.bound p w pos keep n)⟩
  · rintro ⟨b,h⟩
    apply (ConservedSplits.conserved_iff p onto).mpr
    apply ConservedSplits.settles_of_bound p onto (b+1)
    intro n
    have z := h n
    unfold allowance at z
    omega

theorem two_sides (hk : ∀ n, 2 ≤ Fintype.card (L n)) :
    (ConservedSplits.Conserved p ↔ Uniform.Universal (allowance L)) ∧
    (ConservedSplits.Conserved p ↔ Reversed (allowance L)) := by
  have pos (n : ℕ) : 0 < allowance L n := Nat.sub_pos_of_lt (hk n)
  exact ⟨(total_iff p onto).trans (Uniform.universal_iff _ pos).symm,
    (total_iff p onto).trans (Uniform.reverse_iff _ pos).symm⟩

omit onto in
/-- Apply the two directions to the very classes produced by exhaustive
counted comparison. At this step the receiver is assumed to be able to
use its attained classes as a comparison alphabet. -/
theorem synthesis {X M A : Type} (read : X → M) (E : Counter A X)
    [levels : ∀ n, Fintype (RefinementLimit.Level read E n)]
    (hk : ∀ n, 2 ≤ Fintype.card (RefinementLimit.Level read E n)) :
    (Exhaustion.Exhausts (answer read E) ↔
      Uniform.Universal (allowance (RefinementLimit.Level read E))) ∧
    (Exhaustion.Exhausts (answer read E) ↔
      Reversed (allowance (RefinementLimit.Level read E))) := by
  have a := two_sides _ (RefinementLimit.onto read E) hk
  have c := (RefinementLimit.conservation read E).symm
  exact ⟨c.trans a.1,c.trans a.2⟩

end R2D.Proofs.Addendum185
