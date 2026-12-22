import Mathlib.Topology.MetricSpace.Pseudo.Pi
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Data.Real.Archimedean
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.Floor.Semiring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Finite projection of the joint spectrum

A variable stands for a tensor, including any reference labels. Natural
constants, tagged sums and independent products yield expressions whose
numerical readings are polynomials with nonnegative integer coefficients.
The arrow relation is abstract. Its required properties are soundness and
strict spectral comparison with a bounded number of tagged copies.

The proof separates an excluded point by a ball on an integer grid.
Its squared distance inequality splits into two permitted expressions, so
the construction uses neither negative coefficients nor irrational centers.
-/

namespace R2DSpectral.Joint

noncomputable section

variable {ι : Type*}

/-- Finite expression syntax. The indexed sum runs over the finite variable list. -/
inductive Expr (ι : Type*) where
  | lit (k : ℕ)
  | var (i : ι)
  | add (p q : Expr ι)
  | mul (p q : Expr ι)
  | pow (p : Expr ι) (n : ℕ)
  | total (p : ι → Expr ι)

variable [Fintype ι]

/-- Ordinary evaluation before taking logarithms. -/
def Expr.eval (p : Expr ι) (z : ι → ℝ) : ℝ :=
  match p with
  | .lit k => k
  | .var i => z i
  | .add a b => a.eval z + b.eval z
  | .mul a b => a.eval z * b.eval z
  | .pow a n => a.eval z ^ n
  | .total f => ∑ i, (f i).eval z

theorem Expr.eval_nonneg (p : Expr ι) {z : ι → ℝ} (hz : ∀ i, 0 ≤ z i) :
    0 ≤ p.eval z := by
  induction p with
  | lit k => exact Nat.cast_nonneg k
  | var i => exact hz i
  | add _ _ hp hq => exact add_nonneg hp hq
  | mul _ _ hp hq => exact mul_nonneg hp hq
  | pow _ n hp => exact pow_nonneg hp n
  | total _ ih => exact Finset.sum_nonneg (fun i _ => ih i)

/-- Positive terms in the squared distance, with one common unit added. -/
def left (d : ℕ) (a : ι → ℕ) : Expr ι :=
  .add (.lit 1) (.total fun i =>
    .add (.pow (.mul (.lit d) (.var i)) 2) (.pow (.lit (a i)) 2))

/-- Cross terms plus the squared radius, again with one common unit. -/
def right (d : ℕ) (a : ι → ℕ) : Expr ι :=
  .add (.lit 1) (.add (.pow (.lit (Fintype.card ι + 1)) 2)
    (.total fun i => .mul (.mul (.lit 2) (.lit (a i))) (.mul (.lit d) (.var i))))

/-- A ball of radius (card ι + 1)/d centered at a/d, with d positive. -/
theorem grid_identity (d : ℕ) (a : ι → ℕ) (z : ι → ℝ) :
    (left d a).eval z - (right d a).eval z =
      (∑ i, ((d : ℝ) * z i - a i) ^ 2) - ((Fintype.card ι : ℝ) + 1) ^ 2 := by
  have expand (i : ι) :
      ((d : ℝ) * z i - a i) ^ 2 =
        ((d : ℝ) * z i) ^ 2 + (a i : ℝ) ^ 2 - 2 * (a i : ℝ) * (d * z i) := by ring
  simp only [left, right, Expr.eval, Nat.cast_add, Nat.cast_one, Nat.cast_ofNat,
    expand, Finset.sum_sub_distrib]
  ring

omit [Fintype ι] in
private theorem grid_round (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (d : ℕ) :
    ∃ a : ι → ℕ, ∀ i, 0 ≤ (d : ℝ) * v i - a i ∧ (d : ℝ) * v i - a i < 1 := by
  refine ⟨fun i => ⌊(d : ℝ) * v i⌋₊, fun i => ?_⟩
  exact ⟨sub_nonneg.mpr (Nat.floor_le (mul_nonneg (Nat.cast_nonneg d) (hv i))),
    sub_lt_iff_lt_add'.mpr (Nat.lt_floor_add_one _)⟩

/-- A nonnegative candidate outside a compact nonnegative image is strictly
separated by two explicit finite expressions. -/
theorem grid_separator {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hn : ∀ z ∈ K, ∀ i, 0 ≤ z i) (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) (hout : v ∉ K) :
    ∃ p q : Expr ι, 0 < p.eval v ∧ p.eval v < q.eval v ∧
      ∀ z ∈ K, 0 < q.eval z ∧ q.eval z < p.eval z := by
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.mp hK.isClosed.isOpen_compl v hout
  let m : ℝ := Fintype.card ι
  have hm : 0 ≤ m := Nat.cast_nonneg _
  obtain ⟨d, hd⟩ := exists_nat_gt ((m + 2) / r)
  have hsize : m + 2 < (d : ℝ) * r := (div_lt_iff₀ hr).mp hd
  have hdpos : (0 : ℝ) < d := lt_trans (by positivity) hd
  obtain ⟨a, ha⟩ := grid_round v hv d
  refine ⟨left d a, right d a, ?_, ?_, ?_⟩
  · unfold left
    rw [Expr.eval, Expr.eval, Nat.cast_one]
    exact add_pos_of_pos_of_nonneg zero_lt_one (Expr.eval_nonneg _ hv)
  · have bound : (∑ i, ((d : ℝ) * v i - a i) ^ 2) ≤ m := by
      calc
        _ ≤ ∑ _i : ι, (1 : ℝ) := by
          refine Finset.sum_le_sum fun i _ => ?_
          have hi := sq_le_sq' (show -(1 : ℝ) ≤ (d : ℝ) * v i - a i from
            le_trans (neg_nonpos.mpr zero_le_one) (ha i).1) (ha i).2.le
          simpa using hi
        _ = m := by simp [m]
    rw [← sub_neg, grid_identity]
    change _ - (m + 1) ^ 2 < 0
    nlinarith [sq_nonneg m]
  · intro z hz
    constructor
    · unfold right
      rw [Expr.eval, Expr.eval, Nat.cast_one]
      exact add_pos_of_pos_of_nonneg zero_lt_one (Expr.eval_nonneg _ (hn z hz))
    · rw [← sub_pos, grid_identity]
      change 0 < _ - (m + 1) ^ 2
      by_contra! hfail
      have hsum := sub_nonpos.mp hfail
      have hzball : z ∈ Metric.ball v r := by
        rw [Metric.mem_ball, dist_pi_lt_iff hr]
        intro i
        have hterm : ((d : ℝ) * z i - a i) ^ 2 ≤
            ∑ j, ((d : ℝ) * z j - a j) ^ 2 :=
          Finset.single_le_sum (f := fun j => ((d : ℝ) * z j - a j) ^ 2)
            (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
        obtain ⟨lo, hi⟩ := abs_le_of_sq_le_sq' (hterm.trans hsum) (by positivity)
        obtain ⟨hvi, hvj⟩ := ha i
        rw [Real.dist_eq, abs_lt]
        constructor
        · apply lt_of_mul_lt_mul_left _ hdpos.le
          linarith
        · apply lt_of_mul_lt_mul_left _ hdpos.le
          linarith
      exact hball hzball hz

/-- Repetition makes a strict advantage exceed any fixed positive overhead. -/
theorem amplify {a b : ℝ} (ha : 0 < a) (hab : a < b) {k : ℕ} (hk : 0 < k) :
    ∃ n : ℕ, 0 < n ∧ (k : ℝ) * a ^ n < b ^ n := by
  obtain ⟨n, h⟩ := pow_unbounded_of_one_lt (k : ℝ) ((one_lt_div ha).mpr hab)
  refine ⟨n, Nat.pos_of_ne_zero ?_, ?_⟩
  · intro he
    rw [he, pow_zero] at h
    have hk' : (1 : ℝ) ≤ k := by exact_mod_cast hk
    exact (not_lt.mpr hk') h
  · rw [div_pow] at h
    exact (lt_div_iff₀ (pow_pos ha _)).mp h

/-- Joint spectral projection on a fixed finite enclosure.
The two comparison hypotheses are inputs, not axioms added to Lean.
Every candidate outside the image violates one finite comparison. -/
theorem finite_projection {K : Set (ι → ℝ)} (hK : IsCompact K)
    (hn : ∀ z ∈ K, ∀ i, 0 ≤ z i)
    (arrow : Expr ι → Expr ι → Prop)
    (sound : ∀ p q, arrow p q → ∀ z ∈ K, q.eval z ≤ p.eval z)
    (strict : ∀ p q, (∀ z ∈ K, 0 < q.eval z ∧ q.eval z < p.eval z) →
      ∃ k : ℕ, 0 < k ∧ ∀ n : ℕ, 0 < n → arrow (.mul (.lit k) (.pow p n)) (.pow q n))
    (v : ι → ℝ) (hv : ∀ i, 0 ≤ v i) :
    v ∈ K ↔ ∀ p q, arrow p q → q.eval v ≤ p.eval v := by
  constructor
  · exact fun h p q hpq => sound p q hpq v h
  · intro valid
    by_contra hout
    obtain ⟨p, q, hp, hpq, hall⟩ := grid_separator hK hn v hv hout
    obtain ⟨k, hk, convert⟩ := strict p q hall
    obtain ⟨n, hn', bad⟩ := amplify hp hpq hk
    have h := valid _ _ (convert n hn')
    simp only [Expr.eval] at h
    exact (not_le.mpr bad) h

end

end R2DSpectral.Joint
