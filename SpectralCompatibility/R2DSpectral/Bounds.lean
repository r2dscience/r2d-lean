import R2DSpectral.Reference
import R2DSpectral.Whole

/-!
# Sharp operational bounds for an arbitrary target

The upper comparison produces n copies of the target and an independent
product of shared labels. The lower comparison consumes n copies alongside
a tagged sum of products. Erasing the target leaves two reference prices.

All prices inside the approximation argument are logarithms in units of the
local scale. The parameter b is true for production and false for consumption.
The latter bounds the negative price from above.
-/

namespace R2DSpectral.Bounds
open Joint Whole Grammar Penalty Prices
noncomputable section

variable {T L Ω : Type*} [Fintype T] [Fintype L] [TopologicalSpace Ω]
local notation "E" => Expr (T ⊕ L)
variable (A : Stage T L Ω)

/-- Set the target price to zero, leaving just the reference labels. -/
def unitPoint : T ⊕ L → ℝ := A.proposed (fun _ => 0)

theorem unit_pos (i : T ⊕ L) : 0 < unitPoint A i := by
  cases i <;> exact Real.rpow_pos_of_pos zero_lt_two _

@[simp] theorem unit_target (t : T) : unitPoint A (.inl t) = 1 := by
  simp [unitPoint, Stage.proposed]

def coords (x : Ω) (i : L) := Real.logb 2 (A.point x (.inr i))
def anchor (i : L) := A.width i / A.scale
def reading (t : T) (x : Ω) := Real.logb 2 (A.point x (.inl t))

theorem log_cont (i : T ⊕ L) : Continuous (fun x => Real.logb 2 (A.point x i)) := by
  have h := (continuous_apply i).comp A.point_cont
  exact Real.continuous_logb'.comp (h.subtype_mk fun x => A.point_pos x i)

theorem at_unit (l : L) : Real.logb 2 (unitPoint A (.inr l)) = anchor A l :=
  Real.logb_rpow zero_lt_two one_lt_two.ne'

theorem calibrated (x : Ω) (hx : coords A x = anchor A) : x ∈ A.fiber := by
  intro l
  have h : Real.logb 2 (A.point x (.inr l)) = A.width l / A.scale := congrFun hx l
  rw [← h, Real.rpow_logb zero_lt_two one_lt_two.ne' (A.point_pos x _)]

/-- A certificate uses only a finite exact comparison and reference readings.
The input may have tagged alternatives. The output is a single product.
Every branch on the target side contains the same positive number of copies. -/
def certificate (t : T) (b : Bool) (u : ℝ) : Prop :=
  ∃ (n : ℕ) (p q : E), 0 < n ∧
    Form t true (if b then 0 else n) p ∧
    Form t false (if b then n else 0) q ∧ A.arrow p q ∧
    u = A.scale * ((p.logE (unitPoint A) - q.logE (unitPoint A)) / n)

private theorem log_factor {t : T} {p : E} {s : Bool} {n : ℕ} (hp : Form t s n p)
    (x : A.fiber) : p.logE (A.point x) =
      p.logE (unitPoint A) + n * reading A t x := by
  have h : ∀ l, A.point x (.inr l) = unitPoint A (.inr l) := x.property
  have hpow := Expr.logE_pow (p := Expr.var (Sum.inl t : T ⊕ L)) (z := A.point x)
    (A.point_pos x (.inl t)) n
  unfold Expr.logE reading
  rw [hp.factor h (unit_target A t), Real.logb_mul (hp.pos (unit_pos A)).ne'
    (pow_pos (A.point_pos _ _) n).ne']
  exact congrArg (fun v => Real.logb 2 (p.eval (unitPoint A)) + v) hpow

/-- No exact comparison understates the cost of the chosen orientation. -/
theorem sound {t : T} {b : Bool} {u : ℝ} (hu : certificate A t b u) (x : A.fiber) :
    orient b (A.price x t) ≤ u := by
  obtain ⟨n,p,q,hn,hp,hq,hpq,rfl⟩ := hu
  have h := (Expr.logE_le (hq.pos (A.point_pos x)) (hp.pos (A.point_pos x))).mpr
    (A.sound p q hpq x)
  rw [log_factor A hq, log_factor A hp] at h
  have h' : orient b (reading A t x) ≤ (p.logE (unitPoint A) - q.logE (unitPoint A)) / n := by
    apply (le_div_iff₀ (Nat.cast_pos.mpr hn)).mpr
    cases b <;> simp [orient] at h ⊢ <;> linarith
  refine le_trans ?_ (mul_le_mul_of_nonneg_left h' A.scale_pos.le)
  cases b <;> simp [orient, Stage.price, reading]

/-- Start with strict separation of raw points. Amplification removes the
single constant number of copies in the strict comparison hypothesis. -/
private theorem amplify {t : T} {b : Bool} {n : ℕ} {p q : E} (hn : 0 < n)
    (hp : Form t true (if b then 0 else n) p)
    (hq : Form t false (if b then n else 0) q)
    (h : ∀ x, q.logE (A.point x) < p.logE (A.point x))
    (r : ℝ) (hr : p.logE (unitPoint A) - q.logE (unitPoint A) < n * r) :
    ∃ u < A.scale * r, certificate A t b u := by
  obtain ⟨k,hk,hk'⟩ := A.strict p q fun x =>
    ⟨hq.pos (A.point_pos x), (Expr.logE_lt (hq.pos (A.point_pos x))
      (hp.pos (A.point_pos x))).mp (h x)⟩
  obtain ⟨m,hm,hm'⟩ := absorb (Real.logb 2 k)
    (n * r - (p.logE (unitPoint A) - q.logE (unitPoint A))) (sub_pos.mpr hr)
  let P : E := .mul (.lit k) (.pow p m)
  let Q : E := .pow q m
  have hP : Form t true (if b then 0 else n*m) P := by
    have H := (Form.lit (t := t) hk).mul (hp.pow m)
    cases b <;> simpa [P] using H
  have hQ : Form t false (if b then n*m else 0) Q := by
    cases b <;> simpa [Q] using hq.pow m
  refine ⟨_, ?_, n*m, P, Q, Nat.mul_pos hn hm, hP, hQ, hk' m hm, rfl⟩
  apply mul_lt_mul_of_pos_left _ A.scale_pos
  apply (div_lt_iff₀ (Nat.cast_pos.mpr (Nat.mul_pos hn hm))).mpr
  unfold P Q
  rw [Expr.logE_mul (p := .lit k) (q := .pow p m) (Nat.cast_pos.mpr hk)
      (pow_pos (hp.pos (unit_pos A)) _), Expr.logE_lit, Expr.logE_pow (hp.pos (unit_pos A)),
      Expr.logE_pow (hq.pos (unit_pos A)), Nat.cast_mul]
  linarith


/-- Put all copies of the target on the output side (production) or the input
side (consumption). A strict log comparison now has the required grammar. -/
private theorem insert_target {t : T} {b : Bool} {n : ℕ} {p q : E} (hn : 0 < n)
    (hp : Form t true 0 p) (hq : Form t false 0 q)
    (h : ∀ x, n * orient b (reading A t x) < p.logE (A.point x) - q.logE (A.point x))
    (r : ℝ) (hr : p.logE (unitPoint A) - q.logE (unitPoint A) < n * r) :
    ∃ u < A.scale * r, certificate A t b u := by
  let V : E := .pow (.var (.inl t)) n
  have hV : Form t false n V := by
    simpa [V] using (Form.target (t := t) (L := L) (allow := false)).pow n
  have he (z : T ⊕ L → ℝ) (hz : ∀ i, 0 < z i) :
      V.logE z = n * Real.logb 2 (z (.inl t)) :=
    Expr.logE_pow (p := Expr.var (Sum.inl t : T ⊕ L)) (z := z) (hz _) n
  have h0 : V.logE (unitPoint A) = 0 := by simp [he _ (unit_pos A)]
  cases b with
  | false =>
    refine amplify A (t := t) (b := false) (p := p.mul V) (q := q) hn
      (by simpa using hp.mul hV.relax) hq ?_ r ?_
    · intro x
      rw [Expr.logE_mul (hp.pos (A.point_pos x)) (hV.pos (A.point_pos x)),
        he _ (A.point_pos x)]
      have hx := h x
      simp only [reading, orient, Bool.false_eq_true, if_false] at hx
      linarith
    · rw [Expr.logE_mul (hp.pos (unit_pos A)) (hV.pos (unit_pos A)), h0, add_zero]
      exact hr
  | true =>
    refine amplify A (t := t) (b := true) (p := p) (q := q.mul V) hn
      hp (by simpa using hq.mul hV) ?_ r ?_
    · intro x
      rw [Expr.logE_mul (hq.pos (A.point_pos x)) (hV.pos (A.point_pos x)),
        he _ (A.point_pos x)]
      have hx := h x
      simp only [reading, orient, if_true] at hx
      linarith
    · rw [Expr.logE_mul (hq.pos (unit_pos A)) (hV.pos (unit_pos A)), h0, add_zero]
      exact hr

variable [CompactSpace Ω] [Nonempty L]

/-- Every strict bound on a calibrated fiber admits a finite witness.
The error from rounding is less than one and tagging costs at most the
logarithm of the number of branches. Both disappear per target copy. -/
theorem sharp [Nonempty A.fiber] (t : T) (b : Bool) (R : ℝ)
    (hr : ∀ x : A.fiber, orient b (A.price x t) < R) :
    ∃ u < R, certificate A t b u := by
  let f (x : Ω) := orient b (reading A t x)
  have cf : Continuous f := by
    cases b
    · exact (log_cont A (.inl t)).neg
    · exact log_cont A (.inl t)
  obtain ⟨x,hx,hmax⟩ := A.fiber_closed.isCompact.exists_isMaxOn
    (Set.nonempty_coe_sort.mp ‹Nonempty A.fiber›) cf.continuousOn
  have hxr : f x < R / A.scale := by
    apply (lt_div_iff₀ A.scale_pos).mpr
    have hc := hr ⟨x,hx⟩
    cases b <;> simpa [f, orient, reading, Stage.price, mul_comm] using hc
  obtain ⟨r,hl,hu⟩ := exists_between hxr
  have hcal : ∀ y, coords A y = anchor A → f y < r :=
    fun y hy => (hmax (calibrated A y hy)).trans_lt hl
  obtain ⟨L',hL⟩ := uniform_bound f cf (coords A) (fun i => log_cont A (.inr i))
    (anchor A) r hcal
  obtain ⟨n,hn,hn'⟩ := absorb (1 + Real.logb 2 (Fintype.card (L × Bool)))
    (R / A.scale - r) (sub_pos.mpr hu)
  obtain ⟨p,q,hp,hq,eq⟩ := Reference.realize t n L' r (anchor A)
  have hraw : ∀ y, n * orient b (reading A t y) < p.logE (A.point y) - q.logE (A.point y) := by
    intro y
    rw [eq _ (A.point_pos y)]
    obtain ⟨j,hj⟩ := dominates hn r (f y) (anchor A) (coords A y) (hL y)
    exact hj.trans_le (le_tagged _ j)
  have hunit : p.logE (unitPoint A) - q.logE (unitPoint A) < n * (R/A.scale) := by
    rw [eq _ (unit_pos A), funext (at_unit A)]
    have htag := tagged_le (branch n L' r (anchor A) (anchor A)) (n * r + 1)
      (fun j => (at_anchor n L' r (anchor A) j).le)
    exact htag.trans_lt (by linarith)
  have fin := insert_target A hn hp hq hraw (R / A.scale) hunit
  rw [mul_div_cancel₀ _ A.scale_pos.ne'] at fin
  exact fin

end
end R2DSpectral.Bounds
