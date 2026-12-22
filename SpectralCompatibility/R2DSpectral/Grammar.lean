import R2DSpectral.Joint

/-!
# Homogeneous comparison expressions

An expression of degree n contains n copies of the specified target in
every tagged alternative. The Boolean flag controls whether distinct
alternatives may be combined by a sum. A positive literal of any size
is permitted in a product, since it is one full-site shared index.
-/

namespace R2DSpectral.Grammar

open R2DSpectral.Joint

variable {T L : Type*}

/-- Degree in one target. The false flag restricts the expression to products. The true flag also
admits tagged alternatives, all of which must carry the same degree. -/
inductive Form (t : T) : Bool → ℕ → Expr (T ⊕ L) → Prop where
  | lit {allow : Bool} {k : ℕ} (hk : 0 < k) : Form t allow 0 (.lit k)
  | lab {allow : Bool} (l : L) : Form t allow 0 (.var (.inr l))
  | target {allow : Bool} : Form t allow 1 (.var (.inl t))
  | mul {allow : Bool} {n m : ℕ} {p q : Expr (T ⊕ L)}
      (hp : Form t allow n p) (hq : Form t allow m q) :
      Form t allow (n + m) (.mul p q)
  | pow {allow : Bool} {n : ℕ} {p : Expr (T ⊕ L)} (hp : Form t allow n p) (k : ℕ) :
      Form t allow (n * k) (.pow p k)
  | add {n : ℕ} {p q : Expr (T ⊕ L)}
      (hp : Form t true n p) (hq : Form t true n q) : Form t true n (.add p q)

variable {t : T} {b : Bool} {n : ℕ} {p : Expr (T ⊕ L)}

/-- A product-only expression also belongs to the more general grammar. -/
theorem Form.relax (hp : Form t b n p) : Form t true n p := by
  induction hp with
  | lit hk => exact .lit hk
  | lab l => exact .lab l
  | target => exact .target
  | mul _ _ ih jh => exact .mul ih jh
  | pow _ k ih => exact .pow ih k
  | add _ _ ih jh => exact .add ih jh

variable [Fintype T] [Fintype L]

/-- A positive evaluation on every generator gives a positive result. -/
theorem Form.pos (hp : Form t b n p) {z : T ⊕ L → ℝ} (hz : ∀ i, 0 < z i) :
    0 < p.eval z := by
  induction hp with
  | lit hk => exact Nat.cast_pos.mpr hk
  | lab l => exact hz (.inr l)
  | target => exact hz (.inl t)
  | mul _ _ ih jh => exact mul_pos ih jh
  | pow _ k ih => exact pow_pos ih k
  | add _ _ ih jh => exact add_pos ih jh

/-- Erasing the target by giving it unit value leaves the reference cost.
Restoring it multiplies every branch by the same factor. -/
theorem Form.factor (hp : Form t b n p) {x y : T ⊕ L → ℝ}
    (h : ∀ l, x (.inr l) = y (.inr l)) (hy : y (.inl t) = 1) :
    p.eval x = p.eval y * x (.inl t) ^ n := by
  induction hp with
  | lit hk => simp only [Expr.eval, pow_zero, mul_one]
  | lab l => simp only [Expr.eval, pow_zero, mul_one, h l]
  | target => simp only [Expr.eval, pow_one, hy, one_mul]
  | mul _ _ ih jh =>
    rw [Expr.eval, Expr.eval, ih, jh, pow_add, mul_mul_mul_comm]
  | pow _ k ih => rw [Expr.eval, Expr.eval, ih, mul_pow, pow_mul]
  | add _ _ ih jh => rw [Expr.eval, Expr.eval, ih, jh, add_mul]

/-- Any nonempty finite family of reference alternatives is one admissible
tagged expression. The resulting expression works at every valuation. -/
theorem sum_form {J : Type*} [Fintype J] [Nonempty J] (p : J → Expr (T ⊕ L))
    (h : ∀ j, Form t true 0 (p j)) :
    ∃ e, Form t true 0 e ∧ ∀ z, e.eval z = ∑ j, (p j).eval z := by
  classical
  suffices hs : ∀ s : Finset J, s.Nonempty →
      ∃ e, Form t true 0 e ∧ ∀ z, e.eval z = ∑ j ∈ s, (p j).eval z from
    hs Finset.univ Finset.univ_nonempty
  intro s
  induction s using Finset.induction_on with
  | empty => simp
  | @insert j s hj ih =>
    intro _
    by_cases hs : s.Nonempty
    · obtain ⟨e, he, hev⟩ := ih hs
      refine ⟨.add (p j) e, .add (h j) he, fun z => ?_⟩
      rw [Expr.eval, hev z, Finset.sum_insert hj]
    · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
      exact ⟨p j, h j, fun z => by simp⟩

/-- A finite product of reference products is again a reference product.
For the empty family, use the full-site label of size one. -/
theorem prod_form {J : Type*} [Fintype J] (p : J → Expr (T ⊕ L))
    (h : ∀ j, Form t false 0 (p j)) :
    ∃ e, Form t false 0 e ∧ ∀ z, e.eval z = ∏ j, (p j).eval z := by
  classical
  suffices hs : ∀ s : Finset J,
      ∃ e, Form t false 0 e ∧ ∀ z, e.eval z = ∏ j ∈ s, (p j).eval z from
    hs Finset.univ
  intro s
  induction s using Finset.induction_on with
  | empty => exact ⟨.lit 1, .lit (by decide), fun z => by simp [Expr.eval]⟩
  | @insert j s hj ih =>
    obtain ⟨e, he, hev⟩ := ih
    refine ⟨.mul (p j) e, .mul (h j) he, fun z => ?_⟩
    rw [Expr.eval, hev z, Finset.prod_insert hj]

end R2DSpectral.Grammar
