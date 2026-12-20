import R2DPartI.Realization

/-!
# Signed comparison on fixed intersections

Each element of T belongs to one local closure and one enclosing
occurrence. The two maps are fixed, so an empty intersection cannot
receive a weight. Several elements may have the same pair of labels.

For arbitrary prescribed readings, a common signed weight exists exactly
when the two totals agree in every connected component. On a connected
domain with uniform readings this existence statement is equivalent to
P4. Independent restrictions on the weights are needed to explain the
equality. The proof allows negative contributions and gives no criterion
for nonnegative weights.
-/

set_option autoImplicit false

noncomputable section
namespace R2D.PartI.ComparisonGraph
open Finset Realization
open scoped Classical

variable {T V L U : Type}

private def edge (p q : T → V) (i j : V) : Prop := ∃ t, p t = i ∧ q t = j

/-- Components ignore orientation and include isolated vertices. -/
def Component (p q : T → V) := Quotient (Relation.EqvGen.setoid (edge p q))

def component (p q : T → V) (i : V) : Component p q :=
  Quotient.mk (Relation.EqvGen.setoid (edge p q)) i

private def root (p q : T → V) (k : Component p q) : V :=
  Quotient.out (s := Relation.EqvGen.setoid (edge p q)) k

private theorem same_component (p q : T → V) (t : T) :
    component p q (p t) = component p q (q t) :=
  Quotient.sound (s := Relation.EqvGen.setoid (edge p q))
    (Relation.EqvGen.rel _ _ ⟨t, rfl, rfl⟩)

variable [Fintype T]

/-- A path can transfer any signed amount. Each internal vertex cancels. -/
private theorem transfer (p q : T → V) {i j : V}
    (h : Relation.EqvGen (edge p q) i j) (s : ℝ) :
    ∃ w : T → ℝ, ∀ f : V → ℝ,
      ∑ t, w t * (f (p t) - f (q t)) = s * (f i - f j) := by
  induction h with
  | rel i j e =>
    obtain ⟨t, rfl, rfl⟩ := e
    refine ⟨fun u => if t = u then s else 0, fun f => ?_⟩
    simp [ite_mul]
  | refl i =>
    exact ⟨fun _ => 0, fun _ => by simp⟩
  | symm i j _ ih =>
    obtain ⟨w, hw⟩ := ih
    refine ⟨fun t => -w t, fun f => ?_⟩
    simp only [neg_mul, sum_neg_distrib, hw]
    ring
  | trans i j k _ _ ih₁ ih₂ =>
    obtain ⟨w, hw⟩ := ih₁
    obtain ⟨z, hz⟩ := ih₂
    refine ⟨fun t => w t + z t, fun f => ?_⟩
    simp only [add_mul, sum_add_distrib, hw, hz]
    ring

variable [Fintype V]

private theorem transport (p q : T → V) (b : V → ℝ) :
    (∃ w : T → ℝ, ∀ f : V → ℝ,
      ∑ t, w t * (f (p t) - f (q t)) = ∑ i, b i * f i) ↔
    ∀ k : Component p q, ∑ i, (if component p q i = k then b i else 0) = 0 := by
  constructor
  · rintro ⟨w, hw⟩ k
    have hh := hw (fun i => if component p q i = k then 1 else 0)
    simp_rw [same_component p q] at hh
    simpa [mul_ite] using hh.symm
  · intro h
    have hr (i : V) : Relation.EqvGen (edge p q) i (root p q (component p q i)) :=
      Quotient.exact (s := Relation.EqvGen.setoid (edge p q))
        (Quotient.out_eq (s := Relation.EqvGen.setoid (edge p q))
          (component p q i)).symm
    choose w hw using fun i => transfer p q (hr i) (b i)
    refine ⟨fun t => ∑ i, w i t, fun f => ?_⟩
    simp only [sum_mul]
    rw [sum_comm]
    simp_rw [hw, mul_sub, sum_sub_distrib]
    suffices hz : ∑ i, b i * f (root p q (component p q i)) = 0 by rw [hz, sub_zero]
    letI : Fintype (Component p q) := Fintype.ofSurjective (component p q)
      (fun k => ⟨root p q k, Quotient.out_eq (s := Relation.EqvGen.setoid (edge p q)) k⟩)
    rw [← sum_fiberwise univ (component p q)]
    apply sum_eq_zero
    intro k _
    calc
      _ = ∑ i ∈ univ.filter (fun i => component p q i = k), b i * f (root p q k) := by
        apply sum_congr rfl
        intro i hi
        rw [(mem_filter.mp hi).2]
      _ = 0 := by rw [← sum_mul, sum_filter, h, zero_mul]

variable [Fintype L] [Fintype U]

/-- The same signed contribution is included once on each side. -/
def Fits (p : T → L) (q : T → U) (a : L → ℝ) (b : U → ℝ) : Prop :=
  ∃ w : T → ℝ,
    (∀ l, ∑ t, (if p t = l then w t else 0) = a l) ∧
    (∀ u, ∑ t, (if q t = u then w t else 0) = b u)

private theorem regroup (p : T → L) (w : T → ℝ) (a : L → ℝ)
    (h : ∀ l, ∑ t, (if p t = l then w t else 0) = a l) (g : L → ℝ) :
    ∑ t, w t * g (p t) = ∑ l, a l * g l := by
  simp_rw [← h, sum_mul]
  rw [sum_comm (s := (univ : Finset L))]
  simp [ite_mul]

/-- Exact criterion on the given domain. Every connected part must
balance separately, even when local and enclosing readings vary. -/
theorem fits_iff (p : T → L) (q : T → U) (a : L → ℝ) (b : U → ℝ) :
    Fits p q a b ↔
    ∀ k : Component (Sum.inl ∘ p) (Sum.inr ∘ q),
      (∑ l, if component (Sum.inl ∘ p) (Sum.inr ∘ q) (.inl l) = k then a l else 0) =
      ∑ u, if component (Sum.inl ∘ p) (Sum.inr ∘ q) (.inr u) = k then b u else 0 := by
  have neg_if (P : Prop) [Decidable P] (x : ℝ) :
      (if P then -x else 0) = -(if P then x else 0) := by split <;> simp
  have ht := transport (Sum.inl ∘ p) (Sum.inr ∘ q) (Sum.elim a (fun u => -b u))
  simp only [Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Function.comp_apply,
    neg_mul, sum_neg_distrib, neg_if, ← sub_eq_add_neg, sub_eq_zero] at ht
  rw [← ht]
  constructor
  · rintro ⟨w, ha, hb⟩
    refine ⟨w, fun f => ?_⟩
    simp_rw [mul_sub, sum_sub_distrib]
    exact congrArg₂ (· - ·) (regroup p w a ha (f ∘ Sum.inl))
      (regroup q w b hb (f ∘ Sum.inr))
  · rintro ⟨w, hw⟩
    refine ⟨w, fun l => ?_, fun u => ?_⟩
    · simpa [mul_ite] using hw (Sum.elim (fun i => if i = l then 1 else 0) (fun _ => 0))
    · simpa [mul_ite, mul_neg] using hw (Sum.elim (fun _ => 0) (fun i => if i = u then 1 else 0))

/-- For a connected incidence graph a single total equality suffices. -/
theorem connected_iff [Nonempty L] (p : T → L) (q : T → U) (a : L → ℝ) (b : U → ℝ)
    (conn : Subsingleton (Component (Sum.inl ∘ p) (Sum.inr ∘ q))) :
    Fits p q a b ↔ ∑ l, a l = ∑ u, b u := by
  rw [fits_iff]
  obtain ⟨l⟩ := ‹Nonempty L›
  constructor
  · intro h
    simpa only [if_pos (conn.elim _ _)] using
      h (component (Sum.inl ∘ p) (Sum.inr ∘ q) (.inl l))
  · intro h k
    simpa only [if_pos (conn.elim _ _)] using h

/-- The existence of weights fitted to uniform readings on connected
incidence is precisely P4. The graph by itself supplies no calibration. -/
theorem connected_uniform_iff_p4 [Nonempty L] (p : T → L) (q : T → U)
    (conn : Subsingleton (Component (Sum.inl ∘ p) (Sum.inr ∘ q)))
    (dA out bg scale : ℝ) :
    Fits p q (fun _ => dA) (fun _ => (out + bg) * scale) ↔
    RecurrenceLaw dA out bg scale (Fintype.card U) (Fintype.card L) := by
  rw [connected_iff p q _ _ conn, weighted_iff Fintype.card_pos]
  simp only [sum_const, card_univ, nsmul_eq_mul]
  rw [mul_comm (Fintype.card L : ℝ), mul_comm (Fintype.card U : ℝ)]

/-- Equal global totals can hide a discrepancy on separated parts.
Each local label is incident only to the identical enclosing label. -/
theorem separated_example :
    (∑ i : Bool, if i then (2 : ℝ) else 1) = (∑ i : Bool, if i then (1 : ℝ) else 2) ∧
    ¬ Fits (id : Bool → Bool) id (fun i => if i then 2 else 1)
      (fun i => if i then 1 else 2) := by
  constructor
  · norm_num [Fintype.sum_bool]
  · rintro ⟨w, ha, hb⟩
    have hh := (ha true).symm.trans (hb true)
    norm_num at hh

end R2D.PartI.ComparisonGraph
end
