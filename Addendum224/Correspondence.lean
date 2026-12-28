/-
R²D • One four-count equation under two readings
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Mirror
import Primitive

namespace R2D.Correspondence

variable {a b d e n : Nat}

/-- Serial rows (a,b), (e,d); directed factors a/b, d/e. -/
theorem same_equation :
    Primitive.coherent a b e d ↔ Mirror.Reciprocal a b d e := Iff.rfl

theorem same_primitive (g : Mirror.Positive a b d e) :
    Mirror.Reciprocal a b d e ↔
      Primitive.first a b = Primitive.first e d ∧
      Primitive.second a b = Primitive.second e d :=
  same_equation.symm.trans (Primitive.same_primitive_iff g.1 g.2.2.2)

theorem weights_iff_label (g : Mirror.Positive a b d e) :
    (∃ s t : Nat, 0 < s ∧ 0 < t ∧ a*s=b*t ∧ e*s=d*t) ↔
    ∃ R : Nat → Nat → Nat,
      Mirror.Keeps a b d e R ∧ Mirror.Symmetric R ∧ Mirror.Faithful R :=
  (Primitive.common_weights_iff g.1 g.2.1).symm.trans
    (same_equation.trans (Mirror.reciprocal_iff_reading g))

theorem all_joins_iff_product (g : Mirror.Positive a b d e) :
    (∀ k, Primitive.additiveAt a b e d k) ↔
    Mirror.Keeps a b d e Mirror.PairCount :=
  (Primitive.serial_iff g.1).trans
    (same_equation.trans (Mirror.reciprocal_iff_pair_count g))

theorem finite_join_iff_product (g : Mirror.Positive a b d e)
    (h : Primitive.defect a b e d < n*Primitive.blocks a b + Primitive.blocks e d) :
    Primitive.additiveAt a b e d n ↔ Mirror.Keeps a b d e Mirror.PairCount :=
  (Primitive.one_test g.1 h).trans
    (same_equation.trans (Mirror.reciprocal_iff_pair_count g))

theorem exchanged_row :
    Primitive.coherent 2 3 4 6 ∧ Mirror.Reciprocal 2 3 6 4 ∧
    ¬ Primitive.coherent 2 3 3 2 ∧ ¬ Mirror.Reciprocal 2 3 2 3 := by
  unfold Primitive.coherent Mirror.Reciprocal
  decide
end R2D.Correspondence
