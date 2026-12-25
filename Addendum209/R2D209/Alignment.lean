import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Quotient
import Mathlib.Data.Fintype.Sigma
import Mathlib.SetTheory.Cardinal.Finite
import Mathlib.Logic.Relation

/-! # Comparing lifts at the edges of a graph

The components of an edge relation E are the classes of its reflexive,
symmetric and transitive closure. The choice of one Bool per vertex
specifies a presentation relative to fixed temporary representatives.
-/
namespace R2D209.Alignment
open Function
open scoped Classical
set_option autoImplicit false
noncomputable section

variable {V : Type*} (E : V → V → Prop)

def report (x : V → Bool) : ∀ u v, E u v → Bool :=
  fun u v _ => x u ^^ x v

theorem component_iff (u v : V) :
    Quot.mk E u = Quot.mk E v ↔ Relation.EqvGen E u v := Quot.eq

theorem exchange (a b c d : Bool) :
    (a ^^ b) = (c ^^ d) ↔ (a ^^ c) = (b ^^ d) := by
  cases a <;> cases b <;> cases c <;> cases d <;> decide

theorem same_report (x y : V → Bool) :
    report E y = report E x ↔ ∀ u v, E u v → (x u ^^ y u) = (x v ^^ y v) := by
  constructor
  · intro h u v e
    exact (exchange _ _ _ _).mp (congrFun (congrFun (congrFun h.symm u) v) e)
  · intro h
    symm
    funext u v e
    exact (exchange _ _ _ _).mpr (h u v e)

/-- One unrestricted binary shift on each component is exactly the freedom
remaining over a fixed set of edge reports. -/
def shifts (x : V → Bool) :
    {y // report E y = report E x} ≃ (Quot E → Bool) where
  toFun y := Quot.lift (fun u => x u ^^ y.val u) ((same_report E x y.val).mp y.property)
  invFun t := ⟨fun u => x u ^^ t (Quot.mk E u), by
    apply (same_report E x _).mpr
    intro u v e
    simp [Quot.sound e]⟩
  left_inv y := by
    apply Subtype.ext
    funext u
    change (x u ^^ (x u ^^ y.val u)) = y.val u
    simp
  right_inv t := by
    funext q
    induction q using Quot.ind with
    | mk u =>
      change (x u ^^ (x u ^^ t (Quot.mk E u))) = t (Quot.mk E u)
      simp

theorem all_alignments (x y : V → Bool) :
    report E y = report E x ↔
    ∃ t : Quot E → Bool, ∀ u, y u = (x u ^^ t (Quot.mk E u)) := by
  constructor
  · intro h
    refine ⟨shifts E x ⟨y,h⟩, fun u => ?_⟩
    change y u = (x u ^^ (x u ^^ y u))
    simp
  · rintro ⟨t,ht⟩
    apply (same_report E x y).mpr
    intro u v e
    simp [ht u, ht v, Quot.sound e]

theorem triangle (a b c : Bool) :
    ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) := by
  cases a <;> cases b <;> cases c <;> decide

theorem reverse_both (a b : Bool) : ((!a) ^^ (!b)) = (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem reverse_one (a b : Bool) : ((!a) ^^ b) ≠ (a ^^ b) := by
  cases a <;> cases b <;> decide

theorem binary_count {A : Type*} [Finite A] :
    Nat.card (A → Bool) = 2 ^ Nat.card A := by
  rw [Nat.card_fun, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool]

variable [Finite V]

theorem presentations (x : V → Bool) :
    Nat.card {y // report E y = report E x} = 2 ^ Nat.card (Quot E) :=
  (Nat.card_congr (shifts E x)).trans binary_count

/-- Count all inputs by the reports attained, including when no edge is present. -/
theorem decomposition :
    Nat.card (Set.range (report E)) * 2 ^ Nat.card (Quot E) = 2 ^ Nat.card V := by
  let f := Set.rangeFactorization (report E)
  have h (z : Set.range (report E)) :
      Nonempty ({x // f x = z} ≃ (Quot E → Bool)) := by
    obtain ⟨z, x, rfl⟩ := z
    have p (y : V → Bool) : f y = ⟨report E x, by exact ⟨x,rfl⟩⟩ ↔ report E y = report E x :=
      Subtype.ext_iff
    exact ⟨(Equiv.subtypeEquivRight p).trans (shifts E x)⟩
  let e := (Equiv.sigmaFiberEquiv f).symm.trans
    ((Equiv.sigmaCongrRight (fun z => Classical.choice (h z))).trans
     (Equiv.sigmaEquivProd _ _))
  have total := Nat.card_congr e.symm
  rw [Nat.card_prod, binary_count, binary_count] at total
  exact total

theorem reports :
    Nat.card (Set.range (report E)) = 2 ^ (Nat.card V - Nat.card (Quot E)) := by
  have h := Nat.card_le_card_of_surjective (Quot.mk E) Quot.mk_surjective
  apply Nat.mul_right_cancel (Nat.pow_pos (n := Nat.card (Quot E)) (by decide : 0 < 2))
  rw [decomposition, ← pow_add, Nat.sub_add_cancel h]

end
end R2D209.Alignment
