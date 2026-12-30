import R2D.Pairs
import R2D.Dimension

/-! Restriction of an arbitrary representation of the signed permutation
    group to all independent exchanges. -/
namespace R2D.Minimum
open R2D.Dimension R2D.Pairs
universe u v
variable {V : Type u} {K : Type v} {m : Nat}

def exchange (a : Bits m) : Signed (Fin m) :=
  ⟨id, a, fun _ _ h => h, fun y => ⟨y,rfl⟩⟩

theorem exchange_injective {a b : Bits m} (h : exchange a = exchange b) : a = b :=
  congrArg Signed.flip h

theorem exchange_twice (a : Bits m) :
    comp (exchange a) (exchange a) = unit (Fin m) := by
  apply act_injective
  funext x
  simp [act,comp,exchange,unit]

theorem exchange_commute (a b : Bits m) :
    comp (exchange a) (exchange b) = comp (exchange b) (exchange a) := by
  apply act_injective
  funext x
  simp only [act,comp,exchange,id]
  rw [Bool.xor_comm (a x.1) (b x.1)]

/-- Every faithful linear action of all permissions includes the commuting
    family required by the dimension argument. -/
theorem full_group_lower_bound {d : Nat} (S : Space V K)
    (op : Signed (Fin m) → V → V)
    (lin : ∀ g, Linear S (op g))
    (faith : ∀ g h, (∀ x, op g x = op h x) → g = h)
    (mul : ∀ g h x, op (comp g h) x = op g (op h x))
    (idlaw : ∀ x, op (unit (Fin m)) x = x)
    (dim : DimensionAtMost S d) : m ≤ d := by
  have T : Flips S m :=
    { op := fun i => op (exchange i)
      lin := fun i => lin _
      twice := by intro i x; rw [← mul,exchange_twice,idlaw]
      comm := by intro i j x; rw [← mul,← mul,exchange_commute]
      faithful := fun i j eq => exchange_injective (faith _ _ eq) }
  exact T.dimension_lower_bound dim

end R2D.Minimum
