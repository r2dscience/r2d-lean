import Std

/-! Addendum 165 §165.8. Force, velocity and power may have different types.
The empirical calibration and the mechanical balance are inputs. -/
namespace R2D.Addendum261.Hill

variable {Force Speed Power : Type} [Add Force]

/-- Distribute the active load and the heat coefficient over the same speed. -/
theorem power_split [Add Power] (p : Force → Speed → Power)
    (addF : ∀ x y v, p (x + y) v = p x v + p y v)
    (F a : Force) (V : Speed) :
    p (F + a) V = p F V + p a V := addF F a V

/-- Let gap = F₀ − F, expressed without subtraction. Adding the common term
(F+a)b and cancelling it in the reverse direction give Hill's two forms. -/
theorem hill_form [Add Speed] [Add Power] (p : Force → Speed → Power)
    (addF : ∀ x y v, p (x + y) v = p x v + p y v)
    (addV : ∀ x u v, p x (u + v) = p x u + p x v)
    (cancel : ∀ x y z : Power, x + z = y + z → x = y)
    (assocF : ∀ x y z : Force, (x + y) + z = x + (y + z))
    (F₀ F gap a : Force) (V b : Speed) (h : F₀ = gap + F) :
    p gap b = p (F + a) V ↔ p (F + a) (V + b) = p (F₀ + a) b := by
  rw [addV, h, assocF gap F a, addF gap (F + a) b]
  exact ⟨fun e => congrArg (· + p (F + a) b) e.symm, fun e => (cancel _ _ _ e).symm⟩

/-- Identify b with the calibrated local speed d r. This is a substitution,
not a consequence of the number of structural classes. -/
theorem use_calibration {Distance Rate : Type}
    (p : Force → Speed → Power) (scale : Distance → Rate → Speed)
    (F gap a : Force) (d : Distance) (r : Rate) (V b : Speed) (hb : b = scale d r) :
    p gap (scale d r) = p (F + a) V ↔ p gap b = p (F + a) V := by
  rw [hb]

/-- At zero force gap the balance gives zero enclosing shortening whenever
the combined load has a nonzero response to every nonzero velocity.
No restriction on the local speed b is needed. -/
theorem isometric [Zero Force] [Zero Speed] [Zero Power]
    (p : Force → Speed → Power)
    (zeroF : ∀ v, p 0 v = 0) (zeroV : ∀ x, p x 0 = 0)
    (F a : Force) (V b : Speed) (responsive : ∀ v, p (F + a) v = 0 → v = 0) :
    (p 0 b = p (F + a) V ↔ V = 0) ∧
    (p 0 b = p (F + a) V → p F V = 0 ∧ p a V = 0) := by
  have hv : p 0 b = p (F + a) V ↔ V = 0 := by
    constructor
    · exact fun e => responsive V (e.symm.trans (zeroF b))
    · intro e
      rw [e, zeroF, zeroV]
  refine ⟨hv, fun e => ?_⟩
  rw [hv.mp e, zeroV, zeroV]
  exact ⟨rfl,rfl⟩

/-- An explicit arithmetic instance of the dimensionally typed calculation.
The units are fixed, and all readings here are nonnegative integer multiples. -/
theorem hill_nat (F₀ F gap a V b : Nat) (h : F₀ = gap + F) :
    gap * b = (F + a) * V ↔ (F + a) * (V + b) = (F₀ + a) * b :=
  hill_form Nat.mul Nat.add_mul Nat.mul_add (fun _ _ _ e => Nat.add_right_cancel e)
    Nat.add_assoc F₀ F gap a V b h

end R2D.Addendum261.Hill
