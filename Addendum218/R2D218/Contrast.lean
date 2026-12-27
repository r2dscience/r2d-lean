import Std

/-!
# Which additional reading distinguishes the pairing?

A diagonal exchange changes (u,v,w,z) by (k,−k,−k,k).
The coefficients and weights below are signed integers. Application to
rational data can clear common denominators first. The proposed dissipation
coefficients require a physical calibration independent of these identities.
-/

namespace R2D218.Contrast

def W (a b c d u v w z : Int) : Int :=
  a*u + b*v + c*w + d*z

def contrast (a b c d : Int) : Int := a-b-c+d

/-- Only the alternating contrast contributes to the change in W. -/
theorem exchange_change (a b c d u v w z k : Int) :
    W a b c d (u+k) (v-k) (w-k) (z+k) - W a b c d u v w z =
      k * contrast a b c d := by
  unfold W contrast
  rw [Int.mul_comm k]
  simp only [Int.mul_add, Int.mul_sub, Int.sub_mul, Int.add_mul]
  omega

theorem unchanged_iff (a b c d u v w z k : Int) :
    W a b c d (u+k) (v-k) (w-k) (z+k) = W a b c d u v w z ↔
      k = 0 ∨ contrast a b c d = 0 := by
  rw [← Int.mul_eq_zero, ← exchange_change a b c d u v w z k]
  omega

/-- Necessity uses the availability of the shift 1 in the unrestricted
integer family. A nonnegative family can sometimes contain just one table. -/
theorem identifies_iff (a b c d u v w z : Int) :
    (∀ k : Int, W a b c d (u+k) (v-k) (w-k) (z+k) = W a b c d u v w z →
      k = 0) ↔ contrast a b c d ≠ 0 := by
  constructor
  · intro h hc
    have h1 := h 1 ((unchanged_iff _ _ _ _ _ _ _ _ _).mpr (.inr hc))
    omega
  · intro hc k he
    exact ((unchanged_iff _ _ _ _ _ _ _ _ _).mp he).resolve_right hc

/-- The two row contrasts have opposite signs. -/
theorem dissipation_contrasts (f g : Int) :
    contrast (2*f-2*g) (2*f-3*g) (f-2*g) (f-3*g) = 0 ∧
    (2*f-2*g) - (2*f-3*g) = g ∧ (f-3*g) - (f-2*g) = -g := by
  unfold contrast
  omega

theorem total_invariant (f g u v w z k : Int) :
    W (2*f-2*g) (2*f-3*g) (f-2*g) (f-3*g) (u+k) (v-k) (w-k) (z+k) =
    W (2*f-2*g) (2*f-3*g) (f-2*g) (f-3*g) u v w z := by
  exact (unchanged_iff _ _ _ _ _ _ _ _ _).mpr (.inr (dissipation_contrasts f g).1)

def semi (f g u v : Int) : Int := (2*f-2*g)*u + (2*f-3*g)*v
def di (f g w z : Int) : Int := (f-2*g)*w + (f-3*g)*z

theorem semidiurnal_change (f g u v k : Int) :
    semi f g (u+k) (v-k) - semi f g u v = g*k := by
  unfold semi
  conv => rhs; rw [← (dissipation_contrasts f g).2.1, Int.sub_mul]
  rw [Int.mul_add, Int.mul_sub]
  omega

theorem diurnal_change (f g w z k : Int) :
    di f g (w-k) (z+k) - di f g w z = -(g*k) := by
  unfold di
  conv => rhs; rw [← Int.neg_mul, ← (dissipation_contrasts f g).2.2, Int.sub_mul]
  rw [Int.mul_sub, Int.mul_add]
  omega

/-- For nonzero g either subtotal alone distinguishes any two shifts. -/
theorem either_subtotal_identifies (f g u v w z k j : Int) (hg : g ≠ 0)
    (h : semi f g (u+k) (v-k) = semi f g (u+j) (v-j) ∨
         di f g (w-k) (z+k) = di f g (w-j) (z+j)) :
    k = j := by
  have hp : g * (k-j) = 0 := by
    rw [Int.mul_sub]
    rcases h with hs | hd
    · have hk := semidiurnal_change f g u v k
      have hj := semidiurnal_change f g u v j
      omega
    · have hk := diurnal_change f g w z k
      have hj := diurnal_change f g w z j
      omega
  have hz := (Int.mul_eq_zero.mp hp).resolve_left hg
  omega

end R2D218.Contrast
