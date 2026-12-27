import R2D218.Joint

/-!
# Three calibrated readings of the same four weights

Take (b,d) with b/d = β. Clear the nonzero common factors in the three
rates first. The second coordinate is d times the eccentricity rate
divided by K. The third is the terrestrial angular acceleration divided
by H. None of these calibrations follows from counting.
-/

namespace R2D218.Rates

open R2D218.Joint

def readings (b d : Int) (s : Int × Int × Int) : Int × Int × Int :=
  let (x,y,z) := s
  (x+y, b*(x+y)-d*x, z)

theorem injective_readings (b d : Int) (hd : d ≠ 0) (s t : Int × Int × Int) :
    readings b d s = readings b d t ↔ s = t := by
  obtain ⟨x,y,z⟩ := s
  obtain ⟨x',y',z'⟩ := t
  constructor
  · intro h
    simp only [readings, Prod.mk.injEq] at h
    obtain ⟨ha,he,hz⟩ := h
    rw [ha] at he
    have hdx : d*x = d*x' := by omega
    have hx := Int.eq_of_mul_eq_mul_left hd hdx
    simp only [Prod.mk.injEq]
    omega
  · intro h
    rw [h]

theorem readings_iff_shift (b d : Int) (hd : d ≠ 0) (u v w z u' v' w' z' : Int) :
    readings b d (fourTotals u v w z) = readings b d (fourTotals u' v' w' z') ↔
      ∃ k : Int, u' = u+k ∧ v' = v-k ∧ w' = w-k ∧ z' = z+k := by
  rw [injective_readings b d hd, fourTotals_eq_iff]

/-- The example uses 1/3000 mm/yr as one weight unit. -/
theorem two_records :
    fourTotals 46950 2230 7470 283 = (113866, 2513, -106113) ∧
    fourTotals 48450 730 5970 1783 = (113866, 2513, -106113) ∧
    Nonnegative 48450 730 5970 1783 := by
  unfold Nonnegative
  decide

theorem both_calibrations (b d : Int) :
    readings b d (fourTotals 46950 2230 7470 283) =
    readings b d (fourTotals 48450 730 5970 1783) := by
  rw [two_records.1,two_records.2.1]

/-- Compare a four-term scale rate in cleared units. -/
theorem scale_total (u v w z : Int) :
    (fourTotals u v w z).1 + (fourTotals u v w z).2.1 =
      2*u + 3*v + 2*w + 3*z := by
  simp only [fourTotals]
  omega

end R2D218.Rates
