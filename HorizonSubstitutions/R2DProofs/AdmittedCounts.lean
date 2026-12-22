import R2DProofs.ThreeLevels

/-!
# Deriving the admissible enclosing counts from the joint comparison

The numbers of enclosing completions are outputs here. There is no
assumption of equal group lengths until the explicit construction.
The result permits unequal lengths with the same total and group count.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.AdmittedCounts
open OuterComparison PairIntervals ThreeLevels

variable {n L E : ℕ} {u s : ℝ}

/-- With L middle and L n subordinate closures, E enclosing
completions and a common reference u, the end-to-end comparison n²
requires exactly this interval. -/
theorem required_interval (hn : 0 < n) (_hL : 0 < L) (hE : 0 < E)
    (_hu : 0 < u) (hs : 0 < s) :
    span u s (n:ℝ)⁻¹ ((E:ℝ)/L) = (n:ℝ)^2 ↔ s = u * L / (n * (E:ℝ)) := by
  unfold span
  field_simp
  simp only [mul_assoc, mul_comm, mul_left_comm, eq_comm]
  rw [show u*((n:ℝ)*L) = u*L*(n:ℝ) by ring,
    show s*((E:ℝ)*(n:ℝ)^2) = s*((n:ℝ)*E)*n by ring,
    mul_left_inj' (show (n:ℝ) ≠ 0 by positivity)]

/-- Apply the chosen calibration of the subordinate pattern. -/
theorem count_iff (hn : 0 < n) (hL : 0 < L) (hE : 0 < E)
    (hu : 0 < u) (q : Bool) :
    span u (interval u q) (innerRatio n) ((E:ℝ)/L) = (n:ℝ)^2 ↔
    L = gap q * n * E := by
  have gp := gap_pos q
  have hs : 0 < interval u q := by unfold interval; positivity
  rw [inner_eq hn,required_interval hn hL hE hu hs,interval]
  constructor
  · intro e
    have eq : (L:ℝ) = (gap q : ℝ)*n*E := by
      apply mul_left_cancel₀ (hu.ne')
      linear_combination (div_eq_iff (show (n:ℝ)*E ≠ 0 by positivity)).mp e.symm
    exact_mod_cast eq
  · rintro rfl
    simp only [Nat.cast_mul]
    field_simp
    ring

def allowed (u : ℝ) (n L : ℕ) (q : Bool) : Prop :=
  ∃ E : ℕ, 0 < E ∧ span u (interval u q) (innerRatio n) ((E:ℝ)/L) = (n:ℝ)^2

theorem allowed_iff (hn : 0 < n) (hL : 0 < L) (hu : 0 < u) (q : Bool) :
    allowed u n L q ↔ gap q * n ∣ L := by
  constructor
  · rintro ⟨e,he,h⟩
    exact ⟨e,(count_iff hn hL he hu q).mp h⟩
  · rintro ⟨e,eq⟩
    have he : 0 < e := Nat.pos_of_ne_zero (fun h => by simp [h] at eq; omega)
    exact ⟨e,he,(count_iff hn hL he hu q).mpr eq⟩

theorem both (hn : 0 < n) (hL : 0 < L) (hu : 0 < u) :
    allowed u n L false ∧ allowed u n L true ↔ 12*n ∣ L := by
  rw [allowed_iff hn hL hu,allowed_iff hn hL hu,gap_false,gap_true]
  constructor
  · rintro ⟨⟨i,ei⟩,⟨j,ej⟩⟩
    have e : 3*i = 4*j := by
      apply Nat.eq_of_mul_eq_mul_left hn
      calc
        n * (3*i) = 3*n*i := by ring
        _ = 4*n*j := ei.symm.trans ej
        _ = n * (4*j) := by ring
    have d : 4 ∣ i := by omega
    obtain ⟨k,rfl⟩ := d
    exact ⟨k,ei.trans (by ring)⟩
  · rintro ⟨k,rfl⟩
    exact ⟨⟨4*k,by ring⟩,⟨3*k,by ring⟩⟩

theorem least (hn : 0 < n) (hL : 0 < L) (hu : 0 < u)
    (a : allowed u n L false) (b : allowed u n L true) : 12*n ≤ L :=
  Nat.le_of_dvd hL ((both hn hL hu).mp ⟨a,b⟩)

theorem selected (hn : 0 < n) (hE : 0 < E) (hu : 0 < u) (q : Bool) :
    span u (interval u q) (innerRatio n) ((E:ℝ)/middle n) = (n:ℝ)^2 ↔
      E = outer n q := by
  have hm : 0 < middle n := by unfold middle; positivity
  rw [count_iff hn hm hE hu q]
  have hp : 0 < gap q*n := Nat.mul_pos (by cases q <;> simp [gap_false,gap_true]) hn
  rw [← (cover n q).2.2.1,mul_comm (outer n q),mul_right_inj' hp.ne',eq_comm]

end R2D.Proofs.AdmittedCounts
