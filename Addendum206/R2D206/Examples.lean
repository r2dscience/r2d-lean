import R2D206.Exchange
import R2D206.Disk
import R2D206.Reversal

/-! # Realizations of the hypotheses and a parity obstruction -/
namespace R2D206.Examples
set_option autoImplicit false
noncomputable section

open Complex

/-- The limiting disk admits the required reference exchange. -/
def exchange (z : ℂ) := Disk.step * star z

theorem isometry (z : ℂ) : ‖exchange z‖ = ‖z‖ := by
  simp [exchange, norm_mul, Disk.step_norm]

theorem twice (z : ℂ) : exchange (exchange z) = z := by
  have h : Disk.step * star Disk.step = 1 := by
    rw [Complex.star_def, Complex.mul_conj, Disk.step_normSq, ofReal_one]
  rw [exchange, exchange, star_mul, star_star, mul_left_comm, h, mul_one]

theorem pools (C : Set ℂ) : Exchange.PreservesPools C exchange := by
  intro x _ y _ a b _ _ _
  simp [exchange, mul_add, mul_smul_comm]
  ring

theorem realization :
    let C := {z : ℂ | ‖z‖ ≤ 1}
    IsClosed C ∧ Convex ℝ C ∧
    (∀ z ∈ C, |z.re| ≤ 1 ∧ |z.im| ≤ 1) ∧
    (1:ℂ) ∈ C ∧ (∀ z ∈ C, I*z ∈ C) ∧ (∀ z ∈ C, star z ∈ C) ∧
    exchange 0 = 0 ∧ Exchange.PreservesPools C exchange ∧
    (∀ z ∈ C, exchange z ∈ C) ∧ (∀ z ∈ C, ∃ x ∈ C, exchange x = z) ∧
    exchange ((2+I)/3) = (2+I)/3 ∧ ∃ z ∈ C, exchange z ≠ z := by
  let C := {z : ℂ | ‖z‖ ≤ 1}
  have e : C = Metric.closedBall (0:ℂ) 1 := by
    ext
    exact mem_closedBall_zero_iff.symm
  have hm (z) (hz : z ∈ C) : exchange z ∈ C := (isometry z).le.trans hz
  have h1 : (1 : ℂ) ∈ C := norm_one.le
  have hc : IsClosed C := by rw [e]; exact Metric.isClosed_closedBall
  have hp : Convex ℝ C := by rw [e]; exact convex_closedBall _ _
  refine ⟨hc, hp, ?_,
    h1, ?_, ?_, by simp [exchange], pools C, hm, ?_, ?_, ?_⟩
  · exact fun z hz => ⟨(abs_re_le_norm z).trans hz, (abs_im_le_norm z).trans hz⟩
  · intro z hz
    change ‖I*z‖ ≤ 1
    simpa only [norm_mul, norm_I, one_mul] using (show ‖z‖ ≤ 1 from hz)
  · intro z hz
    exact (norm_star z).le.trans hz
  · exact fun z hz => ⟨exchange z, hm z hz, twice z⟩
  · rw [exchange]
    simp only [Disk.step, star_div₀, star_add, star_ofNat, star_def, conj_I]
    field_simp
    linear_combination -12 * I_sq
  · refine ⟨1,h1,?_⟩
    intro h
    have := congrArg Complex.im h
    norm_num [exchange, Disk.step_im] at this

open Reversal

def parityCount (x : Lattice) : ℤ :=
  (x.1+x.2)^2 + x.1%2 - x.2%2

theorem parity_nonnegative (x : Lattice) : 0 ≤ parityCount x := by
  unfold parityCount
  by_cases h : x.1+x.2 = 0
  · rw [h]
    omega
  · have : 0 < (x.1+x.2)^2 := sq_pos_of_ne_zero h
    omega

theorem parity_failure : parityCount (1,0) = 2 ∧ parityCount (2,0) = 4 := by decide

theorem parity_passes : Passes (fun x => (parityCount x : ℝ)) := by
  have h0 : (parityCount 0 : ℝ) = 0 := by norm_num [parityCount]
  have he : ∀ x, (parityCount (-x) : ℝ) = parityCount x := by
    rintro ⟨r,s⟩
    simp only [parityCount, Prod.fst_neg, Prod.snd_neg, ← neg_add, neg_sq]
    exact_mod_cast (show (r+s)^2 + (-r)%2 - (-s)%2 = (r+s)^2 + r%2 - s%2 by omega)
  refine (decomposition_iff h0 he).mpr
    ⟨fun x => ((x.1:ℝ)+x.2)^2, fun x => ((x.1%2:ℤ):ℝ)-((x.2%2:ℤ):ℝ),
     by simp, ?_, by simp, ?_, ?_⟩
  · rintro ⟨r,s⟩ ⟨p,q⟩
    simp
    ring
  · rintro ⟨r,s⟩ ⟨p,q⟩
    simp only [Prod.fst_add, Prod.snd_add]
    rw [show (r+(p+p))%2 = r%2 by omega, show (s+(q+q))%2 = s%2 by omega]
  · intro x
    unfold parityCount
    push_cast
    ring

end
end R2D206.Examples
