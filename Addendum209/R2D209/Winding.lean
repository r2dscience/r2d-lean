import R2D209.Marks
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.LinearCombination

/-! # The two collapsed turns, the cover equation and continuous transport -/
namespace R2D209.Winding
open R2D209.Marks Real
noncomputable section
set_option autoImplicit false

def residue (p q : ℤ) := (p+q)%2
def Collapsed (p q : ℤ) : Prop := ∃ a b : ℤ, p = a+b ∧ q = -a+b

theorem zero_iff (p q : ℤ) : Collapsed p q ↔ residue p q = 0 := by
  unfold Collapsed residue
  constructor
  · rintro ⟨a,b,h,k⟩
    omega
  · intro h
    exact ⟨(p-q)/2, (p+q)/2, by omega, by omega⟩

theorem same_class (p q u v : ℤ) :
    Collapsed (p-u) (q-v) ↔ residue p q = residue u v := by
  rw [zero_iff]
  unfold residue
  omega

theorem normal_form (p q : ℤ) :
    ∃! r : ℤ, (r = 0 ∨ r = 1) ∧ Collapsed (p-r) q := by
  refine ⟨residue p q,?_,?_⟩
  · simp only [zero_iff]
    unfold residue
    omega
  · intro r h
    rw [zero_iff] at h
    unfold residue at *
    omega

theorem endpoint_relations : Collapsed 1 (-1) ∧ Collapsed 1 1 ∧
    ¬ Collapsed 1 0 ∧ ¬ Collapsed 0 1 ∧ Collapsed 2 0 := by
  simp only [zero_iff,residue]
  decide

theorem parity_agrees (p q : ℤ) : (p-q)%2 = residue p q := by
  unfold residue
  omega

theorem winding (m d : T) : (m+d)-(m-d) = 2 • d := by
  rw [two_nsmul]
  abel

theorem degrees (r l : ℤ) (h : 0 < r) :
    r*l=2 ↔ (r=1 ∧ l=2) ∨ (r=2 ∧ l=1) := by
  constructor
  · intro eq
    have hpos : 0 < l := by
      by_contra! b
      have := mul_nonpos_of_nonneg_of_nonpos h.le b
      omega
    have hr : r ≤ 2 := by nlinarith
    rcases (show r=1 ∨ r=2 by omega) with rfl|rfl <;> omega
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩) <;> decide

theorem unique_refinement {r l : ℤ} (h : 1 < r) (eq : r*l=2) :
    r=2 ∧ l=1 := by
  rcases (degrees r l (by omega)).mp eq with k|k
  · omega
  · exact k

/-- Two continuous halves with one common starting mark agree for all time. -/
theorem lift_unique (u v : ℝ → T) (hu : Continuous u) (hv : Continuous v)
    (h0 : u 0 = v 0) (h : ∀ x, (2:ℕ) • u x = 2 • v x) : u=v := by
  let f : ℝ → ℝ := fun t => (u t-v t).cos
  have hc : Continuous f := Angle.continuous_cos.comp (hu.sub hv)
  have hb : f 0 = 1 := by simp [f,h0,Angle.cos_zero]
  have hside (t : ℝ) (ht : u t = v t + (π:Angle)) : f t = -1 := by
    change (u t - v t).cos = -1
    rw [ht,add_comm,add_sub_cancel_right,Angle.cos_coe_pi]
  funext t
  rcases Angle.two_nsmul_eq_iff.mp (h t) with eq|eq
  · exact eq
  · obtain ⟨z,hz⟩ := intermediate_value_univ t 0 hc
      (show (0:ℝ) ∈ Set.Icc (f t) (f 0) by rw [hside t eq,hb]; constructor <;> norm_num)
    rcases Angle.two_nsmul_eq_iff.mp (h z) with e|e
    · have hone : f z = 1 := by simp [f,e,Angle.cos_zero]
      linarith
    · linarith [hside z e]

theorem transported (u : ℝ → T) (hu : Continuous u)
    (h : ∀ x : ℝ, (2:ℕ) • u x = 2 • u 0 + (x:T)) (t : ℝ) :
    u t = u 0 + ((t/2:ℝ) : T) := by
  have eq := lift_unique u (fun x => u 0 + ((x/2:ℝ):T)) hu
    (continuous_const.add (Angle.continuous_coe.comp (continuous_id.div_const 2)))
    (by simp [Angle.coe_zero]) (by
      intro x
      rw [h,smul_add, Angle.two_nsmul_coe_div_two])
  exact congrFun eq t

theorem one_turn (u : ℝ → T) (hu : Continuous u)
    (h : ∀ x : ℝ, (2:ℕ) • u x = 2 • u 0 + (x:T)) :
    u (2*π) = u 0 + half := by
  rw [transported u hu h (2*π),show 2*π/2=π by ring]
  rfl

theorem two_turns (u : ℝ → T) (hu : Continuous u)
    (h : ∀ x : ℝ, (2:ℕ) • u x = 2 • u 0 + (x:T)) :
    u (4*π) = u 0 := by
  rw [transported u hu h (4*π),show 4*π/2=2*π by ring,Angle.coe_two_pi,add_zero]

theorem no_section : ¬ ∃ f : T → T, Continuous f ∧ ∀ x, (2:ℕ) • f x = x := by
  rintro ⟨f,hf,hs⟩
  have h := one_turn (fun t : ℝ => f (t:T)) (hf.comp Angle.continuous_coe)
    (by intro t; rw [hs,hs,Angle.coe_zero,zero_add])
  simp only [Angle.coe_two_pi,Angle.coe_zero] at h
  exact add_half_ne (f 0) h.symm

end
end R2D209.Winding
