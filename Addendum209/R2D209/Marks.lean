import Mathlib.Analysis.SpecialFunctions.Trigonometric.Angle
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! # Primitive, ordinary and circular reports in radians -/
namespace R2D209.Marks
noncomputable section
open Real
set_option autoImplicit false

abbrev T := Real.Angle
abbrev Pair := T × T
def half : T := (π : ℝ)
def quarter : T := (π/2 : ℝ)
def rev (p : Pair) : Pair := (p.1 + half, p.2 + half)
def read (p : Pair) : Pair := (p.1 + p.2, p.1 - p.2)
def report (p : Pair) : Pair := (2 • p.1, 2 • p.2)
def first (t : T) (p : Pair) : Pair := (p.1 + t, p.2 + t)
def second (t : T) (p : Pair) : Pair := (p.1 + t, p.2 - t)

theorem half_ne : half ≠ 0 := Angle.pi_ne_zero
theorem twice : half + half = 0 := Angle.coe_pi_add_coe_pi

theorem root (a : T) : ∃ b : T, b + b = a := by
  refine ⟨((a.toReal/2:ℝ) : T), ?_⟩
  rw [← two_nsmul,Angle.two_nsmul_coe_div_two, Angle.coe_toReal]

theorem add_half_ne (t : T) : t + half ≠ t := by
  exact fun h => half_ne (add_left_cancel (h.trans (add_zero t).symm))

theorem rev_twice (p : Pair) : rev (rev p) = p := by
  simp only [rev, add_assoc, twice, add_zero]
theorem rev_ne (p : Pair) : rev p ≠ p :=
  fun h => add_half_ne p.1 (congrArg Prod.fst h)

theorem read_twice (p : Pair) : read (read p) = report p := by
  apply Prod.ext <;> simp only [read, report, two_nsmul] <;> abel

theorem read_rev (p : Pair) : read (rev p) = read p := by
  apply Prod.ext
  · change p.1 + half + (p.2 + half) = p.1 + p.2
    rw [add_add_add_comm, twice, add_zero]
  · exact add_sub_add_right_eq_sub _ _ _

theorem onto (p : Pair) : ∃ q, read q = p := by
  obtain ⟨t,h⟩ := root (p.1+p.2)
  refine ⟨(t,p.1-t), Prod.ext ?_ ?_⟩
  · change t + (p.1 - t) = p.1
    abel
  · change t - (p.1 - t) = p.2
    rw [show t - (p.1 - t) = t+t-p.1 by abel, h]
    abel

theorem same {a b : Pair} : read b = read a ↔ b = a ∨ b = rev a := by
  constructor
  · intro h
    have h₁ : b.1 + b.2 = a.1 + a.2 := congrArg Prod.fst h
    have h₂ : report b = report a := by rw [← read_twice, ← read_twice, h]
    have h₃ : 2 • b.1 = 2 • a.1 := congrArg Prod.fst h₂
    rcases Angle.two_nsmul_eq_iff.mp h₃ with ha | ha
    · rw [ha] at h₁
      exact Or.inl (Prod.ext ha (add_left_cancel h₁))
    · change b.1 = a.1 + half at ha
      rw [ha, add_assoc] at h₁
      have hb := add_left_cancel h₁
      right
      refine Prod.ext ha ?_
      change b.2 = a.2 + half
      rw [← hb, add_comm half, add_assoc, twice, add_zero]
  · rintro (rfl|rfl)
    · rfl
    · exact read_rev _

theorem report_iff {a b : Pair} :
    report b = report a ↔ read b = read a ∨ read b = rev (read a) := by
  rw [← read_twice, ← read_twice, same]

theorem two_records (p : Pair) :
    ∃ q, ∀ b, read b = p ↔ b = q ∨ b = rev q := by
  obtain ⟨q,rfl⟩ := onto p
  exact ⟨q, fun _ => same⟩

theorem shift_first (u v t : T) : read (u+t,v) = first t (read (u,v)) := by
  apply Prod.ext <;> simp only [read,first] <;> abel

theorem shift_second (u v t : T) : read (u,v+t) = second t (read (u,v)) := by
  apply Prod.ext <;> simp only [read,second] <;> abel

theorem commute (s t : T) (p : Pair) : first s (second t p) = second t (first s p) := by
  apply Prod.ext <;> simp only [first,second] <;> abel

theorem collision (s t : T) (p : Pair) :
    first s p = second t p ↔ s = t ∧ (s = 0 ∨ s = half) := by
  simp only [first,second,Prod.mk.injEq,sub_eq_add_neg,add_right_inj]
  constructor
  · rintro ⟨rfl,h⟩
    exact ⟨rfl, Angle.two_nsmul_eq_zero_iff.mp (by rw [two_nsmul]; exact eq_neg_iff_add_eq_zero.mp h)⟩
  · rintro ⟨rfl,h⟩
    have h' := (Angle.two_nsmul_eq_zero_iff (θ:=s)).mpr h
    rw [two_nsmul] at h'
    exact ⟨rfl,eq_neg_iff_add_eq_zero.mpr h'⟩

theorem no_projection (p : Pair) :
    ¬ ∃ g : Pair → Pair, (∀ t, g (first t p) = first t p) ∧
      (∀ t, g (second t p) = p) := by
  rintro ⟨g,h,k⟩
  have eq := (collision half half p).mpr ⟨rfl, Or.inr rfl⟩
  exact rev_ne p ((h half).symm.trans ((congrArg g eq).trans (k half)))

def Descends (f : T → T) : Prop :=
  ∀ a b : Pair, read b = read a → read (f b.1,b.2) = read (f a.1,a.2)

theorem update_iff (f : T → T) :
    Descends f ↔ ∀ u, f (u + half) = f u + half := by
  constructor
  · intro hf u
    have h := same.mp (hf (u,0) (rev (u,0)) (read_rev _))
    rcases h with h|h
    · exact (add_half_ne 0 (congrArg Prod.snd h)).elim
    · exact congrArg Prod.fst h
  · intro h a b hab
    rcases same.mp hab with rfl|rfl
    · rfl
    · exact same.mpr (Or.inr (Prod.ext (h _) rfl))

theorem shift_descends (t : T) : Descends (fun u => u+t) := by
  rw [update_iff]
  intro u
  abel

theorem reset_fails (t : T) : ¬ Descends (fun _ => t) :=
  fun h => add_half_ne t (((update_iff _).mp h 0).symm)

end
end R2D209.Marks
