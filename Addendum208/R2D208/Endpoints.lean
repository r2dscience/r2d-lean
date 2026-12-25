import R2D208.Cuts
import Mathlib.Data.Finset.Sigma
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith

/-! # Ordered endpoints and tagged records -/
namespace R2D208.Endpoints
open R2D208.Cuts Finset
open scoped Classical
noncomputable section
set_option autoImplicit false

variable {L : ℕ}

def Admissible (L : ℕ) (a : ℕ → Prop) :=
  ¬ a 0 ∧ a L ∧ ∀ j < L, a j → a (j+1)

theorem unique_cut {a : ℕ → Prop} (ha : Admissible L a) :
    ∃! i : Fin L, ∀ j ≤ L, a j ↔ i.val < j := by
  have he : ∃ k, a k := ⟨L,ha.2.1⟩
  let k := Nat.find he
  have hk : a k := Nat.find_spec he
  have hn : k ≠ 0 := fun e => ha.1 (e ▸ hk)
  have hl : k ≤ L := Nat.find_min' he ha.2.1
  let i : Fin L := ⟨k-1,by omega⟩
  have h : ∀ j ≤ L, a j ↔ i.val < j := by
    intro j hj
    change a j ↔ k-1 < j
    constructor
    · intro h
      have : k ≤ j := Nat.find_min' he h
      omega
    · intro h
      have hkj : k ≤ j := by omega
      clear h
      induction j, hkj using Nat.le_induction with
      | base => exact hk
      | succ n _ ih => exact ha.2.2 n (by omega) (ih (by omega))
  refine ⟨i,h,?_⟩
  intro b hb
  have hb1 := (h b.val b.isLt.le).symm.trans (hb b.val b.isLt.le)
  have hb2 := (h i.val i.isLt.le).symm.trans (hb i.val i.isLt.le)
  apply Fin.ext
  omega

theorem at_cut (i : Fin L) : Admissible L (fun j => i.val < j) :=
  ⟨by simp,i.isLt,fun _ _ e => Nat.lt_succ_of_lt e⟩

variable {X : Fin L → Type*}

def U (Ω : Finset (Tuple X)) (j : ℕ) : ℝ :=
  ∑ i : Fin L, if i.val < j then step Ω i else 0

theorem inner (Ω : Finset (Tuple X)) : U Ω 0 = 0 := by simp [U]

theorem outer [NeZero L] {Ω : Finset (Tuple X)} (h : Ω.Nonempty) : U Ω L = 1 := by
  simpa [U,Fin.isLt] using normalized h

theorem increment (Ω : Finset (Tuple X)) (k : Fin L) :
    U Ω (k.val+1) - U Ω k.val = step Ω k := by
  rw [U,U,← sum_sub_distrib,sum_eq_single k]
  · simp
  · intro i _ h
    have he : i.val ≠ k.val := fun e => h (Fin.ext e)
    simp only [show i.val < k.val+1 ↔ i.val < k.val by omega, sub_self]
  · simp

theorem common_product {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (k : Fin L) :
    K Ω k * (U Ω (k.val+1) - U Ω k.val) = Ω.card / Z Ω := by
  rw [increment,conserved h]

def records (Ω : Finset (Tuple X)) (b d j : ℕ) :=
  univ.sigma fun i : Fin L =>
    (Ω.image (rest i)) ×ˢ range (if i.val < j then d else b)

theorem record_count (Ω : Finset (Tuple X)) (b d j : ℕ) :
    (records Ω b d j).card = ∑ i : Fin L, W Ω i * (if i.val < j then d else b) := by
  simp only [records,card_sigma,card_product,card_range,W]
  apply sum_congr rfl
  intro i _
  congr 3
  apply Subsingleton.elim

theorem tick_mix [NeZero L] {Ω : Finset (Tuple X)} (h : Ω.Nonempty) (b d j : ℕ) :
    ((records Ω b d j).card:ℝ)/Z Ω = (1-U Ω j)*b + U Ω j*d := by
  rw [record_count,sub_mul,one_mul,sub_add,← mul_sub]
  push_cast
  conv_rhs => lhs; rw [← one_mul (b:ℝ),← normalized h]
  rw [U,sum_mul,sum_mul,← sum_sub_distrib,div_eq_mul_inv,sum_mul]
  apply sum_congr rfl
  intro i _
  by_cases e : i.val < j <;> simp only [e,if_true,if_false,step] <;> ring

end
end R2D208.Endpoints
