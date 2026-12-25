import Mathlib.Data.Nat.Choose.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-!
# Exact native shells

The receiver distinguishes a signed triple only once. Multiplicities determine
its admission by integer comparisons. The end bin above the last threshold
is excluded from the bands considered here.
-/

namespace R2D208.Binomial
open Finset
set_option autoImplicit false

abbrev Triple := ℤ × ℤ × ℤ

def B (m k : ℕ) := (2*m).choose (m+k)

theorem signed_choose (m : ℕ) (k : ℤ) (hk : k.natAbs ≤ m) :
    (2*m).choose ((m:ℤ)+k).toNat = B m k.natAbs := by
  unfold B
  by_cases h : 0 ≤ k
  · rw [show ((m:ℤ)+k).toNat = m+k.natAbs by omega]
  · exact Nat.choose_symm_of_eq_add (by omega)

theorem B_pos {m k : ℕ} (h : k ≤ m) : 0 < B m k :=
  Nat.choose_pos (by omega)

theorem B_step (m k : ℕ) :
    B m (k+1) * (m+k+1) = B m k * (m-k) := by
  unfold B
  rw [← Nat.add_assoc,Nat.choose_succ_right_eq]
  rw [show 2*m-(m+k) = m-k by omega]

theorem B_lt {m k : ℕ} (h : k ≤ m) : B m (k+1) < B m k := by
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (m+k+1))
  rw [B_step]
  exact Nat.mul_lt_mul_of_pos_left (by omega) (B_pos h)

theorem B_antitone (m : ℕ) : Antitone (B m) := by
  apply antitone_nat_of_succ_le
  intro k
  by_cases h : k ≤ m
  · exact (B_lt h).le
  · rw [B, Nat.choose_eq_zero_of_lt (by omega)]
    exact Nat.zero_le _

noncomputable def q (m k : ℕ) : ℝ := Real.log ((B m 0 : ℝ) / B m k)

noncomputable def Q (m : ℕ) (t : Triple) : ℝ :=
  q m t.1.natAbs + q m t.2.1.natAbs + q m t.2.2.natAbs

theorem B_real {m k : ℕ} (h : k ≤ m) : 0 < (B m k:ℝ) := by exact_mod_cast B_pos h

theorem q_eq {m k : ℕ} (h : k ≤ m) :
    q m k = Real.log (B m 0) - Real.log (B m k) :=
  Real.log_div (B_real (Nat.zero_le m)).ne' (B_real h).ne'

theorem zero (m : ℕ) : q m 0 = 0 := by rw [q_eq (Nat.zero_le m), sub_self]

theorem q_nonneg {m k : ℕ} (h : k ≤ m) : 0 ≤ q m k := by
  rw [q_eq h,sub_nonneg,Real.log_le_log_iff (B_real h) (B_real (Nat.zero_le m))]
  exact_mod_cast B_antitone m (Nat.zero_le k)

theorem q_mono {m i j : ℕ} (h : i ≤ j) (hj : j ≤ m) : q m i ≤ q m j := by
  rw [q_eq (h.trans hj), q_eq hj, sub_le_sub_iff_left,
    Real.log_le_log_iff (B_real hj) (B_real (h.trans hj))]
  exact_mod_cast B_antitone m h

theorem q_strict {m i j : ℕ} (h : i < j) (hj : j ≤ m) : q m i < q m j := by
  rw [q_eq (h.le.trans hj),q_eq hj,sub_lt_sub_iff_left,
    Real.log_lt_log_iff (B_real hj) (B_real (h.le.trans hj))]
  exact_mod_cast lt_of_le_of_lt (B_antitone m (Nat.succ_le_of_lt h)) (B_lt (h.le.trans hj))

theorem log_increment {m k : ℕ} (h : k < m) :
    q m (k+1) - q m k = Real.log ((m+k+1:ℝ)/(m-k:ℝ)) := by
  have hd : 0 < (m:ℝ) - k := sub_pos.mpr (by exact_mod_cast h)
  have hstep := congrArg Nat.cast (α := ℕ) (β := ℝ) (B_step m k)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_sub h.le] at hstep
  push_cast at hstep
  have hr : (B m k:ℝ)/B m (k+1) = (m+k+1:ℝ)/(m-k:ℝ) := by
    rw [div_eq_div_iff (B_real h).ne' hd.ne',mul_comm _ (B m (k+1):ℝ)]
    exact hstep.symm
  rw [q_eq h, q_eq h.le, ← hr, Real.log_div (B_real h.le).ne' (B_real h).ne']
  ring

def axis (m : ℕ) : Finset ℤ := Icc (-(m:ℤ)) m

def box (m : ℕ) := axis m ×ˢ (axis m ×ˢ axis m)

def weight (m : ℕ) (t : Triple) :=
  B m t.1.natAbs * B m t.2.1.natAbs * B m t.2.2.natAbs

def threshold (m j : ℕ) := (B m 0)^2 * B m j

def below (m j : ℕ) : Finset Triple :=
  (box m).filter (fun t => threshold m j < weight m t)

def shell (m j : ℕ) := below m (j+1) \ below m j

def F (m j : ℕ) := (below m j).card
def K (m j : ℕ) := (shell m j).card

theorem mem_axis {k : ℤ} {m : ℕ} : k ∈ axis m ↔ k.natAbs ≤ m := by
  rw [axis,mem_Icc]; omega

theorem mem_box {t : Triple} {m : ℕ} :
    t ∈ box m ↔ t.1.natAbs ≤ m ∧ t.2.1.natAbs ≤ m ∧ t.2.2.natAbs ≤ m := by
  simp only [box,mem_product,mem_axis]

theorem mem_below {m j : ℕ} {t : Triple} :
    t ∈ below m j ↔ t ∈ box m ∧ threshold m j < weight m t := mem_filter

theorem mem_shell {m j : ℕ} {t : Triple} :
    t ∈ shell m j ↔ t ∈ box m ∧ threshold m (j+1) < weight m t ∧
      weight m t ≤ threshold m j := by
  rw [shell,mem_sdiff,mem_below,mem_below]
  simp only [not_and,not_lt]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2 h.1.1⟩,fun h => ⟨⟨h.1,h.2.1⟩,fun _ => h.2.2⟩⟩

theorem deficit_test {m j : ℕ} {t : Triple} (hj : j ≤ m) (ht : t ∈ box m) :
    threshold m j < weight m t ↔ Q m t < q m j := by
  obtain ⟨h₁,h₂,h₃⟩ := mem_box.mp ht
  have h₀ := B_real (Nat.zero_le m)
  have ha := B_real h₁
  have hb := B_real h₂
  have hc := B_real h₃
  have hd := B_real hj
  rw [threshold,weight,← Nat.cast_lt (α := ℝ)]
  push_cast
  rw [← Real.log_lt_log_iff (by positivity) (by positivity),
    Real.log_mul (by positivity) hd.ne', Real.log_pow, Real.log_mul (by positivity) hc.ne',
    Real.log_mul ha.ne' hb.ne', Q, q_eq h₁, q_eq h₂, q_eq h₃, q_eq hj]
  push_cast
  constructor <;> intro h <;> linarith

theorem below_iff {m j : ℕ} {t : Triple} (hj : j ≤ m) :
    t ∈ below m j ↔ t ∈ box m ∧ Q m t < q m j := by
  rw [mem_below]
  exact and_congr_right (fun ht => deficit_test hj ht)

theorem shell_iff {m j : ℕ} {t : Triple} (hj : j < m) :
    t ∈ shell m j ↔ t ∈ box m ∧ q m j ≤ Q m t ∧ Q m t < q m (j+1) := by
  rw [shell,mem_sdiff,below_iff hj,below_iff hj.le]
  simp only [not_and,not_lt]
  exact ⟨fun h => ⟨h.1.1,h.2 h.1.1,h.1.2⟩, fun h => ⟨⟨h.1,h.2.2⟩, fun _ => h.2.1⟩⟩

theorem representative {m j : ℕ} (hj : j < m) :
    ((j:ℤ),0,0) ∈ shell m j := by
  rw [shell_iff hj, mem_box, Q]
  simp only [Int.natAbs_natCast, Int.natAbs_zero,zero,add_zero]
  exact ⟨⟨hj.le,Nat.zero_le _,Nat.zero_le _⟩,le_rfl,q_strict (Nat.lt_succ_self j) hj⟩

theorem K_pos {m j : ℕ} (hj : j < m) : 0 < K m j :=
  card_pos.mpr ⟨_,representative hj⟩

theorem below_mono (m : ℕ) : Monotone (below m) := by
  intro i j hij t ht
  rw [mem_below] at ht ⊢
  exact ⟨ht.1,lt_of_le_of_lt (Nat.mul_le_mul_left _ (B_antitone m hij)) ht.2⟩

theorem shell_diff (m j : ℕ) : (K m j : ℝ) = (F m (j+1) : ℝ) - F m j := by
  have h := below_mono m (Nat.le_succ j)
  rw [K,shell,card_sdiff h,Nat.cast_sub (card_le_card h)]
  rfl

theorem band_diff (m L U : ℕ) (h : L ≤ U) :
    (∑ j ∈ Ico L U, (K m j : ℝ)) = (F m U : ℝ) - F m L := by
  simp_rw [shell_diff]
  exact sum_Ico_sub (fun j => (F m j:ℝ)) h

theorem band_card (m L U : ℕ) (h : L ≤ U) :
    ∑ j ∈ Ico L U, K m j = (below m U \ below m L).card := by
  have hh : (∑ j ∈ Ico L U, (K m j : ℝ)) =
      ((below m U \ below m L).card:ℝ) := by
    rw [band_diff m L U h,card_sdiff (below_mono m h),
      Nat.cast_sub (card_le_card (below_mono m h))]
    rfl
  exact_mod_cast hh

theorem support_count {m L U : ℕ} (hu : U ≤ m) :
    ((Ico L U).filter (fun j => 0 < K m j)).card = U-L := by
  rw [filter_true_of_mem (fun j hj => K_pos (lt_of_lt_of_le (mem_Ico.mp hj).2 hu)),
    Nat.card_Ico]

theorem disjoint_shells {m i j : ℕ} (h : i < j) : Disjoint (shell m i) (shell m j) := by
  apply disjoint_left.mpr
  intro t hi hj
  exact (mem_sdiff.mp hj).2 ((below_mono m h) (mem_sdiff.mp hi).1)

theorem inside {m j : ℕ} {t : Triple} (hj : j ≤ m) (ht : t ∈ below m j) :
    t.1.natAbs < j ∧ t.2.1.natAbs < j ∧ t.2.2.natAbs < j := by
  obtain ⟨hbox,h⟩ := (below_iff hj).mp ht
  obtain ⟨hx,hy,hz⟩ := mem_box.mp hbox
  unfold Q at h
  have a := q_nonneg hx
  have b := q_nonneg hy
  have c := q_nonneg hz
  refine ⟨?_,?_,?_⟩
  · by_contra! hg
    linarith [q_mono hg hx]
  · by_contra! hg
    linarith [q_mono hg hy]
  · by_contra! hg
    linarith [q_mono hg hz]

def reverse (t : Triple) : Triple := (-t.1,-t.2.1,-t.2.2)

theorem reverse_twice (t : Triple) : reverse (reverse t) = t := by simp [reverse]

theorem reverse_mem {m j : ℕ} {t : Triple} :
    reverse t ∈ shell m j ↔ t ∈ shell m j := by
  simp only [mem_shell,mem_box,weight,reverse,Int.natAbs_neg]

theorem reverse_free {m j : ℕ} (hj : 0 < j) (hm : j < m) {t : Triple}
    (ht : t ∈ shell m j) : reverse t ≠ t := by
  intro h
  have hq := ((shell_iff hm).mp ht).2.1
  have ha : -t.1 = t.1 := congrArg Prod.fst h
  have hb : -t.2.1 = t.2.1 := congrArg (fun z => z.2.1) h
  have hc : -t.2.2 = t.2.2 := congrArg (fun z => z.2.2) h
  rw [Q, show t.1 = 0 by omega, show t.2.1 = 0 by omega, show t.2.2 = 0 by omega,
    Int.natAbs_zero,zero,add_zero,add_zero] at hq
  have hg := q_strict hj hm.le
  rw [zero] at hg
  exact not_lt_of_ge hq hg

end R2D208.Binomial
