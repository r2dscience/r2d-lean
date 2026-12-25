import Mathlib.Data.Complex.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum

/-! # Hopf labels of unit pairs

The algebraic comparison includes both circular endpoints. The charts are written
with the convention that the unrotated second component at the south pole is −1.
The transition factor is the directed label, and its square acts on the
ordinary marked record.
-/
namespace R2D209.Hopf
open Complex
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

def UnitPair (A B : ℂ) : Prop := normSq A + normSq B = 1

def label (A B : ℂ) : ℂ × ℝ :=
  (-2 * A * conj B, normSq A - normSq B)

def Sphere (w : ℂ) (j : ℝ) : Prop := normSq w + j^2 = 1

/-- Keep the label and both doubled marks. -/
def marked (A B : ℂ) : (ℂ × ℝ) × ℂ × ℂ := (label A B, A^2, B^2)

variable {A B C D t w : ℂ} {j : ℝ}

theorem norm_identity (A B : ℂ) :
    normSq (label A B).1 + (label A B).2^2 = (normSq A + normSq B)^2 := by
  simp only [label, normSq_mul, normSq_neg, normSq_ofNat, normSq_conj]
  ring

theorem on_sphere (h : UnitPair A B) : Sphere (label A B).1 (label A B).2 := by
  unfold Sphere
  rw [norm_identity, show normSq A + normSq B = 1 from h, one_pow]

theorem shares (h : UnitPair A B) :
    normSq A = (1+(label A B).2)/2 ∧ normSq B = (1-(label A B).2)/2 := by
  simp only [label]
  unfold UnitPair at h
  constructor <;> linarith

theorem rotate (ht : normSq t = 1) (A B : ℂ) : label (t*A) (t*B) = label A B := by
  have ht' : t * conj t = 1 := by rw [mul_conj, ht, ofReal_one]
  simp only [label, map_mul, normSq_mul, ht, one_mul, Prod.mk.injEq, and_true]
  calc
    _ = (-2*A*conj B) * (t * conj t) := by ring
    _ = _ := by rw [ht', mul_one]

theorem rotated_unit (ht : normSq t = 1) (h : UnitPair A B) : UnitPair (t*A) (t*B) := by
  unfold UnitPair
  rw [normSq_mul,normSq_mul,ht,one_mul,one_mul]
  exact h

theorem phase_unique (h : UnitPair A B) {r s : ℂ} (ha : r*A = s*A) (hb : r*B = s*B) :
    r = s := by
  by_cases a : A = 0
  · have b : B ≠ 0 := by
      intro e
      simp [UnitPair, a, e] at h
    exact mul_right_cancel₀ b hb
  · exact mul_right_cancel₀ a ha

theorem same_label (h : UnitPair A B) (k : UnitPair C D) :
    label C D = label A B ↔ ∃ t : ℂ, normSq t = 1 ∧ C = t*A ∧ D = t*B := by
  constructor
  · intro e
    have ha : normSq C = normSq A := by rw [(shares k).1, e, ← (shares h).1]
    have hb : normSq D = normSq B := by rw [(shares k).2, e, ← (shares h).2]
    have hc : C * conj D = A * conj B := by
      have ef := congrArg Prod.fst e
      simp only [label,mul_assoc] at ef
      exact mul_left_cancel₀ (by norm_num : (-2:ℂ) ≠ 0) ef
    have hd : D * conj C = B * conj A := by
      have ec := congrArg (fun z : ℂ => conj z) hc
      simpa only [map_mul, conj_conj, mul_comm] using ec
    let t := C * conj A + D * conj B
    have full : (normSq A:ℂ) + normSq B = 1 := by
      rw [← ofReal_add, show normSq A + normSq B = 1 from h, ofReal_one]
    have ta : t*A = C := by
      calc
        _ = C * (A * conj A) + D * (A * conj B) := by unfold t; ring
        _ = C * (normSq A:ℂ) + C * (D * conj D) := by rw [← hc, mul_conj]; ring
        _ = C := by rw [mul_conj, hb, ← mul_add, full, mul_one]
    have tb : t*B = D := by
      calc
        _ = C * (B * conj A) + D * (B * conj B) := by unfold t; ring
        _ = D * (C * conj C) + D * (normSq B:ℂ) := by rw [← hd, mul_conj]; ring
        _ = D := by rw [mul_conj, ha, ← mul_add, full, mul_one]
    refine ⟨t, ?_, ta.symm, tb.symm⟩
    calc
      normSq t = normSq t * (normSq A + normSq B) := by
        rw [show normSq A + normSq B = 1 from h, mul_one]
      _ = 1 := by rw [mul_add, ← normSq_mul, ← normSq_mul, ta, tb]; exact k
  · rintro ⟨t, ht, rfl, rfl⟩
    exact rotate ht _ _

theorem phase_fiber (h : UnitPair A B) (k : UnitPair C D) :
    label C D = label A B ↔ ∃! t : ℂ, normSq t = 1 ∧ C = t*A ∧ D = t*B := by
  rw [same_label h k]
  constructor
  · rintro ⟨t, ht, ha, hb⟩
    exact ⟨t, ⟨ht,ha,hb⟩, fun s x =>
      phase_unique h (x.2.1.symm.trans ha) (x.2.2.symm.trans hb)⟩
  · exact fun e => e.exists

theorem antipodes (A B : ℂ) : marked (-A) (-B) = marked A B := by
  simp [marked, label]

theorem same_marked (h : UnitPair A B) (k : UnitPair C D) :
    marked C D = marked A B ↔ (C = A ∧ D = B) ∨ (C = -A ∧ D = -B) := by
  constructor
  · intro e
    simp only [marked,Prod.mk.injEq] at e
    obtain ⟨t, _, rfl, rfl⟩ := (same_label h k).mp e.1
    have ht : t^2 = 1 := by
      by_cases a : A = 0
      · have b : B ≠ 0 := by
          intro w
          simp [UnitPair, a, w] at h
        apply mul_right_cancel₀ (pow_ne_zero 2 b)
        rw [← mul_pow, one_mul, e.2.2]
      · apply mul_right_cancel₀ (pow_ne_zero 2 a)
        rw [← mul_pow, one_mul, e.2.1]
    rcases sq_eq_one_iff.mp ht with rfl|rfl <;> simp
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · rfl
    · exact antipodes A B

theorem two_presentations (h : UnitPair A B) :
    ({(A,B),(-A,-B)} : Finset (ℂ × ℂ)).card = 2 := by
  apply Finset.card_pair
  intro e
  have q : (1:ℂ) = -1 := phase_unique h (by simpa using congrArg Prod.fst e)
    (by simpa using congrArg Prod.snd e)
  norm_num at q

def northRadius (j : ℝ) := Real.sqrt ((1+j)/2)

def north (w : ℂ) (j : ℝ) : ℂ × ℂ :=
  (northRadius j, -conj w / (2 * northRadius j))

def south (w : ℂ) (j : ℝ) : ℂ × ℂ :=
  (w / (2 * northRadius (-j)), -(northRadius (-j):ℂ))

theorem north_lift (hs : Sphere w j) (hj : -1 < j) :
    UnitPair (north w j).1 (north w j).2 ∧ label (north w j).1 (north w j).2 = (w,j) := by
  let r := northRadius j
  have p : 0 < (1+j)/2 := by linarith
  have hr : r*r = (1+j)/2 := Real.mul_self_sqrt p.le
  have hr0 : 0 < r := Real.sqrt_pos.2 p
  have h2 : normSq (-conj w / (2 * (r:ℂ))) = (1-j)/2 := by
    rw [normSq_div,normSq_neg,normSq_conj,normSq_mul,normSq_ofNat,normSq_ofReal,
      div_eq_iff (mul_ne_zero (by norm_num) (mul_ne_zero hr0.ne' hr0.ne'))]
    unfold Sphere at hs
    rw [hr]
    linarith
  change UnitPair (r:ℂ) (-conj w / (2 * (r:ℂ))) ∧
    label (r:ℂ) (-conj w / (2 * (r:ℂ))) = (w,j)
  simp only [UnitPair, label, h2, normSq_ofReal, hr, Prod.mk.injEq]
  refine ⟨by ring, ?_, by ring⟩
  have hr' : (r:ℂ) ≠ 0 := ofReal_ne_zero.mpr hr0.ne'
  rw [map_div₀, map_neg, conj_conj, map_mul, conj_ofNat, conj_ofReal]
  field_simp

theorem south_lift (hs : Sphere w j) (hj : j < 1) :
    UnitPair (south w j).1 (south w j).2 ∧ label (south w j).1 (south w j).2 = (w,j) := by
  have ns : Sphere (conj w) (-j) := by simpa [Sphere] using hs
  have h := north_lift ns (by linarith)
  simp only [north, UnitPair, label, Prod.mk.injEq, conj_conj, neg_div, normSq_neg,
    map_neg, mul_neg, neg_neg, ofReal_neg] at h
  simp only [south,UnitPair,label,Prod.mk.injEq,normSq_neg,map_neg]
  refine ⟨by linarith [h.1], ?_, by linarith [h.2.2]⟩
  have v := congrArg (fun x : ℂ => conj x) h.2.1
  simpa [conj_ofNat,mul_comm,mul_left_comm,mul_assoc] using v

theorem onto (hs : Sphere w j) :
    ∃ A B : ℂ, UnitPair A B ∧ label A B = (w,j) := by
  by_cases hj : -1 < j
  · exact ⟨_, _, north_lift hs hj⟩
  · exact ⟨_, _, south_lift hs (by linarith)⟩

/-- The label normalized to unit length gives the change of fine chart. -/
def direction (w : ℂ) (j : ℝ) : ℂ :=
  w / (2 * northRadius j * northRadius (-j))

theorem chart_change (hs : Sphere w j) (hp : -1 < j) (hn : j < 1) :
    normSq (direction w j) = 1 ∧
      (south w j).1 = direction w j * (north w j).1 ∧
      (south w j).2 = direction w j * (north w j).2 := by
  have n := north_lift hs hp
  have s := south_lift hs hn
  obtain ⟨t,ht,h1,h2⟩ := (same_label n.1 s.1).mp (s.2.trans n.2.symm)
  have a : (northRadius j:ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by linarith : 0 < (1+j)/2)).ne'
  have b : (northRadius (-j):ℂ) ≠ 0 :=
    ofReal_ne_zero.mpr (Real.sqrt_pos.2 (by linarith : 0 < (1 + -j)/2)).ne'
  have et : direction w j = t := by
    change w / (2 * (northRadius (-j):ℂ)) = t * (northRadius j:ℂ) at h1
    unfold direction
    field_simp at h1 ⊢
    exact h1.trans (by ring)
  rw [et]
  exact ⟨ht,h1,h2⟩

theorem doubled_chart (hs : Sphere w j) (hp : -1 < j) (hn : j < 1) :
    (south w j).1^2 = (direction w j)^2 * (north w j).1^2 ∧
    (south w j).2^2 = (direction w j)^2 * (north w j).2^2 := by
  obtain ⟨_,h1,h2⟩ := chart_change hs hp hn
  rw [h1,h2,mul_pow,mul_pow]
  exact ⟨rfl,rfl⟩

theorem direction_equator (w : ℂ) : direction w 0 = w := by
  have r : northRadius 0 * northRadius 0 = (1+0)/2 :=
    Real.mul_self_sqrt (by norm_num : (0:ℝ) ≤ (1+0)/2)
  have h : 2 * (northRadius 0:ℂ) * northRadius 0 = 1 := by
    rw [mul_assoc, ← ofReal_mul, r]
    norm_num
  rw [direction, neg_zero, h, div_one]

end
end R2D209.Hopf
