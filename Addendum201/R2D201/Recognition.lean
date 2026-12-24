import R2D201.Inverse
import R2D201.Triples
import R2D201.Chain

/-!
# 201.5. Equivalence of all three recognition criteria
The triple test has neither a supplied cycle nor preselected target relations.
-/
namespace R2D201.Recognition
open R2D201.Inverse R2D201.Triples
open Matrix Finset

variable {I Q : Type} [Fintype I] [DecidableEq I] [Fintype Q] [DecidableEq Q]
variable (X : Matrix I Q ℚ) (w : Q → ℚ)

def Single : Prop :=
  ∃ (c : Inverse.Cycle I) (t : I → ℚ), (∀ i, t i ^ 2 = 1) ∧ (∏ i, t i) = -1 ∧
    (∀ q, ∃! i, fails c t X q i) ∧ ∀ i, 0 < mass c t X w i

def TripleTest : Prop := IsUnit (table X w).det ∧ Missing X

def InverseTest : Prop := IsUnit (table X w).det ∧ ∃ c : Inverse.Cycle I, Balanced c (table X w)⁻¹

omit [DecidableEq I] [Fintype I] [Fintype Q] [DecidableEq Q] in
theorem fail_rel (hx : ∀ i q, X i q ^ 2 = 1) (c : Inverse.Cycle I) (t : I → ℚ)
    (q : Q) (i : I) : fails c t X q i ↔ X i q * X (c.s i) q ≠ t i := by
  unfold fails
  apply not_congr
  constructor
  · intro h
    rw [h,mul_assoc,← sq,hx,mul_one]
  · intro h
    rw [← h,mul_assoc,← sq,hx,mul_one]

/-- The target at the closing edge is the negative of the common base sign. -/
def baseTarget (c : Inverse.Cycle I) (p : Q) (d i : I) : ℚ :=
  if i = d then -(X i p * X (c.s i) p) else X i p * X (c.s i) p

omit [Fintype I] in
theorem fault_iff (hx : ∀ i q, X i q ^ 2 = 1) (c : Inverse.Cycle I) (p : Q) (a d i : I)
    (q : Q) :
    fails c (baseTarget X c p d) X q i ↔ Chain.fault (support X a p) c.s d i q := by
  rw [fail_rel X hx,Chain.fault,baseTarget]
  by_cases hd : i = d
  · rw [if_pos hd,if_pos hd,support_relation X hx]
    have hp := rel_sq X hx i (c.s i) p
    have hq := rel_sq X hx i (c.s i) q
    constructor
    · intro h
      exact (sq_eq_sq_iff_eq_or_eq_neg.mp (hq.trans hp.symm)).resolve_right h
    · intro h
      rw [h]
      intro he
      nlinarith
  · rw [if_neg hd,if_neg hd,support_relation X hx]

theorem from_triples (hn : 3 ≤ Fintype.card I) (hx : ∀ i q, X i q ^ 2 = 1)
    (hw : ∀ q, 0 < w q) (h : TripleTest X w) : Single X w := by
  obtain ⟨hu,hm⟩ := h
  obtain ⟨a⟩ := Fintype.card_pos_iff.mp (show 0 < Fintype.card I by omega)
  obtain ⟨p,r,hop⟩ := indispensable X hx w hu hm hn a
  obtain ⟨σ,d,_,h1,h2,h3,hone,hall⟩ := Chain.chain_cycle (support X a p) hn
    (strict_support X hx w hu hm hn a p) (nested_support X hx hm a p r hop)
    ⟨a,support_full X hx a p⟩ ⟨p,fun i => (support_mem X a p p i).mpr rfl⟩
  let c : Inverse.Cycle I := ⟨σ,h1,h2,h3⟩
  let t := baseTarget X c p d
  have ht (i : I) : t i ^ 2 = 1 := by
    unfold t baseTarget
    split <;> simp [mul_pow,hx]
  have HF (q : Q) (i : I) : fails c t X q i ↔ Chain.fault (support X a p) σ d i q :=
    fault_iff X hx c p a d i q
  have hq (q : Q) : ∃! i, fails c t X q i := by
    obtain ⟨i,hf,hu'⟩ := hone q
    exact ⟨i,(HF q i).mpr hf,fun j hj => hu' j ((HF q j).mp hj)⟩
  refine ⟨c,t,ht,negative_product c t X ht hx p (hq p),hq,?_⟩
  intro i
  obtain ⟨q,hf⟩ := hall i
  unfold mass
  apply Finset.sum_pos'
  · intro u _
    split
    · exact (hw u).le
    · exact le_rfl
  · exact ⟨q,mem_univ _,by rw [if_pos ((HF q i).mpr hf)]; exact hw q⟩

theorem single_iff_triples (hn : 3 ≤ Fintype.card I)
    (hx : ∀ i q, X i q ^ 2 = 1) (hw : ∀ q, 0 < w q) :
    Single X w ↔ TripleTest X w := by
  refine ⟨?_,from_triples X w hn hx hw⟩
  rintro ⟨c,t,ht,_,hu,hv⟩
  exact ⟨(inverse_recovery c t X w ht hx hu hv).1, triple_missing c t X ht hx hu⟩

theorem single_iff_inverse [Nonempty I] [Nonempty Q] (hx : ∀ i q, X i q ^ 2 = 1)
    (hw : ∀ q, 0 < w q) : Single X w ↔ InverseTest X w := by
  constructor
  · rintro ⟨c,h⟩
    obtain ⟨hu,hb⟩ := (signed_cycle_iff c X w hx hw).mp h
    exact ⟨hu,c,hb⟩
  · rintro ⟨hu,c,hb⟩
    exact ⟨c,(signed_cycle_iff c X w hx hw).mpr ⟨hu,hb⟩⟩

/-- Condition 2 as a predicate of H alone. The diagonal supplies M.
Repeated indices automatically omit a pattern, so one may include them. -/
def CountTest (H : Matrix I I ℚ) : Prop :=
  IsUnit H.det ∧ ∀ a i j, ∃ u v : ℚ, u^2 = 1 ∧ v^2 = 1 ∧
    (H a a + u * H a i + v * H a j + u * v * H i j) / 4 = 0

private theorem counts_iff (hx : ∀ i q, X i q ^ 2 = 1) (hw : ∀ q, 0 < w q) :
    TripleTest X w ↔ CountTest (table X w) := by
  unfold TripleTest CountTest
  apply and_congr_right
  intro _
  constructor
  · intro h a i j
    obtain ⟨u,v,hu,hv,hm⟩ := h a i j
    refine ⟨u,v,hu,hv,?_⟩
    rw [table_diag X w hx, ← triple_weight X w hx a i j u v hu hv]
    refine Finset.sum_eq_zero fun q _ => if_neg ?_
    rintro ⟨he,hf⟩
    exact (hm q).elim (fun h => h he) (fun h => h hf)
  · intro h a i j
    obtain ⟨u,v,hu,hv,hzero⟩ := h a i j
    rw [table_diag X w hx, ← triple_weight X w hx a i j u v hu hv] at hzero
    refine ⟨u,v,hu,hv,fun q => ?_⟩
    by_contra! hh
    have hp : 0 < ∑ r, if X a r * X i r = u ∧ X a r * X j r = v then w r else 0 := by
      apply Finset.sum_pos'
      · intro r _
        split
        · exact (hw r).le
        · exact le_rfl
      · exact ⟨q,Finset.mem_univ _,by rw [if_pos hh]; exact hw q⟩
    exact hp.ne' hzero

/-- The numerical tests use only entries of the unnormalized table and its inverse.
The input represents a nonempty family of joint binary readings. -/
theorem three_tests [Nonempty Q] (hn : 3 ≤ Fintype.card I)
    (hx : ∀ i q, X i q ^ 2 = 1) (hw : ∀ q, 0 < w q) :
    (Single X w ↔ CountTest (table X w)) ∧
    (CountTest (table X w) ↔ InverseTest X w) := by
  haveI : Nonempty I := Fintype.card_pos_iff.mp (by omega)
  have h := (single_iff_triples X w hn hx hw).trans (counts_iff X w hx hw)
  exact ⟨h,h.symm.trans (single_iff_inverse X w hx hw)⟩

end R2D201.Recognition
