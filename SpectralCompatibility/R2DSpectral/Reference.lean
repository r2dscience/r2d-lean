import R2DSpectral.Penalty
import R2DSpectral.Grammar
import R2DSpectral.LogEval

/-!
# Building a comparison from products of shared labels

An integer shift is a number of full-site binary labels. An integer coefficient
on a chosen coordinate is a number of copies of that reference label. Negative
signs put copies on the other side of the comparison. Different denominators
are combined into one independent output before the branches are tagged.
-/

namespace R2DSpectral.Reference
open Joint Grammar Penalty Prices
noncomputable section
variable {T L J : Type*} [Fintype T] [Fintype L] [Fintype J]
local notation "E" => Expr (T ⊕ L)

/-- Realize an integer multiple of a log difference using ordinary powers. -/
private theorem signed_power {t : T} {p : E} (hp : Form t false 0 p) (m : ℤ) :
    ∃ a b : E, Form t false 0 a ∧ Form t false 0 b ∧
      ∀ z, (∀ i, 0 < z i) → a.logE z - b.logE z = (m:ℝ) * p.logE z := by
  refine ⟨.pow p m.toNat, .pow p (-m).toNat, by simpa using hp.pow m.toNat,
    by simpa using hp.pow (-m).toNat, ?_⟩
  intro z hz
  rw [Expr.logE_pow (hp.pos hz), Expr.logE_pow (hp.pos hz), ← sub_mul]
  have h : (m.toNat:ℝ) - ((-m).toNat:ℝ) = (m:ℝ) := by
    exact_mod_cast Int.toNat_sub_toNat_neg m
  rw [h]

private theorem one_branch (t : T) (n L' : ℕ) (r : ℝ) (a : L → ℝ) (j : L × Bool) :
    ∃ p q : E, Form t false 0 p ∧ Form t false 0 q ∧
      ∀ z, (∀ i, 0 < z i) → p.logE z - q.logE z =
        branch n L' r a (fun l => Real.logb 2 (z (.inr l))) j := by
  obtain ⟨c,d,hc,hd,he⟩ := signed_power (t := t) (L := L)
    (Form.lit (by decide : 0 < 2)) (offset n L' r a j)
  let m : ℤ := if j.2 then ↑(n*L') else -↑(n*L')
  obtain ⟨p,q,hp,hq,hf⟩ := signed_power (t := t) (Form.lab j.1) m
  refine ⟨.mul c p, .mul d q, hc.mul hp, hd.mul hq, ?_⟩
  intro z hz
  rw [Expr.logE_mul (hc.pos hz) (hp.pos hz), Expr.logE_mul (hd.pos hz) (hq.pos hz),
    show c.logE z + p.logE z - (d.logE z + q.logE z) =
       (c.logE z - d.logE z) + (p.logE z - q.logE z) by ring, he z hz, hf z hz,
       Expr.logE_lit, Expr.logE_var]
  have hh : Real.logb 2 (2:ℝ) = 1 := by
    simp
  cases hj : j.2 <;> simp [branch, orient, m, hj, hh]

/-- Put all reference products over one denominator. This construction uses
no division on the tensors and preserves the individual branch differences. -/
private theorem common {t : T} (p q : J → E)
    (hp : ∀ j, Form t false 0 (p j)) (hq : ∀ j, Form t false 0 (q j)) :
    ∃ (C : E) (Y : J → E), Form t false 0 C ∧ (∀ j, Form t false 0 (Y j)) ∧
      ∀ z, (∀ i, 0 < z i) → ∀ j, (Y j).logE z =
        ((p j).logE z - (q j).logE z) + C.logE z := by
  classical
  obtain ⟨C,hC,eC⟩ := prod_form q hq
  let f (j i : J) := if i = j then p i else q i
  have hf (j i : J) : Form t false 0 (f j i) := by
    unfold f
    split
    · exact hp i
    · exact hq i
  choose Y hY eY using fun j => prod_form (f j) (hf j)
  refine ⟨C,Y,hC,hY,?_⟩
  intro z hz j
  have eq : (Y j).eval z * (q j).eval z = (p j).eval z * C.eval z := by
    rw [eY, eC, ← Finset.prod_erase_mul _ _ (Finset.mem_univ j),
        ← Finset.prod_erase_mul _ (fun i => (q i).eval z) (Finset.mem_univ j)]
    have hrest : ∏ i ∈ Finset.univ.erase j, (f j i).eval z =
        ∏ i ∈ Finset.univ.erase j, (q i).eval z := by
      apply Finset.prod_congr rfl
      intro i hi
      simp [f, (Finset.mem_erase.mp hi).1]
    rw [hrest]
    simp only [f, if_true]
    ring
  have hlog := congrArg (Real.logb 2) eq
  rw [Real.logb_mul ((hY j).pos hz).ne' ((hq j).pos hz).ne',
    Real.logb_mul ((hp j).pos hz).ne' (hC.pos hz).ne'] at hlog
  unfold Expr.logE
  linarith


/-- Independent labels and a tagged choice realize the whole comparison.
This exact identity holds before imposing any geometric calibration. -/
theorem realize [Nonempty L] (t : T) (n L' : ℕ) (r : ℝ) (a : L → ℝ) :
    ∃ p q : E, Form t true 0 p ∧ Form t false 0 q ∧
      ∀ z, (∀ i, 0 < z i) → p.logE z - q.logE z =
        tagged (branch n L' r a (fun l => Real.logb 2 (z (.inr l)))) := by
  choose P Q hp hq e using one_branch t n L' r a
  obtain ⟨C,Y,hC,hY,h⟩ := common P Q hp hq
  obtain ⟨A,hA,eA⟩ := sum_form Y (fun j => (hY j).relax)
  refine ⟨A,C,hA,hC,?_⟩
  intro z hz
  have eq : A.logE z = tagged (fun j => (Y j).logE z) := by
    unfold Expr.logE tagged
    rw [eA]
    congr 1
    exact Finset.sum_congr rfl fun j _ =>
      (Real.rpow_logb zero_lt_two one_lt_two.ne' ((hY j).pos hz)).symm
  rw [eq, show (fun j => (Y j).logE z) =
      (fun j => branch n L' r a (fun l => Real.logb 2 (z (.inr l))) j + C.logE z)
      from funext fun j => (h z hz j).trans (by rw [e j z hz])]
  rw [tagged_add_const, add_sub_cancel_right]

end
end R2DSpectral.Reference
