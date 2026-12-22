import R2DProofs.CountedContext

/-!
# Testing substitutions by complete counted responses

P indexes the attainable joint exterior records and H indexes their
admitted refinements. No independence of exterior readings is assumed.
The rectangular indexing in this lemma uses the same index type H over
each p. The labels may encode this entire record in any injective way.
The action is fixed, including every named setting and external reference.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.JointContinuations
open R2D.PartI R2D.Proofs.CountedContext
variable {P H A M : Type} [Fintype P] [Fintype H]

abbrev Ways (A P H : Type) := A → P × H → P × H → ℕ

def total (w : Ways A P H) (a : A) (x : P × H) (z : P) : ℕ :=
  ∑ k : H, w a x (z,k)

def Balanced (w : Ways A P H) : Prop :=
  ∀ a p i j z, total w a (p,i) z = total w a (p,j) z

def history (w : Ways A P H) (r : P × H → M) (x : P × H) :=
  fun n => answer r (StableReading.extend w) n x

theorem history_iff (w : Ways A P H) (r : P × H → M) (x y : P × H) :
    history w r x = history w r y ↔ Full r (StableReading.extend w) x y := by
  constructor
  · exact fun e n => (answer_eq _ _ n _ _).mp (congrFun e n)
  · exact fun h => funext fun n => (answer_eq _ _ n _ _).mpr (h n)

theorem group (w : Ways A P H) (a : A) (x : P × H) (f : P × H → ℕ)
    (hf : ∀ u v : P × H, u.1 = v.1 → f u = f v) :
    StableReading.extend w a f x = ∑ z : P, total w a x z * f (z,x.2) := by
  unfold StableReading.extend
  rw [Fintype.sum_prod_type]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [total, Finset.sum_mul]
  exact Finset.sum_congr rfl fun k _ => congrArg _ (hf (z,k) (z,x.2) rfl)

/-- Each possible next exterior label can be tested separately. -/
theorem indicator (w : Ways A P H) (a : A) (x : P × H) (z : P) [DecidableEq P] :
    StableReading.extend w a (fun y => if y.1 = z then 1 else 0) x = total w a x z := by
  rw [group w a x _ (fun u v e => by simp only [e])]
  simp

/-- Exactly the condition for all substitutions within the proposed
initial classes to survive *every* counted continuation. -/
theorem exact (w : Ways A P H) (r : P × H → M)
    (hr : ∀ x y, r x = r y ↔ x.1 = y.1) :
    (∀ x y, history w r x = history w r y ↔ x.1 = y.1) ↔ Balanced w := by
  constructor
  · classical
    intro all a p i j z
    have full := (history_iff w r _ _).mp ((all (p,i) (p,j)).mpr rfl)
    have h := (full 1).2 a (fun y => if y.1 = z then 1 else 0)
      (fun u v huv => by simp only [(hr u v).mp huv])
    simpa only [indicator] using h
  · intro bal x y
    rw [history_iff]
    refine ⟨fun e => (hr _ _).mp (e 0), fun e => ?_⟩
    apply (no_first_split r (StableReading.extend w)).mp _ x y ((hr _ _).mpr e)
    intro a f t u v euv
    have hf : ∀ i j : P × H, i.1 = j.1 → f i = f j :=
      fun i j h => t i j ((hr _ _).mpr h)
    have eq := (hr _ _).mp euv
    rw [group w a u f hf,group w a v f hf]
    refine Finset.sum_congr rfl fun z _ => ?_
    have ht : total w a u z = total w a v z := by
      rcases u with ⟨p,i⟩
      rcases v with ⟨p',j⟩
      change p = p' at eq
      subst p'
      exact bal a p i j z
    rw [ht,hf (z,u.2) (z,v.2) rfl]

/-- A constructive family. A joint outcome z has m(a,p,z) ways.
The hidden next alternative may depend on the previous one, the
setting and the entire outcome. It need not be reset or randomized. -/
def route [DecidableEq H] (m : A → P → P → ℕ) (next : A → P × H → P → H) :
    Ways A P H :=
  fun a x y => if y.2 = next a x y.1 then m a x.1 y.1 else 0

omit [Fintype P] in
theorem routed [DecidableEq H] (m : A → P → P → ℕ) (next : A → P × H → P → H) :
    Balanced (route m next) := by
  intro a p i j z
  simp [total,route]

/-- A single new named response with discrepant multiplicity can
invalidate an individual candidate already at the next comparison. -/
theorem detected (w : Ways A P H) (r : P × H → M)
    (hr : ∀ x y, r x = r y → x.1 = y.1) {a : A} {x y : P × H} {z : P}
    (h : total w a x z ≠ total w a y z) :
    history w r x ≠ history w r y := by
  classical
  intro e
  have full := (history_iff w r _ _).mp e
  have d := (full 1).2 a (fun s => if s.1 = z then 1 else 0)
    (fun u v huv => by simp only [hr u v huv])
  exact h (by simpa only [indicator] using d)

end R2D.Proofs.JointContinuations
