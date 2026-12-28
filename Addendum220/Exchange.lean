/-
R²D • A single exchange between two classifications
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

namespace R2D.Exchange

variable {X I : Type} {P Q : X → I} {a b : X}

/-- Comparing two assignments of names to the same alternatives.
The swap relates the assignments. It need not be a permitted continuation. -/
structure Swap (P Q : X → I) (a b : X) : Prop where
  different : P a ≠ P b
  left : Q a = P b
  right : Q b = P a
  other : ∀ x, x ≠ a → x ≠ b → Q x = P x

/-- At least one former class splits. Merely renaming classes fails this test. -/
def Splits (P Q : X → I) : Prop :=
  ∃ x y, P x = P y ∧ Q x ≠ Q y

/-- A common change of reference can take any alternative to any other.
Each classification alone continues to determine its own answer,
in both directions. -/
def Transitive (P Q : X → I) : Prop :=
  ∀ x z, ∃ f g : X → X, f x = z ∧
    (∀ t, g (f t) = t) ∧ (∀ t, f (g t) = t) ∧
    (∀ u v, P (f u) = P (f v) ↔ P u = P v) ∧
    (∀ u v, Q (f u) = Q (f v) ↔ Q u = Q v)

/-- A local loss of the old agreement must be possible in every old class. -/
theorem splits_everywhere (ht : Transitive P Q) (hs : Splits P Q) (u : X) :
    ∃ v, P u = P v ∧ Q u ≠ Q v := by
  obtain ⟨x,y,e,h⟩ := hs
  obtain ⟨f,_,rfl,_,_,hp,hq⟩ := ht x u
  exact ⟨f y,(hp x y).mpr e, fun r => h ((hq x y).mp r)⟩

/-- Exactly two labels are used, even for an unrestricted label type. -/
theorem two_labels (hw : Swap P Q a b) (ht : Transitive P Q) (hs : Splits P Q)
    (x : X) : P x = P a ∨ P x = P b := by
  by_cases ha : P x = P a
  · exact Or.inl ha
  by_cases hb : P x = P b
  · exact Or.inr hb
  obtain ⟨y,hp,hq⟩ := splits_everywhere ht hs x
  have aux : ∀ z, P x = P z → Q z = P z := by
    intro z hz
    exact hw.other z (fun e => ha (hz.trans (congrArg P e)))
      (fun e => hb (hz.trans (congrArg P e)))
  exact False.elim (hq ((aux x rfl).trans (hp.trans (aux y hp).symm)))

theorem left_cell (hw : Swap P Q a b) (x : X) (hp : P x = P a)
    (hq : Q x = Q a) : x = a := by
  by_cases ha : x = a
  · exact ha
  have hb : x ≠ b := fun h => hw.different (hp.symm.trans (congrArg P h))
  exact False.elim (hw.different (hp.symm.trans
    ((hw.other x ha hb).symm.trans (hq.trans hw.left))))

/-- Every occupied joint cell is a singleton. -/
theorem joint_injective (hw : Swap P Q a b) (ht : Transitive P Q)
    (x y : X) (hp : P x = P y) (hq : Q x = Q y) : x = y := by
  obtain ⟨f,g,e,hg,_,hP,hQ⟩ := ht y a
  have h : f x = a :=
    left_cell hw _ (((hP x y).mpr hp).trans (congrArg P e))
      (((hQ x y).mpr hq).trans (congrArg Q e))
  exact (hg x).symm.trans ((congrArg g (h.trans e.symm)).trans (hg y))

/-- Both unchanged cells exist and are distinct. -/
theorem fixed_witnesses (hw : Swap P Q a b) (ht : Transitive P Q)
    (hs : Splits P Q) :
    (∃ c, P c = P a ∧ Q c = P a) ∧ (∃ d, P d = P b ∧ Q d = P b) := by
  obtain ⟨c,hc,kc⟩ := splits_everywhere ht hs a
  obtain ⟨d,hd,kd⟩ := splits_everywhere ht hs b
  have ca : c ≠ a := fun e => kc (congrArg Q e.symm)
  have cb : c ≠ b := fun e => hw.different (hc.trans (congrArg P e))
  have db : d ≠ b := fun e => kd (congrArg Q e.symm)
  have da : d ≠ a := fun e => hw.different ((congrArg P e).symm.trans hd.symm)
  exact ⟨⟨c,hc.symm,(hw.other c ca cb).trans hc.symm⟩,
    ⟨d,hd.symm,(hw.other d da db).trans hd.symm⟩⟩

/-- No finiteness, binary codomain, or cardinality hypothesis on X.
The following list exhausts the alternatives, without repetition. -/
theorem exactly_four (hw : Swap P Q a b) (ht : Transitive P Q) (hs : Splits P Q) :
    ∃ c d, [a,b,c,d].Nodup ∧ (∀ x, x ∈ [a,b,c,d]) ∧
      P c = P a ∧ Q c = P a ∧ P d = P b ∧ Q d = P b := by
  obtain ⟨⟨c,pc,qc⟩,⟨d,pd,qd⟩⟩ := fixed_witnesses hw ht hs
  have ab : a ≠ b := fun h => hw.different (congrArg P h)
  have ac : a ≠ c := fun h => hw.different (qc.symm.trans ((congrArg Q h).symm.trans hw.left))
  have ad : a ≠ d := fun h => hw.different ((congrArg P h).trans pd)
  have bc : b ≠ c := fun h => hw.different (pc.symm.trans (congrArg P h).symm)
  have bd : b ≠ d := fun h => hw.different (hw.right.symm.trans ((congrArg Q h).trans qd))
  have cd : c ≠ d := fun h => hw.different (pc.symm.trans ((congrArg P h).trans pd))
  refine ⟨c,d,by simp [ab,ac,ad,bc,bd,cd],?_,pc,qc,pd,qd⟩
  intro x
  by_cases xa : x = a
  · simp [xa]
  by_cases xb : x = b
  · simp [xb]
  have eq := hw.other x xa xb
  rcases two_labels hw ht hs x with ha|hb
  · have xc := joint_injective hw ht x c (ha.trans pc.symm) (eq.trans (ha.trans qc.symm))
    simp [xc]
  · have xd := joint_injective hw ht x d (hb.trans pd.symm) (eq.trans (hb.trans qd.symm))
    simp [xd]

end R2D.Exchange
