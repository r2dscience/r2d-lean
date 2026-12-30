import R2D.Quartic
import R2D.Square
import R2D.Global

/-!
# Addendum 250. The two coefficients of the same arithmetic action

The selection-count input is the formula in Addenda 247 and 248.
The quartic input is a root frame, with a power operation fixing its base.
The trace counts fixed points in both finite root lists. Neither a complex
embedding nor any assertion about modular forms enters the computation.
-/
namespace R2D.Bridge
open R2D.Square
universe u

def chi4 (n : Nat) : Int :=
  if n % 2 = 0 then 0 else if n % 4 = 1 then 1 else -1

def selections (n : Nat) : Int := (↑(n%2) : Int) * (-1 : Int)^(n*(n-1)/2)

/-- The two-step parity calculation from the selection model. -/
theorem sign_parity (k : Nat) :
    (-1 : Int)^k = if k%2 = 0 then 1 else -1 := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Int.pow_succ, ih, Int.mul_neg, Int.mul_one]
    (repeat' split) <;> omega

theorem odd_pair_parity (n : Nat) (odd : n%2 = 1) :
    n*(n-1)/2 % 2 = n/2 % 2 := by
  have h : n-1 = n/2 * 2 := by omega
  rw [h, ← Nat.mul_assoc, Nat.mul_div_cancel _ (by decide : 0 < 2), Nat.mul_mod,
    odd, Nat.one_mul,Nat.mod_mod]

theorem selection_character (n : Nat) : selections n = chi4 n := by
  unfold selections chi4
  rcases Nat.mod_two_eq_zero_or_one n with even | odd
  · simp [even]
  rw [sign_parity,odd_pair_parity n odd,odd]
  simp only [Int.ofNat_one,Int.one_mul,if_neg (by decide : (1:Nat) ≠ 0)]
  (repeat' split) <;> omega

theorem selection_determinant (p : Nat) (b : Pos) (odd : p%2 = 1) :
    det (matrix (affine p b)) = selections p := by
  rw [selection_character,determinant_affine p b odd]
  simp [chi4,odd]

theorem same_action (p : Nat) (b x : Pos) (odd : p%2 = 1) :
    act (affine p b) x = Quartic.affine p b x :=
  Fin.ext (act_affine p b x odd)

theorem same_quotient (p : Nat) (b : Pos) (j : Fin 2) (odd : p%2 = 1) :
    onPair (affine p b) j = Quartic.onPairs p b j := by
  obtain ⟨k,rfl⟩ := Quartic.pair_onto j
  change onPair _ (pair k) = _
  rw [← pair_action, same_action _ _ _ odd]
  exact Quartic.affine_pairs _ _ _

variable {α : Type u} {M : Quartic.System α}

noncomputable def fixedFour (F : Quartic.Frame M) (p : Nat) : Nat := by
  classical
  exact ([0,1,2,3] : List Pos).countP (fun k => decide (Quartic.power M (F.x k) p = F.x k))

noncomputable def fixedTwo (F : Quartic.Frame M) (p : Nat) : Nat := by
  classical
  exact ([0,1] : List (Fin 2)).countP (fun k => decide (Quartic.power M (F.y k) p = F.y k))

/-- The whole dictionary. The very same matrix acts on the signed differences,
    counts the fixed positions minus fixed pairs, and has determinant given
    by the parity of the two selection counts. -/
theorem root_code_reading (F : Quartic.Frame M) (p : Nat) (odd : p%2 = 1)
    (base : Quartic.power M F.two p = F.two) :
    ∃ g : Code, (∀ k, Quartic.power M (F.x k) p = F.x (act g k)) ∧
      (∀ j, Quartic.power M (F.y j) p = F.y (onPair g j)) ∧
      fixedPositions g = fixedFour F p ∧ fixedPairs g = fixedTwo F p ∧
      tr (matrix g) = (fixedFour F p : Int) - (fixedTwo F p : Int) ∧
      det (matrix g) = selections p ∧ det (matrix g) = chi4 p := by
  classical
  obtain ⟨b,hx,hy⟩ := F.actions p base
  let g := affine p b
  have xact (k : Pos) : Quartic.power M (F.x k) p = F.x (act g k) := by
    rw [hx, same_action p b k odd]
  have yact (j : Fin 2) : Quartic.power M (F.y j) p = F.y (onPair g j) := by
    rw [hy, same_quotient p b j odd]
  have four : fixedPositions g = fixedFour F p := by
    unfold fixedPositions fixedFour
    apply List.countP_congr
    intro k _
    simp only [beq_iff_eq,decide_eq_true_eq,xact]
    exact ⟨congrArg F.x, F.x_injective⟩
  have two : fixedPairs g = fixedTwo F p := by
    unfold fixedPairs fixedTwo
    apply List.countP_congr
    intro j _
    simp only [beq_iff_eq,decide_eq_true_eq,yact]
    exact ⟨congrArg F.y, F.y_injective⟩
  have d := selection_determinant p b odd
  exact ⟨g,xact,yact,four,two,by rw [trace_difference,four,two],d,
    d.trans (selection_character p)⟩

theorem worked_examples :
    Quartic.rootCounts 17 = tr (matrix H) ∧
    Quartic.rootCounts 73 = tr (matrix E) ∧
    det (matrix H) = selections 17 ∧ det (matrix E) = selections 73 ∧
    selections 17 = selections 73 ∧ Quartic.rootCounts 17 ≠ Quartic.rootCounts 73 := by
  rw [Quartic.counts17, Quartic.counts73,selection_character,selection_character]
  decide

theorem half_turn_recurrence (g : Code) (k : Nat) :
    let a := tr (matrix g)
    let d := det (matrix g)
    let a' := tr (matrix (comp H g))
    let d' := det (matrix (comp H g))
    Global.coefficient a' d' (2*k) = Global.coefficient a d (2*k) ∧
    Global.coefficient a' d' (2*k+1) = -Global.coefficient a d (2*k+1) := by
  obtain ⟨_,t,d,_⟩ := half_turn_twist g
  dsimp only
  rw [t,d]
  exact Global.twist_even_odd _ _ _

/-- Direct evaluation of the characteristic polynomial, independent of the
    root action. All coefficients and the indeterminate here are integers. -/
def characteristic (A : Mat) (x : Int) : Int :=
  det ⟨x-A.a, -A.b, -A.c, x-A.d⟩

theorem det_sub (A : Mat) (x : Int) :
    characteristic A x = x*x - tr A * x + det A := by
  simp only [characteristic, det, tr, Int.sub_mul, Int.mul_sub, Int.add_mul, Int.neg_mul_neg]
  rw [Int.mul_comm x A.d]
  omega

/-- Equation (250.7) in the abstract root frame, with the selection formula
    as its constant term. The same code acts on every root and every pair. -/
theorem root_polynomial (F : Quartic.Frame M) (p : Nat) (odd : p%2 = 1)
    (base : Quartic.power M F.two p = F.two) :
    ∃ g : Code, (∀ k, Quartic.power M (F.x k) p = F.x (act g k)) ∧
      (∀ j, Quartic.power M (F.y j) p = F.y (onPair g j)) ∧
      ∀ x : Int, characteristic (matrix g) x =
        x*x - ((fixedFour F p : Int) - (fixedTwo F p : Int))*x + selections p := by
  obtain ⟨g,hx,hy,_,_,trace,sign,_⟩ := root_code_reading F p odd base
  exact ⟨g,hx,hy,fun x => by rw [det_sub,trace,sign]⟩

/-- Reducing the square test to one complete set of residues. -/
theorem test_nonsquare {p d : Nat} (pos : 0 < p)
    (h : ∀ x : Fin p, (x.val*x.val)%p ≠ d%p) : Global.Nonsquare p d := by
  intro x
  rw [Nat.mul_mod]
  exact h ⟨x%p, Nat.mod_lt x pos⟩

/-- The example after the first part of Theorem 250.7. -/
theorem twist_five :
    Global.quadraticSign 5 17 = -1 ∧ Global.quadraticSign 5 73 = -1 ∧
    Global.quadraticSign 5 41 = 1 ∧ Quartic.rootCounts 41 = -2 ∧
    Global.quadraticSign 5 41 * Quartic.rootCounts 41 ≠ -Quartic.rootCounts 41 := by
  have e : Global.quadraticSign 5 41 = 1 := by
    have ns : ¬ Global.Nonsquare 41 5 := fun h => h 13 (by decide)
    unfold Global.quadraticSign
    rw [if_neg (by decide), if_neg ns]
  have v : Quartic.rootCounts 41 = -2 := by decide
  exact ⟨Global.nonsquare_sign (test_nonsquare (by decide) (by decide)),
    Global.nonsquare_sign (test_nonsquare (by decide) (by decide)),
    e,v,by rw [e,v]; decide⟩

end R2D.Bridge
