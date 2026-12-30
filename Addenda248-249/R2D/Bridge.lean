import R2D.Passages
import R2D.PrimeAction
import R2D.Renewal
import R2D.Selections

/-!
# From a relation alone to the sign of substitution
This module joins the two addenda. It does not assume a numerical phase,
a preselected cyclic order on cases, or any one physically realized path.
-/
namespace R2D.Bridge
open R2D.Compensation R2D.Renewal
universe u

def transforms (Y : Type u) : System (Y → Y) where
  op := fun f g y => f (g y)
  E := id
  leftId := by intro; rfl
  rightId := by intro; rfl
  assoc := by intros; rfl

variable {X Y : Type u} {T : X → X → Prop} {q : X → Y}

/-- The operation on the answers itself supplies the two compensating roles. -/
def fromAction (A : Action T q) (h : ExactFour A) : Pair (transforms Y) where
  R := A.next
  L := A.undo
  RL := funext A.right
  LR := funext A.left
  different := by
    intro e
    obtain ⟨x,ne⟩ := h.2
    exact ne ((congrFun e (A.next (q x))).trans (A.left (q x)))
  sameSquare := by
    funext y
    change A.next (A.next y) = A.undo (A.undo y)
    have t := congrArg A.undo (congrArg A.undo (h.1 y))
    simpa only [A.left] using t

/-- A separation in the finest quotient under the four-step constraint
    is sufficient for the full family of integer identities in 248. -/
theorem arithmetic_of_separation (fin : Covered X) (ht : Total T)
    (sep : ∃ x y z, T x y ∧ T y z ∧ ¬ (finestFour T).r x z) :
    ∃ (Y : Type u) (q : X → Y) (A : Action T q) (a : Pair (transforms Y)),
      ExactFour A ∧ a.R = A.next ∧ a.L = A.undo ∧
      (∀ m n, a.orientation (power (transforms Y) a.R (m*n)) =
        a.orientation (power (transforms Y) a.R m) *
          a.orientation (power (transforms Y) a.R n)) ∧
      (∀ n, a.orientation (power (transforms Y) a.R n) = chi4 n) ∧
      (∀ p, p%2 = 1 → gpow (0,1) p =
        (0,a.orientation (power (transforms Y) a.R p))) := by
  obtain ⟨Y,q,A,h⟩ := (exact_four_iff fin ht).mpr sep
  let a := fromAction A h
  exact ⟨Y,q,A,a,h,rfl,rfl,a.orientation_mul,a.orientation_power,a.odd_power_read⟩

/- Compare the two maps in the renewal of 232 at exactly the declared cut. -/
open R2D.Direction
def report (x : Cut) : Triple := (x.1, x.2.1, x.2.2.1)

theorem report_of_advance {x y : Cut} (h : Advance x y) :
    renewal (report x) (report y) := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨a,rfl⟩

theorem all_branches (x : Cut) {z : Triple} (h : renewal (report x) z) :
    ∃ y, Advance x y ∧ report y = z := by
  obtain ⟨a,rfl⟩ := h
  exact ⟨_,⟨a,rfl⟩,rfl⟩

theorem doubling_with_fixed_answer {r : Triple → Y} (A : Action renewal r)
    {x y : Cut} (h : Advance x y) :
    background y = 2 * background x ∧ r (report y) = r (report x) := by
  have k := A.step (report_of_advance h)
  exact ⟨by rw [renewal_doubles h, Nat.mul_comm], k.symm.trans (renewal_action_trivial A _).1⟩

/-- The same order-four permutation is possible over a constant background. -/
def paired (x y : Mark) : Prop := carry x = y

def pairedAction : Action paired (fun x => x) where
  next := carry
  undo := fun x => carry (carry (carry x))
  left := carry_four
  right := carry_four
  step := by intro x y h; exact h

theorem paired_exact : ExactFour pairedAction :=
  ⟨carry_four,(false,false),carry_not_two _⟩

theorem paired_separation : ∃ x y z, paired x y ∧ paired y z ∧ ¬ (finestFour paired).r x z := by
  have h : Covered Mark := by
    refine ⟨[(false,false),(false,true),(true,false),(true,true)], ?_⟩
    rintro ⟨a,b⟩; cases a <;> cases b <;> simp
  exact (exact_four_iff h (P:=paired) (fun x => ⟨_,rfl⟩)).mp ⟨_,_,pairedAction,paired_exact⟩

open R2D.Passages R2D.PrimeAction

/-- Theorem 248.6, expressed entirely in classes of passages. The generator
    differs from its inverse iff some prime block coprime to the period
    changes the class of that generator. -/
theorem prime_moves_iff {α : Type} {answer : Word → α} {m : Nat}
    (h : LeastPeriod answer m) :
    atStep answer 1 ≠ atStep answer (m-1) ↔
      ∃ p, IsPrime p ∧ Nat.gcd p m = 1 ∧ atStep answer p ≠ atStep answer 1 := by
  rw [Passages.distinct_inverse_iff h, prime_action_iff m h.pos]
  simp only [Ne, period_iff_mod h]

end R2D.Bridge
