/-
  R²D Addendum 233. Enclosing comparison, removal of a reference,
  and counts across recursive binary replacements.
  Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std
namespace R2D.A233

section Reading

variable {X B C : Type}

/-- Every distinction required by g survives in f. -/
def Carries (f : X → B) (g : X → C) := ∀ x y, f x = f y → g x = g y

theorem carries_trans {D : Type} {f : X → B} {g : X → C} {k : X → D}
    (fg : Carries f g) (gk : Carries g k) : Carries f k :=
  fun x y e => gk x y (fg x y e)

theorem common_refinement {D : Type} (f : X → B) (g : X → C) (k : X → D) :
    Carries f (fun x => (g x,k x)) ↔ Carries f g ∧ Carries f k := by
  constructor
  · exact fun h => ⟨fun x y eq => congrArg Prod.fst (h x y eq),
                      fun x y eq => congrArg Prod.snd (h x y eq)⟩
  · rintro ⟨hg,hk⟩ x y eq
    exact Prod.ext (hg _ _ eq) (hk _ _ eq)

/-- Strict dependence has a concrete witness. -/
theorem strict_iff (f : X → B) (g : X → C) :
    (Carries f g ∧ ¬ Carries g f) ↔
    (Carries f g ∧ ∃ x y, g x = g y ∧ f x ≠ f y) := by
  classical
  constructor
  · rintro ⟨h,h'⟩
    refine ⟨h, ?_⟩
    apply Classical.byContradiction
    intro none
    exact h' (fun x y e => Classical.byContradiction (fun d => none ⟨x,y,e,d⟩))
  · rintro ⟨h,x,y,e,d⟩
    exact ⟨h,fun r => d (r _ _ e)⟩

def obstruction (f : X → Bool) (x y : X) := xor (f x) (f y)

theorem obstruction_zero (f : X → Bool) :
    (∀ x y, obstruction f x y = false) ↔ ∀ x y, f x = f y := by
  simp [obstruction]

theorem same_obstruction (f g : X → Bool) :
    obstruction f = obstruction g ↔ ∃ b : Bool, ∀ x, g x = xor (f x) b := by
  constructor
  · intro eq
    by_cases hx : Nonempty X
    · obtain ⟨a⟩ := hx
      refine ⟨xor (f a) (g a), ?_⟩
      intro x
      have e := congrFun (congrFun eq x) a
      unfold obstruction at e
      revert e
      cases f x <;> cases g x <;> cases f a <;> cases g a <;> decide
    · exact ⟨false, fun x => absurd ⟨x⟩ hx⟩
  · rintro ⟨b,h⟩
    funext x y
    unfold obstruction
    rw [h x,h y]
    cases b <;> cases f x <;> cases f y <;> rfl

def mismatch (f g : X → Bool) (xs : List X) : Nat :=
  (xs.filter (fun x => xor (f x) (g x))).length

theorem complementary_cost (f g : X → Bool) (xs : List X) :
    mismatch f g xs + mismatch f (fun x => !(g x)) xs = xs.length := by
  induction xs with
  | nil => rfl
  | cons t ts ih =>
    unfold mismatch at *
    dsimp only at ih
    cases hf : f t <;> cases hg : g t <;>
      simp only [List.filter_cons, hf, hg, Bool.not_true, Bool.not_false,
        Bool.false_xor, Bool.true_xor, ↓reduceIte, Bool.false_eq_true,
        Bool.not_false, Bool.not_true, List.length_cons] <;> omega

theorem least_cost (f g : X → Bool) (xs : List X) (K : Nat) :
    (∃ h, obstruction h = obstruction g ∧ mismatch f h xs ≤ K) ↔
    min (mismatch f g xs) (xs.length - mismatch f g xs) ≤ K := by
  have cost := complementary_cost f g xs
  constructor
  · rintro ⟨h,eq,bound⟩
    obtain ⟨b,eb⟩ := (same_obstruction g h).mp eq.symm
    cases b
    · have e : h = g := funext fun x => by simp [eb]
      rw [e] at bound
      omega
    · have e : h = fun x => !(g x) := funext fun x => by simp [eb]
      rw [e] at bound
      omega
  · intro le
    by_cases low : mismatch f g xs ≤ K
    · exact ⟨g, rfl, low⟩
    · refine ⟨fun x => !(g x), ?_, by omega⟩
      exact ((same_obstruction _ _).mpr ⟨true, by simp⟩).symm

end Reading

inductive Tree where
  | unit
  | join (left right : Tree)
namespace Tree
def ways : Tree → Nat
  | .unit => 1
  | .join x y => ways x + ways y
def merges : Tree → Nat
  | .unit => 0
  | .join x y => merges x + merges y + 1

def commonDepth : Tree → Nat → Prop
  | .unit, d => d = 0
  | .join _ _, 0 => False
  | .join x y, d+1 => commonDepth x d ∧ commonDepth y d

theorem merges_count (t : Tree) : merges t + 1 = ways t := by
  induction t with
  | unit => rfl
  | join x y ih ik => simp only [merges, ways]; omega

theorem depth_count (t : Tree) (d : Nat) (h : commonDepth t d) :
    ways t = 2^d := by
  induction t generalizing d with
  | unit => simp only [commonDepth] at h; subst d; rfl
  | join x y ih ik =>
    cases d with
    | zero => exact False.elim h
    | succ d =>
      simp only [commonDepth] at h
      rw [ways, ih _ h.1, ik _ h.2, Nat.pow_succ]
      omega

theorem common_not_automatic :
    ∃ t : Tree, ways t = 3 ∧ merges t = 2 ∧ ∀ d, ¬ commonDepth t d := by
  refine ⟨.join .unit (.join .unit .unit),rfl,rfl,?_⟩
  intro d h
  cases d with
  | zero => exact h
  | succ d =>
    simp only [commonDepth] at h
    have e := h.1
    subst d
    exact h.2

end Tree

end R2D.A233

namespace R2D.A233

/-- A cut in a sequence that changes each position exactly once.
The indices are assigned in visiting order, with arbitrary initial marks. -/
def changed {n : Nat} (f : Fin n → Bool) (k : Nat) (i : Fin n) :=
  xor (f i) (decide (i.val < k))

theorem first_full_return {n : Nat} (f : Fin n → Bool) {k : Nat} (pos : 0 < k)
    (within : k ≤ n) : obstruction f = obstruction (changed f k) ↔ k = n := by
  rw [same_obstruction]
  constructor
  · rintro ⟨b,h⟩
    apply Classical.byContradiction
    intro e
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨k,by omega⟩
    have hi := h i
    have hj := h j
    have lt : i.val < k := pos
    have ge : ¬ j.val < k := Nat.lt_irrefl k
    simp only [changed, decide_eq_true lt, decide_eq_false ge] at hi hj
    revert hi hj
    cases b <;> cases f i <;> cases f j <;> decide
  · rintro rfl
    exact ⟨true,fun i => by simp only [changed, decide_eq_true i.isLt]⟩

/-- What is used from a binary obstruction map, with its domain, actual
classes, addition law and lift criterion all left as explicit hypotheses. -/
theorem binary_obstruction {D B : Type} [Add D] [Add B] [Zero B]
    (δ : D → B) (lift : D → Prop)
    (exactness : ∀ s, lift s ↔ δ s = 0)
    (linear : ∀ u v, δ (u+v) = δ u + δ v)
    (binary : ∀ x y : B, x+y=0 ↔ x=y) (u v : D) :
    (lift (u+v) ↔ δ u = δ v) ∧ (lift (u+v) → (lift u ↔ lift v)) := by
  have eq : lift (u+v) ↔ δ u = δ v := by rw [exactness, linear, binary]
  exact ⟨eq, fun h => by rw [exactness, exactness, eq.mp h]⟩

/-- In a transition the new number of permitted pairs plus all losses
equals the old number plus all gains. Summing over a path telescopes. -/
inductive Path : Nat → Nat → Nat → Nat → Prop where
  | stay (a : Nat) : Path a a 0 0
  | append {a b c g r u v : Nat} (prior : Path a b g r)
      (balance : c+v=b+u) : Path a c (g+u) (r+v)

theorem path_balance {a b g r : Nat} (h : Path a b g r) : b+r=a+g := by
  induction h with
  | stay => rfl
  | append _ _ ih => omega

theorem path_minimum {a b g r : Nat} (h : Path a b g r) (inc : a ≤ b) :
    g+r=b-a+2*r ∧ (g+r=b-a ↔ r=0) := by
  have := path_balance h
  omega

end R2D.A233
