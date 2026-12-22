import Mathlib.Data.Real.Basic
import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Tactic.Linarith

namespace R2DFormalGen

/- A rule specifies a finite relation of permitted joint sign readings.
   A mask is the current set of readings for one variable.
   The checker does not accept marginal counts as an enclosing relation. -/
abbrev Mask := List Nat
abbrev Env := Nat → Mask
structure Rule where
  vars : List Nat
  rows : List (List Nat)
deriving Repr
structure Step where
  rule : Rule
  target : Nat
deriving Repr

def admits (r : Rule) (s : Nat → Nat) : Prop :=
  r.vars.map s ∈ r.rows

def fits (e : Env) (r : Rule) (row : List Nat) : Bool :=
  (r.vars.zip row).all (fun p => (e p.1).contains p.2)

def support (e : Env) (r : Rule) (v a : Nat) : Bool :=
  r.rows.any (fun row => fits e r row && (r.vars.zip row).contains (v,a))

def narrow (e : Env) (st : Step) : Mask :=
  if st.target ∈ st.rule.vars then
    (e st.target).filter (support e st.rule st.target)
  else e st.target

def step (e : Env) (st : Step) : Env :=
  let m := narrow e st
  fun v => if v = st.target then m else e v

def replay : List Step → Env → Env
  | [], e => e
  | st :: rest, e => replay rest (step e st)

def initial : Env := fun _ => [0,1,2]
def rejected (cert : List Step) (v : Nat) : Bool :=
  (replay cert initial v).isEmpty

theorem zip_map_fits (vs : List Nat) (s : Nat → Nat) (e : Env)
    (h : ∀ v, s v ∈ e v) :
    (vs.zip (vs.map s)).all (fun p => (e p.1).contains p.2) = true := by
  induction vs with
  | nil => rfl
  | cons v vs ih =>
    rw [List.map_cons, List.zip_cons_cons, List.all_cons, ih]
    simp [h v]

theorem zip_map_mem (vs : List Nat) (s : Nat → Nat) (v : Nat) (h : v ∈ vs) :
    (v,s v) ∈ vs.zip (vs.map s) := by
  induction vs with
  | nil => simp at h
  | cons a as ih =>
    simp only [List.mem_cons] at h
    rcases h with rfl | h
    · simp
    · simp [ih h]

theorem step_sound (e : Env) (st : Step) (s : Nat → Nat)
    (h : ∀ v, s v ∈ e v) (hr : admits st.rule s) :
    ∀ v, s v ∈ step e st v := by
  intro v
  by_cases hv : v = st.target
  · subst v
    simp only [step, if_pos rfl]
    unfold narrow
    split
    · rename_i hin
      apply List.mem_filter.mpr
      refine ⟨h _, ?_⟩
      unfold support
      apply List.any_eq_true.mpr
      refine ⟨st.rule.vars.map s, hr, ?_⟩
      simp only [Bool.and_eq_true]
      refine ⟨?_, ?_⟩
      · exact zip_map_fits _ _ _ h
      · simpa using zip_map_mem st.rule.vars s st.target hin
    · exact h _
  · simp [step, hv, h]

theorem replay_sound (cert : List Step) (e : Env) (s : Nat → Nat)
    (h : ∀ v, s v ∈ e v) (hr : ∀ st ∈ cert, admits st.rule s) :
    ∀ v, s v ∈ replay cert e v := by
  induction cert generalizing e with
  | nil => exact h
  | cons st rest ih =>
    apply ih (step e st) (step_sound e st s h (hr st (by simp)))
    intro t ht
    exact hr t (by simp [ht])

theorem exclusion_sound (cert : List Step) (v : Nat)
    (hc : rejected cert v = true) :
    ¬ ∃ s : Nat → Nat, (∀ v, s v ∈ initial v) ∧
      (∀ st ∈ cert, admits st.rule s) := by
  rintro ⟨s, h, hr⟩
  have hm := replay_sound cert initial s h hr v
  unfold rejected at hc
  have he : replay cert initial v = [] := List.isEmpty_iff.mp hc
  rw [he] at hm
  exact List.not_mem_nil hm

/- Real-valued sign semantics and exact elementary contradictions. -/
noncomputable def sgn (x : ℝ) : Nat := if x < 0 then 0 else if x = 0 then 1 else 2
theorem sgn_range (x : ℝ) : sgn x ∈ [0,1,2] := by
  unfold sgn
  split
  · decide
  · split <;> decide

theorem sgn_neg (x : ℝ) : sgn (-x) = 2 - sgn x := by
  rcases lt_trichotomy x 0 with hx | hx | hx
  · have h1 : ¬ -x < 0 := by linarith
    have h2 : -x ≠ 0 := by linarith
    simp [sgn, hx, h1, h2]
  · subst x
    simp [sgn]
  · have h1 : -x < 0 := by linarith
    simp [sgn, h1, not_lt_of_ge hx.le, ne_of_gt hx]

def addAllowed (a b c : Nat) : Prop :=
  if a = 1 then c = b else if b = 1 then c = a else if a = b then c = a else True

theorem sgn_add (x y : ℝ) : addAllowed (sgn x) (sgn y) (sgn (x+y)) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy
  · have h : x+y<0 := by linarith
    simp [addAllowed, sgn, hx, hy, h]
  · subst y
    simp [addAllowed, sgn, hx]
  · simp [addAllowed, sgn, hx, not_lt_of_ge hy.le, ne_of_gt hy]
  · subst x
    simp [addAllowed, sgn, hy]
  · subst x; subst y
    simp [addAllowed, sgn]
  · subst x
    simp [addAllowed, sgn, not_lt_of_ge hy.le, ne_of_gt hy]
  · simp [addAllowed, sgn, hy, not_lt_of_ge hx.le, ne_of_gt hx]
  · subst y
    simp [addAllowed, sgn, not_lt_of_ge hx.le, ne_of_gt hx]
  · have h : 0<x+y := by linarith
    simp [addAllowed, sgn, not_lt_of_ge hx.le, ne_of_gt hx,
      not_lt_of_ge hy.le, ne_of_gt hy, not_lt_of_ge h.le, ne_of_gt h]

def mulAllowed (a b c : Nat) : Prop :=
  c = (if a = 1 ∨ b = 1 then 1 else if a = b then 2 else 0)

theorem sgn_mul (x y : ℝ) : mulAllowed (sgn x) (sgn y) (sgn (x*y)) := by
  rcases lt_trichotomy x 0 with hx | hx | hx <;>
    rcases lt_trichotomy y 0 with hy | hy | hy
  · have h := mul_pos_of_neg_of_neg hx hy
    simp [mulAllowed, sgn, hx, hy, not_lt_of_ge h.le, ne_of_gt h]
  · subst y
    simp [mulAllowed, sgn, hx]
  · have h := mul_neg_of_neg_of_pos hx hy
    simp [mulAllowed, sgn, hx, not_lt_of_ge hy.le, ne_of_gt hy, h]
  · subst x
    simp [mulAllowed, sgn, hy]
  · subst x; subst y
    simp [mulAllowed, sgn]
  · subst x
    simp [mulAllowed, sgn, not_lt_of_ge hy.le, ne_of_gt hy]
  · have h := mul_neg_of_pos_of_neg hx hy
    simp [mulAllowed, sgn, hy, not_lt_of_ge hx.le, ne_of_gt hx, h]
  · subst y
    simp [mulAllowed, sgn, not_lt_of_ge hx.le, ne_of_gt hx]
  · have h := mul_pos hx hy
    simp [mulAllowed, sgn, not_lt_of_ge hx.le, ne_of_gt hx,
      not_lt_of_ge hy.le, ne_of_gt hy, not_lt_of_ge h.le, ne_of_gt h]

-- Division with a zero denominator deliberately allows every sign in the abstraction.
theorem sgn_div (x y : ℝ) :
    sgn y = 1 ∨ mulAllowed (sgn x) (sgn y) (sgn (x/y)) := by
  by_cases hy : y = 0
  · left
    simp [hy, sgn]
  · right
    have hi : sgn y⁻¹ = sgn y := by
      rcases lt_trichotomy y 0 with h | h | h
      · have g := inv_lt_zero.mpr h
        simp [sgn, h, g]
      · exact (hy h).elim
      · have g := inv_pos.mpr h
        simp [sgn, not_lt_of_ge h.le, ne_of_gt h, not_lt_of_ge g.le, ne_of_gt g]
    simpa only [div_eq_mul_inv, hi] using sgn_mul x y⁻¹

-- Actual contradiction motifs: no fitted constants or imported physical laws.
theorem paper_angle (Lw rho psi gamma : ℝ) (hL : 0<Lw) (hr : 0<rho)
    (hp : psi = -Lw/rho) (hg : gamma=psi) (hgamma : 0≤gamma) : False := by
  have hn : -Lw<0 := by linarith
  have h := div_neg_of_neg_of_pos hn hr
  rw [hp] at hg
  linarith

theorem positive_strain (eps epsf lambda : ℝ) (he : 0<eps)
    (hf : epsf=eps) (hl : lambda=epsf) (h : lambda≤0) : False := by linarith

theorem zero_damage (eps eps0 q a : ℝ) (h1 : eps≤0) (h2 : 0≤eps)
    (hq : q=(eps/eps0)^2) (ha : a=q) (hpos : 0<a) : False := by
  have he : eps=0 := le_antisymm h1 h2
  simp [he] at hq
  linarith

#print axioms exclusion_sound
#print axioms sgn_add
#print axioms sgn_mul
#print axioms sgn_div
#print axioms paper_angle
#print axioms positive_strain
#print axioms zero_damage

end R2DFormalGen
