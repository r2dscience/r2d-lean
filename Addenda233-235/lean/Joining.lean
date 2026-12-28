/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 235. Joining changes and turning the origin

The record of a beginning is its row of answers over all endings in the
group of allowed changes. The terminal answer may have an arbitrary type.
The last section uses only a cyclic action and one fixed record.
-/

namespace R2D.A235.Join

section Changes
variable {G A : Type} [Zero G] [Add G] [Neg G]

/-- The laws needed on changes. No group operation is needed on answers. -/
structure Abelian (G : Type) [Zero G] [Add G] [Neg G] : Prop where
  assoc : ∀ x y z : G, (x+y)+z = x+(y+z)
  comm : ∀ x y : G, x+y = y+x
  zero : ∀ x : G, 0+x = x
  inverse : ∀ x : G, x + -x = 0

def row (T : G → A) (x t : G) := T (x+t)

def Period (T : G → A) (u : G) : Prop := ∀ t, T (u+t) = T t

def Joint (T : G → A) (S : G → G) : Prop := ∀ x t, T (S x + S t) = T (x+t)

def Independent (T : G → A) (S : G → G) : Prop := ∀ x t, T (S x + t) = T (x+t)

variable (L : Abelian G) {T : G → A} {S : G → G} {x y u v : G}

include L in
theorem translate (e : row T x = row T y) (z : G) :
    row T (x+z) = row T (y+z) := by
  funext t
  rw [row,row,L.assoc,L.assoc]
  exact congrFun e (z+t)

include L in
theorem add_rows (e : row T x = row T y) (f : row T u = row T v) :
    row T (x+u) = row T (y+v) := by
  have h := translate L f y
  rw [L.comm u y,L.comm v y] at h
  exact (translate L e u).trans h

include L in
theorem cancel (a b : G) : (a+b) + -b = a := by
  rw [L.assoc, L.inverse, L.comm a, L.zero]

include L in
theorem neg_rows (e : row T x = row T y) : row T (-x) = row T (-y) := by
  have h := translate L (translate L e (-x)) (-y)
  rw [L.inverse, L.zero, L.comm y (-x), cancel L] at h
  exact h.symm

include L in
theorem period_iff_zero (T : G → A) (u : G) :
    Period T u ↔ row T u = row T 0 := by
  simp only [Period, funext_iff, row, L.zero]

include L in
theorem period_group (T : G → A) :
    Period T 0 ∧ (∀ a b, Period T a → Period T b → Period T (a+b)) ∧
    (∀ a, Period T a → Period T (-a)) := by
  simp only [period_iff_zero L]
  refine ⟨True.intro,?_,?_⟩
  · intro a b h k
    rw [add_rows L h k,L.zero]
  · intro a h
    have z : -(0 : G) = 0 := by rw [← L.zero (-0), L.inverse]
    rw [neg_rows L h,z]

include L in
theorem row_iff_period (T : G → A) (x y : G) :
    row T x = row T y ↔ Period T (x + -y) := by
  rw [period_iff_zero L]
  constructor
  · intro h
    rw [translate L h (-y),L.inverse]
  · intro h
    have e := translate L h y
    rw [L.assoc,L.comm (-y),L.inverse,L.comm x,L.zero,L.zero] at e
    exact e

omit [Zero G] [Neg G] in
/-- A common turn preserves equalities if every ending can be turned back. -/
theorem joint_stable (all : ∀ t, ∃ z, S z = t) (j : Joint T S)
    (e : row T x = row T y) : row T (S x) = row T (S y) := by
  funext t
  obtain ⟨z,rfl⟩ := all t
  exact (j x z).trans ((congrFun e z).trans (j y z).symm)

omit [Zero G] [Neg G] in
theorem joint_reflects (j : Joint T S) (e : row T (S x) = row T (S y)) :
    row T x = row T y := by
  funext t
  exact (j x t).symm.trans ((congrFun e (S t)).trans (j y t))

include L in
theorem independent_joint (h : Independent T S) : Joint T S := by
  intro a b
  rw [h,L.comm a,h,L.comm b]

include L in
theorem independent_iff (T : G → A) (S : G → G) :
    Independent T S ↔ ∀ a, Period T (a + -(S a)) := by
  simp only [← row_iff_period L]
  exact ⟨fun h a => (funext (h a)).symm, fun h a t => congrFun (h a).symm t⟩

end Changes


/-- Reversing both signs preserves the zero test. Reversing just the first
one can destroy it. -/
theorem strict_example :
    Joint (fun x : Int => x = 0) Neg.neg ∧
    ¬ Independent (fun x : Int => x = 0) Neg.neg := by
  constructor
  · intro x t
    apply propext
    change (-x + -t = 0) ↔ (x + t = 0)
    omega
  · intro h
    have e := h 1 (-1)
    change (-1 + -1 = (0 : Int)) = (1 + -1 = (0 : Int)) at e
    exact (by decide : ¬ (-1 + -1 = (0 : Int))) (e.mpr (by decide))

section Orbit
variable {G A : Type} {S : G → G} {R : G → A}

def step (S : G → G) : Nat → G → G
  | 0, x => x
  | k+1, x => S (step S k x)

def Stable (R : G → A) (S : G → G) : Prop :=
  ∀ a b, R a = R b → R (S a) = R (S b)

theorem step_add (S : G → G) (a b : Nat) (x : G) :
    step S (a+b) x = step S a (step S b x) := by
  induction a with
  | zero => rw [Nat.zero_add,step]
  | succ a ih => rw [Nat.succ_add,step,ih,step]

theorem step_eq (st : Stable R S) {x y : G} (e : R x = R y) (n : Nat) :
    R (step S n x) = R (step S n y) := by
  induction n with
  | zero => exact e
  | succ n ih => exact st _ _ ih

theorem step_cancel {N : Nat} (pos : 0 < N) (cyc : ∀ z, step S N z = z)
    (st : Stable R S) {x y : G} (n : Nat) (e : R (step S n x) = R (step S n y)) :
    R x = R y := by
  induction n with
  | zero => exact e
  | succ n ih =>
    apply ih
    have h := step_eq st e (N-1)
    rw [← step_add, ← step_add, show N-1+(n+1)=N+n by omega, step_add,step_add,cyc,cyc] at h
    exact h

theorem first_return {x : G} (st : Stable R S) (D : Nat)
    (hd : 0 < D) (ret : R (step S D x) = R x) :
    ∃ d, 0 < d ∧ d ≤ D ∧ R (step S d x) = R x ∧
      ∀ n, R (step S n x) = R x → d ∣ n := by
  induction D using Nat.strongRecOn with
  | ind D ih =>
    by_cases all : ∀ n, R (step S n x) = R x → D ∣ n
    · exact ⟨D,hd,Nat.le_refl D,ret,all⟩
    have hit : ∃ n, R (step S n x) = R x ∧ ¬ D ∣ n := by
      apply Classical.byContradiction
      intro no
      exact all (fun n e => Classical.byContradiction (fun f => no ⟨n,e,f⟩))
    obtain ⟨n,en,nd⟩ := hit
    have drop (m : Nat) : R (step S (m*D) x) = R x := by
      induction m with
      | zero => rw [Nat.zero_mul,step]
      | succ m hm =>
        rw [Nat.succ_mul,step_add]
        exact (step_eq st ret _).trans hm
    have r : R (step S (n%D) x) = R x := by
      have e := step_eq st (drop (n/D)) (n%D)
      rw [← step_add,Nat.mul_comm (n/D),Nat.mod_add_div] at e
      exact e.symm.trans en
    have lt := Nat.mod_lt n hd
    have nz : n%D ≠ 0 := fun eq => nd (Nat.dvd_of_mod_eq_zero eq)
    obtain ⟨d,h,h',h'',u⟩ := ih _ lt (by omega) r
    exact ⟨d,h,by omega,h'',u⟩

theorem small_divisor {p d : Nat} (hp : ∀ c, c ∣ p → c = 1 ∨ c = p)
    (k : Nat) (hd : d ∣ p^k) (lt : d < p) : d = 1 := by
  induction k generalizing d with
  | zero => rw [Nat.pow_zero] at hd; exact Nat.eq_one_of_dvd_one hd
  | succ k ih =>
    rw [Nat.pow_succ] at hd
    obtain ⟨a,b,ha,hb,he⟩ := Nat.dvd_mul.mp hd
    rcases hp b hb with h | h
    · rw [h,Nat.mul_one] at he
      subst a
      exact ih ha lt
    · have hpos : 0 < d := Nat.pos_of_dvd_of_pos hd (Nat.pow_succ p k ▸ Nat.pow_pos (by omega))
      have ble : b ≤ d := Nat.le_of_dvd hpos (by rw [← he]; exact Nat.dvd_mul_left _ _)
      omega


theorem orbit_sep {n p : Nat} (f : Nat → A) (moved : f 0 ≠ f 1)
    (st : ∀ i j, f i = f j → f (i+1) = f (j+1))
    (cyc : ∀ i, f (i+n) = f i) (hn : 1 < n)
    (bound : ∀ d, d ∣ n → 1 < d → p ≤ d)
    (i j : Fin p) (e : f i.val = f j.val) : i = j := by
  have ss : Stable f Nat.succ := st
  have he (m x : Nat) : step Nat.succ m x = x+m := by
    induction m with
    | zero => rfl
    | succ m ih => rw [step,ih]; rfl
  have lt (a b : Fin p) (h : f a.val = f b.val) (l : a.val < b.val) : False := by
    let D := b.val - a.val
    have q := step_eq ss h (n-a.val)
    have pn : p ≤ n := bound n (Nat.dvd_refl _) hn
    rw [he,he,show a.val + (n-a.val)=0+n by omega,
      show b.val+(n-a.val)=D+n by omega,cyc,cyc] at q
    have r : f (step Nat.succ D 0) = f 0 := by rw [he,Nat.zero_add,q]
    obtain ⟨d,dp,le,ret,div⟩ := first_return ss D (by unfold D; omega) r
    have dn := div n (by rw [he,cyc])
    have dn1 : d ≠ 1 := by
      intro e'
      rw [e'] at ret
      exact moved ret.symm
    have big := bound d dn (by omega)
    unfold D at le
    omega
  apply Fin.ext
  exact Nat.le_antisymm (Nat.le_of_not_gt (lt j i e.symm)) (Nat.le_of_not_gt (lt i j e))

/-- Any moved record yields p distinct translates and a separate fixed
record. The witnesses are actual inputs. Taking R = row T gives the bound
for a jointly invariant test with a fixed zero change. -/
theorem moved_rows {p k : Nat} (pp : 1 < p) (hp : ∀ c, c ∣ p → c = 1 ∨ c = p)
    (cyc : ∀ y, step S (p^(k+1)) y = y) (st : Stable R S)
    (z : G) (fix : S z = z) (x : G) (moved : R x ≠ R (S x)) :
    ∃ tests : Fin (p+1) → G, ∀ i j, R (tests i) = R (tests j) → i = j := by
  have hn : 1 < p^(k+1) :=
    Nat.lt_of_lt_of_le pp (Nat.le_of_dvd (Nat.pow_pos (by omega))
      (by rw [Nat.pow_succ]; exact Nat.dvd_mul_left _ _))
  have bound : ∀ d, d ∣ p^(k+1) → 1 < d → p ≤ d := by
    intro d hd gt
    apply Nat.le_of_not_gt
    intro lt
    have := small_divisor hp (k+1) hd lt
    omega
  let f := fun i => R (step S i x)
  have sep := orbit_sep f moved (fun _ _ h => st _ _ h)
    (fun i => by unfold f; rw [step_add,cyc]) hn bound
  have free (i : Nat) : R z ≠ R (step S i x) := by
    intro e
    have eq : step S i z = z := by
      clear e
      induction i with
      | zero => rfl
      | succ i ih => rw [step,ih,fix]
    have h := step_cancel (by omega : 0 < p^(k+1)) cyc st i
      (show R (step S i z) = R (step S i x) by rw [eq,e])
    have h' := st _ _ h
    rw [fix] at h'
    exact moved (h.symm.trans h')
  let tests := Fin.cases (motive := fun _ : Fin (p+1) => G) z (fun i => step S i.val x)
  refine ⟨tests, ?_⟩
  intro i j e
  cases i using Fin.cases <;> cases j using Fin.cases
  · rfl
  · exact False.elim (free _ e)
  · exact False.elim (free _ e.symm)
  · exact congrArg Fin.succ (sep _ _ e)

end Orbit
end R2D.A235.Join
