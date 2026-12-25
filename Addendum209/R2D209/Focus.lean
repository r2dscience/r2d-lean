import R2D209.Hopf
import Mathlib.Tactic.LinearCombination

/-! # What can three focus readings recover?
A sample position is in units of the semimajor axis. q advances eccentric
anomaly. Multiplying by q turns the comparison into a quadratic polynomial.
-/
namespace R2D209.Focus
open Complex R2D209.Hopf
open scoped ComplexConjugate
noncomputable section
set_option autoImplicit false

def pos (A B q : ℂ) := A^2*q + 2*A*conj B + (conj B)^2*conj q

theorem zero_mark (A B : ℂ) : pos A B 1 = (A+conj B)^2 := by
  rw [pos,map_one]
  ring

theorem advanced (A B t : ℂ) (ht : normSq t = 1) :
    (t*A + conj (t*B))^2 = pos A B (t^2) := by
  have h : t * conj t = 1 := by rw [mul_conj,ht,ofReal_one]
  rw [pos,map_mul,map_pow]
  linear_combination 2*A*conj B*h

theorem indistinguishable (A B q : ℂ) :
    pos (-A) (-B) q = pos A B q := by simp [pos]

theorem phase_form (r s : ℝ) (x y : ℂ) (hx : normSq x = 1) (hy : normSq y = 1) :
    pos (r*x) (-s*y) 1 = x*conj y *
      ((r:ℂ)^2*(x*y) + (s:ℂ)^2*conj (x*y) - 2*r*s) := by
  have h : x*conj x = 1 := by rw [mul_conj,hx,ofReal_one]
  have k : y*conj y = 1 := by rw [mul_conj,hy,ofReal_one]
  rw [zero_mark]
  simp only [map_mul,map_neg,conj_ofReal]
  linear_combination -(s:ℂ)^2*(conj y)^2*h - (r:ℂ)^2*x^2*k

theorem ellipse (r s : ℝ) (m : ℂ) (h : r^2+s^2 = 1) :
    (r:ℂ)^2*m + (s:ℂ)^2*conj m - 2*r*s =
    ↑(m.re-2*r*s) + ↑((r^2-s^2)*m.im)*I := by
  apply Complex.ext <;> simp [pow_two] <;> first | ring1 | linear_combination m.re*h

theorem quadratic {a b c x y z : ℂ} (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z)
    (hx : a*x^2+b*x+c=0) (hy : a*y^2+b*y+c=0) (hz : a*z^2+b*z+c=0) :
    a=0 ∧ b=0 ∧ c=0 := by
  have h1 : a*(x+y)+b=0 := by
    apply (mul_eq_zero.mp (show (x-y)*(a*(x+y)+b)=0 by linear_combination hx-hy)).resolve_left
    exact sub_ne_zero.mpr hxy
  have h2 : a*(x+z)+b=0 := by
    apply (mul_eq_zero.mp (show (x-z)*(a*(x+z)+b)=0 by linear_combination hx-hz)).resolve_left
    exact sub_ne_zero.mpr hxz
  have a0 := (mul_eq_zero.mp (show a*(y-z)=0 by linear_combination h1-h2)).resolve_right
    (sub_ne_zero.mpr hyz)
  have b0 : b=0 := by simpa [a0] using h1
  exact ⟨a0,b0,by simpa [a0,b0] using hx⟩

variable {A B C D x y z : ℂ}

theorem clear (hx : normSq x = 1) (h : pos C D x = pos A B x) :
    (C^2-A^2)*x^2+(2*C*conj D-2*A*conj B)*x+((conj D)^2-(conj B)^2)=0 := by
  have k : x*conj x=1 := by rw [mul_conj,hx,ofReal_one]
  unfold pos at h
  linear_combination x*h - ((conj D)^2-(conj B)^2)*k

theorem three (h : UnitPair A B) (k : UnitPair C D)
    (hx : normSq x = 1) (hy : normSq y = 1) (hz : normSq z = 1)
    (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    (pos C D x = pos A B x ∧ pos C D y = pos A B y ∧ pos C D z = pos A B z)
      ↔ marked C D = marked A B := by
  constructor
  · rintro ⟨ex,ey,ez⟩
    obtain ⟨ha,hb,hc⟩ := quadratic hxy hxz hyz (clear hx ex) (clear hy ey) (clear hz ez)
    have a := sub_eq_zero.mp ha
    have b : D^2=B^2 := by
      simpa only [map_pow,conj_conj] using congrArg (starRingEnd ℂ) (sub_eq_zero.mp hc)
    have na : normSq C = normSq A := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp a with e|e <;> simp [e]
    have nb : normSq D = normSq B := by
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp b with e|e <;> simp [e]
    simp only [marked,label,Prod.mk.injEq]
    exact ⟨⟨by linear_combination -hb, by rw [na,nb]⟩,a,b⟩
  · intro e
    rcases (same_marked h k).mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact ⟨rfl,rfl,rfl⟩
    · exact ⟨indistinguishable _ _ _,indistinguishable _ _ _,indistinguishable _ _ _⟩

/-- Two symmetric samples. Interchanging the two shares reverses circulation. -/
theorem two (r s : ℝ) (h : r^2+s^2=1) (hne : r^2 ≠ s^2)
    (x : ℂ) (hx : x.re = 2*r*s) :
    UnitPair (r:ℂ) (-(s:ℂ)) ∧ UnitPair (I*s) (I*r) ∧
    marked (I*s) (I*r) ≠ marked (r:ℂ) (-(s:ℂ)) ∧
    pos (I*s) (I*r) x = pos (r:ℂ) (-(s:ℂ)) x ∧
    pos (I*s) (I*r) (conj x) = pos (r:ℂ) (-(s:ℂ)) (conj x) := by
  have e (q : ℂ) (hq : q.re=2*r*s) :
      pos (I*s) (I*r) q = pos (r:ℂ) (-(s:ℂ)) q := by
    simp only [pos,map_mul,map_neg,conj_ofReal,conj_I,mul_pow,I_sq,neg_sq]
    have hsum := add_conj q
    rw [hq] at hsum
    push_cast at hsum
    have h' : (r:ℂ)^2+(s:ℂ)^2=1 := by exact_mod_cast h
    linear_combination -(q+conj q)*h' - hsum - 2*(s:ℂ)*r*I_sq
  refine ⟨?_,?_,?_,e x hx,e _ (by rw [conj_re,hx])⟩
  · simp [UnitPair,normSq_ofReal]
    nlinarith
  · simp [UnitPair,normSq_ofReal]
    nlinarith
  · intro eq
    have eq' := congrArg (fun p : (ℂ × ℝ) × ℂ × ℂ => p.1.2) eq
    simp [marked,label,normSq_ofReal] at eq'
    apply hne
    nlinarith

end
end R2D209.Focus
