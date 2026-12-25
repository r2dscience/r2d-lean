import R2D209.Winding

/-! # Winding in real lifts of the two overlapping phase charts
Here all continuous phases are lifted to real turns along the equator.
The two changes of origin extend over disks, so they return with zero winding.
-/
namespace R2D209.Charts
noncomputable section
set_option autoImplicit false

theorem ordered {f : ℝ → ℝ} (hc : Continuous f)
    (hz : ∀ t, ∃ n : ℤ, f t = n) (s t : ℝ) : f t ≤ f s := by
  obtain ⟨a,ha⟩ := hz s
  obtain ⟨b,hb⟩ := hz t
  by_contra! h
  have ab : a < b := by exact_mod_cast (show (a:ℝ)<b by rwa [← ha,← hb])
  have k : (a:ℝ)+1 ≤ b := by exact_mod_cast (show a+1≤b by omega)
  obtain ⟨u,hu⟩ := intermediate_value_univ s t hc
    (show (a:ℝ)+1/2 ∈ Set.Icc (f s) (f t) from ⟨by linarith,by linarith⟩)
  obtain ⟨c,hc'⟩ := hz u
  have ac : a < c := by exact_mod_cast (show (a:ℝ)<c by linarith)
  have ca : c < a+1 := by exact_mod_cast (show (c:ℝ)<a+1 by linarith)
  omega

theorem constant {f : ℝ → ℝ} (hc : Continuous f)
    (hz : ∀ t, ∃ n : ℤ, f t = n) (s t : ℝ) : f t = f s :=
  le_antisymm (ordered hc hz s t) (ordered hc hz t s)

def Compatible (r l : ℤ) : Prop :=
  ∃ L a b : ℝ → ℝ, Continuous L ∧ Continuous a ∧ Continuous b ∧
    L 1 - L 0 = l ∧ a 1 = a 0 ∧ b 1 = b 0 ∧
    ∀ t, ∃ n : ℤ, r*L t + a t - b t - 2*t = n

theorem degree_iff (r l : ℤ) : Compatible r l ↔ r*l=2 := by
  constructor
  · rintro ⟨L,a,b,hl,ha,hb,el,ea,eb,eq⟩
    have he := constant (f:=fun t => (r:ℝ)*L t + a t - b t - 2*t)
      ((((continuous_const.mul hl).add ha).sub hb).sub (continuous_const.mul continuous_id)) eq 0 1
    have hr : (r:ℝ)*(l:ℝ) = 2 := by
      rw [← el]
      linear_combination he - ea + eb
    exact_mod_cast hr
  · intro h
    have hr : (r:ℝ)*(l:ℝ)=2 := by exact_mod_cast h
    refine ⟨fun t => l*t,fun _ => 0,fun _ => 0,continuous_const.mul continuous_id,
      continuous_const,continuous_const,by simp,rfl,rfl,?_⟩
    intro t
    exact ⟨0,by simp [← mul_assoc,hr]⟩

theorem choices (r l : ℤ) (hr : 0 < r) :
    Compatible r l ↔ (r=1 ∧ l=2) ∨ (r=2 ∧ l=1) :=
  (degree_iff r l).trans (Winding.degrees r l hr)

theorem select_hopf (r l : ℤ) (hr : 1 < r) (hc : Compatible r l) :
    r=2 ∧ l=1 :=
  Winding.unique_refinement hr ((degree_iff _ _).mp hc)

end
end R2D209.Charts
