import R2D204.Bridge

/-!
# One unresolved distinction in two ordered reports

A complete reading at positive total m is the vector p = m n together
with m. At equal totals, unequal vectors mean unequal directions.
-/
noncomputable section
namespace R2D204.Distinction
open Complex R2D204.Hopf195

def split (m d : ℝ) := ((m+d)/2, (m-d)/2)

def report (s r m : ℝ) (p : ℂ × ℝ) :=
  (split m p.2, split m (s * p.1.re + r * p.2))

def OnShell (m : ℝ) (p : ℂ × ℝ) : Prop := normSq p.1 + p.2^2 = m^2

theorem split_eq {m d n e : ℝ} (h : split m d = split n e) : m = n ∧ d = e := by
  simp only [split, Prod.mk.injEq] at h
  constructor <;> linarith [h.1, h.2]

theorem fixed_coordinates {s r m n : ℝ} {p q : ℂ × ℝ} (hs : 0 < s)
    (h : report s r m p = report s r n q) :
    m = n ∧ p.1.re = q.1.re ∧ p.2 = q.2 := by
  simp only [report, Prod.mk.injEq] at h
  obtain ⟨hm,hz⟩ := split_eq h.1
  have h₂ := (split_eq h.2).2
  rw [hz] at h₂
  exact ⟨hm, mul_left_cancel₀ hs.ne' (add_right_cancel h₂), hz⟩

/-- A fiber has at most two complete readings, related by reflection. -/
theorem equal_or_reflected {s r m n : ℝ} {p q : ℂ × ℝ} (hs : 0 < s)
    (hp : OnShell m p) (hq : OnShell n q) (h : report s r m p = report s r n q) :
    p = q ∨ p = Bridge.reflect q := by
  obtain ⟨hm,hx,hz⟩ := fixed_coordinates hs h
  simp only [OnShell, normSq_apply] at hp hq
  rw [hm,hx,hz] at hp
  have hsq : p.1.im ^ 2 = q.1.im ^ 2 := by linarith
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hsq with he | he
  · exact Or.inl (Prod.ext (Complex.ext hx he) hz)
  · right
    refine Prod.ext ?_ ?_
    · apply Complex.ext <;> simp [Bridge.reflect, hx, he]
    · exact hz

theorem opposite {s r m n : ℝ} {p q : ℂ × ℝ} (hs : 0 < s)
    (hp : OnShell m p) (hq : OnShell n q) (h : report s r m p = report s r n q)
    (hd : p ≠ q) : p.1.im = -q.1.im ∧ p.1.im ≠ 0 := by
  have hr := (equal_or_reflected hs hp hq h).resolve_left hd
  have hy : p.1.im = -q.1.im := by rw [hr]; rfl
  obtain ⟨_,hx,hz⟩ := fixed_coordinates hs h
  exact ⟨hy,fun h0 => hd (Prod.ext (Complex.ext hx (by linarith)) hz)⟩

theorem third_separates {s r m n : ℝ} {p q : ℂ × ℝ} (hs : 0 < s)
    (hp : OnShell m p) (hq : OnShell n q) (h : report s r m p = report s r n q)
    (hd : p ≠ q) : split m p.1.im ≠ split n q.1.im := by
  intro he
  obtain ⟨hy, h0⟩ := opposite hs hp hq h hd
  exact h0 (by linarith [(split_eq he).2])

variable {G : Type*} {M : G → ℝ} {F : G → ℂ × ℝ} {s r : ℝ}

def Unresolved (s r : ℝ) (M : G → ℝ) (F : G → ℂ × ℝ) : Prop :=
  ∃ g h, 0 < M g ∧ 0 < M h ∧
    report s r (M g) (F g) = report s r (M h) (F h) ∧ F g ≠ F h

def TwoSides (F : G → ℂ × ℝ) : Prop :=
  (∃ g, 0 < (F g).1.im) ∧ (∃ h, (F h).1.im < 0)

/-- Directions may occur at different positive totals. -/
def Full (M : G → ℝ) (F : G → ℂ × ℝ) : Prop :=
  ∀ p : ℂ × ℝ, UnitTarget p →
    ∃ g, 0 < M g ∧ F g = ((M g : ℂ) * p.1, M g * p.2)

def UnitFull (M : G → ℝ) (F : G → ℂ × ℝ) : Prop :=
  ∀ p : ℂ × ℝ, UnitTarget p → ∃ g, M g = 1 ∧ F g = p

theorem unresolved_two_sides (hs : 0 < s) (hF : ∀ x, OnShell (M x) (F x))
    (h : Unresolved s r M F) : TwoSides F := by
  obtain ⟨g,k,_,_,he,hd⟩ := h
  obtain ⟨hy,hn⟩ := opposite hs (hF g) (hF k) he hd
  rcases lt_or_gt_of_ne hn with hl | hl
  · exact ⟨⟨k,by linarith⟩,⟨g,hl⟩⟩
  · exact ⟨⟨g,hl⟩,⟨k,by linarith⟩⟩

theorem full_two_sides (h : Full M F) : TwoSides F := by
  obtain ⟨g,hm,hg⟩ := h (I,0) (by norm_num [UnitTarget, normSq_apply])
  obtain ⟨k,hn,hk⟩ := h (-I,0) (by norm_num [UnitTarget, normSq_apply])
  exact ⟨⟨g, by simpa [hg] using hm⟩,⟨k, by simpa [hk] using hn⟩⟩

theorem unit_full (h : UnitFull M F) : Full M F := by
  intro p hp
  obtain ⟨g,hm,hg⟩ := h p hp
  exact ⟨g,by rw [hm]; norm_num,by simp [hm,hg]⟩

/-- The two normal directions at total one give identical in-plane reports. -/
theorem unit_unresolved (s r : ℝ) (h : UnitFull M F) : Unresolved s r M F := by
  obtain ⟨g,hm,hg⟩ := h (I,0) (by norm_num [UnitTarget, normSq_apply])
  obtain ⟨k,hn,hk⟩ := h (-I,0) (by norm_num [UnitTarget, normSq_apply])
  refine ⟨g,k,by rw [hm]; norm_num,by rw [hn]; norm_num,?_,?_⟩
  · simp [hm,hn,hg,hk,report]
  · rw [hg,hk]
    intro he
    have hh := congrArg (fun p : ℂ × ℝ => p.1.im) he
    norm_num at hh

theorem folded_no_witness (hs : 0 < s) (hF : ∀ x, OnShell (M x) (F x))
    (hn : ∀ x, 0 ≤ (F x).1.im) : ¬ Unresolved s r M F := by
  intro h
  obtain ⟨k,hk⟩ := (unresolved_two_sides hs hF h).2
  exact not_lt_of_ge (hn k) hk

end R2D204.Distinction
