import R2D204.ToPlane
import R2D204.Distinction
import R2D204.Angle

/-!
# The four equivalent conditions of Theorem 204.4

The starting point is the real comparison space of §§204.10–11. Its
dimension is arbitrary. The inputs express the two measured differences,
the shell relation and continuity of the remaining coordinate. No sign,
plane, orientation, sphere coverage or equal-total rescaling is assumed.
-/
noncomputable section
namespace R2D204.OneMore
open Complex R2D204.Distinction R2D204.Hopf195
open scoped RealInnerProductSpace

variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
variable {F : V × V → ℂ × ℝ}

def mass (p : V × V) : ℝ := ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2

/-- One real linear isometry used twice. Only the unit-shell formula
is required, with one choice of orientation for the whole sphere. -/
def HopfForm (F : V × V → ℂ × ℝ) : Prop :=
  ∃ e : ℂ ≃ₗᵢ[ℝ] V, ∃ f : ℂ × ℂ → ℂ × ℝ, Bridge.OrientedHopf f ∧
    ∀ z, UnitPair z → F (e z.1, e z.2) = f z

theorem hopf_unit_coverage (h : HopfForm F) : UnitFull mass F := by
  obtain ⟨e,f,hf,eq⟩ := h
  intro p hp
  obtain ⟨z,hz,hp'⟩ := Bridge.covers_of_hopf hf p hp
  refine ⟨(e z.1,e z.2),?_,(eq z hz).trans hp'⟩
  simpa only [mass, e.norm_map, Complex.sq_norm] using
    (show normSq z.1 + normSq z.2 = 1 from hz)

variable [FiniteDimensional ℝ V]

/-- There is no dimension or connectedness hypothesis on the determinant
regions here. Those are proved in High and Regions. -/
theorem signs_to_hopf
    (hx : ∀ a b : V, (F (a,b)).1.re = 2 * ⟪a,b⟫)
    (hz : ∀ a b : V, (F (a,b)).2 = ‖a‖^2 - ‖b‖^2)
    (hshell : ∀ z, OnShell (mass z) (F z))
    (hc : Continuous (fun z => (F z).1.im))
    (h : TwoSides F) : HopfForm F := by
  obtain ⟨e,he⟩ := ToPlane.hopf_of_two_sides hx hz
    (fun a b => hshell (a,b)) hc h.1 h.2
  exact ⟨e,_,he,fun _ _ => rfl⟩

/-- Theorem 204.4 after (204.26). The same equivalence holds for
any pair of reference coefficients with s positive. In particular it
applies to s = sqrt (1-r^2) when the references are unit and transverse. -/
theorem four_way {s : ℝ} (r : ℝ) (hs : 0 < s)
    (hx : ∀ a b : V, (F (a,b)).1.re = 2 * ⟪a,b⟫)
    (hz : ∀ a b : V, (F (a,b)).2 = ‖a‖^2 - ‖b‖^2)
    (hshell : ∀ z, OnShell (mass z) (F z))
    (hc : Continuous (fun z => (F z).1.im)) :
    (Unresolved s r mass F ↔ TwoSides F) ∧
    (TwoSides F ↔ HopfForm F) ∧
    (HopfForm F ↔ Full mass F) ∧
    (Full mass F ↔ UnitFull mass F) := by
  have a := signs_to_hopf hx hz hshell hc
  have b := fun h : TwoSides F => hopf_unit_coverage (a h)
  exact ⟨⟨unresolved_two_sides hs hshell, fun h => unit_unresolved s r (b h)⟩,
    ⟨a,fun h => full_two_sides (unit_full (hopf_unit_coverage h))⟩,
    ⟨fun h => unit_full (hopf_unit_coverage h),fun h => a (full_two_sides h)⟩,
    ⟨fun h => b (full_two_sides h),unit_full⟩⟩

/-- The oblique comparison in (204.25)–(204.26) suffices to derive X.
The result explicitly includes dimension two and equal-total coverage. -/
theorem one_more {t : ℝ} (ht : 0 < t)
    (hz : ∀ a b : V, (F (a,b)).2 = ‖a‖^2 - ‖b‖^2)
    (hw : ∀ a b : V, (1-t^2)*(F (a,b)).2 + 2*t*(F (a,b)).1.re =
      (‖a‖^2 + 2*t*⟪a,b⟫ + t^2*‖b‖^2) - (‖b‖^2 - 2*t*⟪a,b⟫ + t^2*‖a‖^2))
    (hshell : ∀ z, OnShell (mass z) (F z))
    (hc : Continuous (fun z => (F z).1.im))
    (h : Unresolved (2*t/(1+t^2)) ((1-t^2)/(1+t^2)) mass F) :
    Module.finrank ℝ V = 2 ∧ HopfForm F ∧ UnitFull mass F := by
  have hx := fun a b => Angle.recover_dot ht (hz a b) (hw a b)
  have ss : 0 < 2*t/(1+t^2) := by positivity
  have signs := unresolved_two_sides ss hshell h
  have hf := signs_to_hopf hx hz hshell hc signs
  exact ⟨High.dimension_two hc
      (fun a b => ToPlane.gram_square (F := F) a b (hx a b) (hz a b) (hshell (a,b)))
      signs.1 signs.2, hf, hopf_unit_coverage hf⟩

end R2D204.OneMore
