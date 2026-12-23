import Resolution.Unit

/-!
# Which units acquire arbitrarily small uncertainty?

For continuous readings the answer depends exactly on whether being one
attachment record entails being one unit of the specified comparison.
Compactness turns the answer for complete records into a uniform theorem
about finite records.
-/

namespace Resolution
open R2D187 R2D.PartI.Carry Set

variable {q : ℕ → ℕ} {X Y : Type} [MetricSpace X] (N : R2D187.Family q X)

/-- The unit read from the ambient parameter. -/
def reading (f : X → Y) (p : Joint N) := f p.parameter

theorem reading_eq (f : X → Y) (a : Address q) :
    units N (reading N f) a ∅ = f '' fiber N a := by
  change units N (f ∘ Joint.parameter) a ∅ = _
  rw [recount, complete_parameters]

/-- An exact comparison of the selected unit is possible precisely when
the unit is constant across all realizations of each complete record. -/
theorem determines_reading (f : X → Y) :
    Determines Joint.record (reading N f) ↔
      ∀ a, ∀ x ∈ fiber N a, ∀ y ∈ fiber N a, f x = f y := by
  rw [determines_iff]
  constructor
  · exact fun h a x hx y hy =>
      h ⟨a,x,mem_iInter.mp hx⟩ ⟨a,y,mem_iInter.mp hy⟩ rfl
  · rintro h ⟨a,x,hx⟩ ⟨b,y,hy⟩ eq
    change a = b at eq
    subst b
    exact h a x (mem_iInter.mpr hx) y (mem_iInter.mpr hy)

variable [MetricSpace Y]

/-- A common finite depth suffices at every positive precision in this unit. -/
def Resolves (f : X → Y) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ k, ∀ n ≥ k, ∀ a : Address q,
    ∀ x ∈ N.cell a n, ∀ y ∈ N.cell a n, dist (f x) (f y) < ε

theorem determines_of_resolves (f : X → Y) (h : Resolves N f) :
    Determines Joint.record (reading N f) := by
  rw [determines_reading]
  intro a x hx y hy
  apply eq_of_dist_eq_zero
  by_contra hn
  obtain ⟨k, hk⟩ := h _ (lt_of_le_of_ne dist_nonneg (Ne.symm hn))
  exact (lt_irrefl _ (hk k le_rfl a x (mem_iInter.mp hx k) y (mem_iInter.mp hy k)))

/-- The inverse implication needs continuity of the chosen comparison. -/
theorem resolves_of_determines (f : X → Y) (hf : Continuous f)
    (hd : Determines Joint.record (reading N f)) : Resolves N f := by
  intro ε hε
  let good : ℕ → Set (Address q) := fun n =>
    {a | ∀ x ∈ N.cell a n, ∀ y ∈ N.cell a n, dist (f x) (f y) < ε}
  have hOpen (n : ℕ) : IsOpen (good n) := by
    apply isOpen_iff_forall_mem_open.mpr
    intro a ha
    refine ⟨{b | Agree n a b}, ?_, Nest.cylinder_open a n, fun _ _ => rfl⟩
    intro b hb
    change ∀ x ∈ N.cell b n, ∀ y ∈ N.cell b n, dist (f x) (f y) < ε
    rw [← N.prefix hb]
    exact ha
  have hCover : Set.univ ⊆ ⋃ n, good n := by
    intro a _
    let c := N.point a
    have sub : fiber N a ⊆ f ⁻¹' Metric.ball (f c) (ε/2) := by
      intro x hx
      have eq := (determines_reading N f).mp hd a x hx c (mem_iInter.mpr (N.point_mem a))
      exact Metric.mem_ball.mpr (by rw [eq, dist_self]; exact half_pos hε)
    obtain ⟨n,hn⟩ := finite_cell_in_open N a (Metric.isOpen_ball.preimage hf) sub
    apply Set.mem_iUnion.mpr
    refine ⟨n, fun x hx y hy => ?_⟩
    have dx : dist (f x) (f c) < ε/2 := Metric.mem_ball.mp (hn hx)
    have dy : dist (f y) (f c) < ε/2 := Metric.mem_ball.mp (hn hy)
    have lt := lt_of_le_of_lt (dist_triangle_right (f x) (f y) (f c)) (add_lt_add dx dy)
    rwa [add_halves] at lt
  have mono : Monotone good := by
    intro i j hij a ha x hx y hy
    have sub : N.cell a j ⊆ N.cell a i := antitone_nat_of_succ_le (N.nested a) hij
    exact ha x (sub hx) y (sub hy)
  obtain ⟨k,hk⟩ := isCompact_univ.elim_directed_cover good hOpen hCover mono.directed_le
  exact ⟨k, fun n hn a => mono hn (hk (Set.mem_univ a))⟩

/-- The unit chosen by the enclosure determines precisely what shrinks. -/
theorem resolves_iff_one (f : X → Y) (hf : Continuous f) :
    Resolves N f ↔ ∀ a, ∃! u, u ∈ units N (reading N f) a ∅ :=
  (Iff.intro (determines_of_resolves N f) (resolves_of_determines N f hf)).trans
    (one_iff_determined N (reading N f)).symm

theorem resolves_identity_iff : Resolves N id ↔ N.Shrinks :=
  (resolves_iff_one N id continuous_id).trans (one_parameter_iff N)

end Resolution
