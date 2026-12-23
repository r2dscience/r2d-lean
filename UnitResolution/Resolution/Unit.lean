import R2D187.Recovery
import R2DPartI.Carry
import Resolution.Components

/-!
# Specify the unit before counting

A joint realization relates a record and a parameter. The enclosing
comparison supplies the unit map. It can retain the period list, the
complete relative turns, the parameter, or any other declared reading.
No metric assumption is made about that map.
-/

namespace Resolution
open R2D187 Set R2D.PartI.Carry

variable {q : ℕ → ℕ} {X U V : Type} [MetricSpace X] (N : R2D187.Family q X)

/-- Compatibility with the whole address. -/
structure Joint where
  record : Address q
  parameter : X
  valid : ∀ n, parameter ∈ N.cell record n

/-- Each such value counts once. The set of compatible ways of realizing
that value can itself have many members. -/
def units (read : Joint N → U) (a : Address q) (missing : Set ℕ) : Set U :=
  read '' {p | Matches a missing p.record}

def periods (_ : Joint N) : ℕ → ℕ := period q

theorem units_nonempty (read : Joint N → U) (a : Address q) (missing : Set ℕ) :
    (units N read a missing).Nonempty :=
  ⟨_, ⟨a, N.point a, N.point_mem a⟩, fun _ _ => rfl, rfl⟩

/-- Successive reclassification gives the same set of units as the
composite comparison. Fiber weights are handled separately in Counts. -/
theorem recount (read : Joint N → U) (carry : U → V) (a : Address q) (missing : Set ℕ) :
    units N (carry ∘ read) a missing = carry '' units N read a missing :=
  (image_image carry read {p | Matches a missing p.record}).symm

theorem period_units (a : Address q) (missing : Set ℕ) :
    units N (periods N) a missing = {period q} := by
  ext t
  exact ⟨fun ⟨_, _, h⟩ => h.symm, fun h =>
    ⟨⟨a, N.point a, N.point_mem a⟩, fun _ _ => rfl, Eq.symm h⟩⟩

theorem record_units (a : Address q) (missing : Set ℕ) :
    units N Joint.record a missing = {b | Matches a missing b} := by
  ext b
  exact ⟨fun ⟨p,h,hp⟩ => hp ▸ h, fun h => ⟨⟨b,N.point b,N.point_mem b⟩, h, rfl⟩⟩

theorem parameter_units (a : Address q) (missing : Set ℕ) :
    units N Joint.parameter a missing = Candidates N a missing := by
  ext x
  constructor
  · rintro ⟨p, h, rfl⟩
    exact ⟨p.record, h, p.valid⟩
  · rintro ⟨b, hb, hx⟩
    exact ⟨⟨b,x,hx⟩, hb, rfl⟩

theorem matches_empty (a b : Address q) : Matches a ∅ b ↔ b = a :=
  ⟨fun h => funext fun i => h i (by simp), fun h i _ => congrFun h i⟩

theorem one_record (a : Address q) : units N Joint.record a ∅ = {a} := by
  rw [record_units]
  exact Set.ext fun b => matches_empty a b

theorem complete_parameters (a : Address q) :
    units N Joint.parameter a ∅ = fiber N a := by
  rw [parameter_units]
  ext x
  simp [Candidates, matches_empty, fiber]

/-- For the chosen unit, an exact record counts as one precisely when
the unit factors through that record on the realizations that occur. -/
theorem one_iff_determined (read : Joint N → U) :
    (∀ a, ∃! u, u ∈ units N read a ∅) ↔ Determines Joint.record read := by
  rw [determines_iff]
  constructor
  · intro h p r eq
    exact (h p.record).unique ⟨p, (matches_empty _ _).mpr rfl, rfl⟩
      ⟨r,(matches_empty _ _).mpr eq.symm,rfl⟩
  · intro h a
    let p : Joint N := ⟨a,N.point a,N.point_mem a⟩
    refine ⟨read p, ⟨p,(matches_empty _ _).mpr rfl,rfl⟩, ?_⟩
    rintro _ ⟨r, hr, rfl⟩
    exact h r p ((matches_empty _ _).mp hr)

/-- Counting the parameter itself as the unit is the precise extra demand. -/
theorem one_parameter_iff :
    (∀ a, ∃! x, x ∈ units N Joint.parameter a ∅) ↔ N.Shrinks := by
  simp only [complete_parameters, fiber, mem_iInter]
  exact N.shrinks_iff_singleton.symm

theorem parameter_determined_iff :
    Determines (Joint.record (N := N)) Joint.parameter ↔ N.Shrinks :=
  (one_iff_determined N Joint.parameter).symm.trans (one_parameter_iff N)

/-- Count the units supplied by the record itself, with no shrinking assumption. -/
noncomputable def recordsEquiv (a : Address q) (missing : Set ℕ) :
    Choices q missing ≃ units N Joint.record a missing := by
  rw [record_units]
  let f : Choices q missing → {b | Matches a missing b} :=
    fun v => ⟨fill a missing v, fill_matches a missing v⟩
  refine Equiv.ofBijective f ⟨fun _ _ h => fill_injective a missing (congrArg Subtype.val h), ?_⟩
  rintro ⟨b, hb⟩
  exact ⟨fun i => b i.val, Subtype.ext (fill_restrict a missing hb)⟩

theorem finite_record_count (a : Address q) (s : Finset ℕ) :
    Nat.card (units N Joint.record a s) = ∏ j ∈ s, (q j).totient := by
  classical
  rw [← Nat.card_congr (recordsEquiv N a s)]
  change Nat.card ((i : s) → Rotation (q i.val)) = _
  rw [Nat.card_eq_fintype_card, Fintype.card_pi, ← Finset.prod_coe_sort s (fun j => (q j).totient)]
  exact Finset.prod_congr rfl fun i _ => card_rotation _

/-- Corollary 187.3 in units of attachment histories. -/
theorem one_omission_records (a : Address q) (j : ℕ) :
    Nat.card (units N Joint.record a {j}) = (q j).totient := by
  simpa using finite_record_count N a {j}

/-- Count a whole compatible intersection as one. -/
def whole (p : Joint N) : Set X := fiber N p.record

theorem whole_injective : Function.Injective (fiber N) := by
  intro a b h
  have hx : N.point a ∈ fiber N a := mem_iInter.mpr (N.point_mem a)
  rw [h] at hx
  funext i
  exact N.agree_of_mem (N.point_mem a (i+1)) (mem_iInter.mp hx (i+1)) i (Nat.lt_succ_self i)

theorem whole_units (a : Address q) (s : Set ℕ) :
    units N (whole N) a s = fiber N '' units N Joint.record a s :=
  recount N Joint.record (fiber N) a s

theorem whole_count (a : Address q) (s : Set ℕ) :
    Nat.card (units N (whole N) a s) = Nat.card (units N Joint.record a s) := by
  rw [whole_units]
  exact Nat.card_congr (Equiv.Set.imageOfInjOn (fiber N) (units N Joint.record a s)
    (whole_injective N).injOn).symm

theorem one_whole (a : Address q) : units N (whole N) a ∅ = {fiber N a} := by
  rw [whole_units, one_record, image_singleton]

/-- With connected cells, each such unit is exactly one connected component. -/
theorem whole_is_component (hc : ∀ a n, IsConnected (N.cell a n)) (p : Joint N) :
    whole N p = connectedComponentIn (limitLocus N) p.parameter :=
  (component_eq_fiber N hc (a := p.record) (mem_iInter.mpr p.valid)).symm

theorem one_omission_wholes (a : Address q) (j : ℕ) :
    Nat.card (units N (whole N) a {j}) = (q j).totient := by
  rw [whole_count, one_omission_records]

end Resolution
