import Resolution.Components
import R2D187.Recovery
import Mathlib.Analysis.Complex.Basic

/-!
# What one omitted rotation can leave without a shrinking hypothesis

For connected cells one nonshrinking compatible branch contributes at
least a continuum of points. Otherwise the finite count is exact.
The exact count for a particular record only requires shrinking on
the branches compatible with that record.
-/

namespace Resolution

open Set Cardinal R2D187

variable {q : ℕ → ℕ} {X : Type} [MetricSpace X] (N : Family q X) (a : Address q)

/-- Demand resolution only for the addresses consistent with the observations. -/
def ShrinksOn (U : Set ℕ) : Prop :=
  ∀ b, Matches a U b → ∀ ε : ℝ, 0 < ε → ∃ n,
    ∀ x ∈ N.cell b n, ∀ y ∈ N.cell b n, dist x y < ε

/-- This equivalence already holds for disconnected cells. -/
theorem shrinksOn_iff (U : Set ℕ) :
    ShrinksOn N a U ↔ ∀ b, Matches a U b → (fiber N b).Subsingleton := by
  constructor
  · intro hs b hb x hx y hy
    by_contra ne
    obtain ⟨n,hn⟩ := hs b hb _ (dist_pos.mpr ne)
    exact lt_irrefl _ (hn x (mem_iInter.mp hx n) y (mem_iInter.mp hy n))
  intro h b hb ε hε
  have sub : fiber N b ⊆ Metric.ball (N.point b) (ε/2) := by
    intro x hx
    rw [h b hb hx (mem_iInter.mpr (N.point_mem b))]
    exact Metric.mem_ball_self (half_pos hε)
  obtain ⟨n,hn⟩ := finite_cell_in_open N b Metric.isOpen_ball sub
  refine ⟨n, fun x hx y hy => ?_⟩
  have bound := add_lt_add (Metric.mem_ball.mp (hn hx)) (Metric.mem_ball.mp (hn hy))
  rw [add_halves] at bound
  exact (dist_triangle_right x y (N.point b)).trans_lt bound

/-- All compatible points arise from choosing the omitted turns, assuming
only local shrinking on the matching branches. -/
noncomputable def localCompletionEquiv {U : Set ℕ} (hs : ShrinksOn N a U) :
    Choices q U ≃ Candidates N a U := by
  refine Equiv.ofBijective (witnesses N a U) ⟨(witnesses N a U).injective, ?_⟩
  rintro ⟨x,b,hb,hx⟩
  refine ⟨fun i => b i.val, Subtype.ext ?_⟩
  change N.point (fill a U (fun i => b i.val)) = x
  rw [fill_restrict a U hb]
  exact (shrinksOn_iff N a U).mp hs b hb (mem_iInter.mpr (N.point_mem b)) (mem_iInter.mpr hx)

theorem finite_omission_count_of_shrinksOn (s : Finset ℕ) (hs : ShrinksOn N a s) :
    #(Candidates N a s) = ((∏ j ∈ s, (q j).totient : ℕ) : Cardinal) := by
  classical
  rw [← mk_congr (localCompletionEquiv N a hs)]
  change #((i : s) → Rotation (q i.val)) = _
  rw [mk_fintype, Fintype.card_pi, ← Finset.prod_coe_sort s (fun j => (q j).totient)]
  exact congrArg Nat.cast (Finset.prod_congr rfl fun i _ => card_rotation _)

variable (hc : ∀ b n, IsConnected (N.cell b n))

include hc

/-- One nonshrinking completion alone supplies the continuum lower bound. -/
theorem continuum_of_not_shrinksOn (U : Set ℕ) (h : ¬ ShrinksOn N a U) :
    #ℝ ≤ #(Candidates N a U) := by
  rw [shrinksOn_iff] at h
  obtain ⟨b,hb⟩ := not_forall.mp h
  obtain ⟨hm, not_single⟩ := Classical.not_imp.mp hb
  obtain ⟨x,hx,y,hy,ne⟩ := Set.not_subsingleton_iff.mp not_single
  have sub : fiber N b ⊆ Candidates N a U :=
    fun _ h' => ⟨b,hm,mem_iInter.mp h'⟩
  exact (fiber_continuum_lower N hc hx hy ne).trans (mk_le_mk_of_subset sub)

/-- The finite product is exact precisely when every compatible branch shrinks. -/
theorem finite_omission_count_iff (s : Finset ℕ) :
    #(Candidates N a s) = ((∏ j ∈ s, (q j).totient : ℕ) : Cardinal) ↔ ShrinksOn N a s := by
  refine ⟨fun he => ?_, finite_omission_count_of_shrinksOn N a s⟩
  by_contra hn
  have h := continuum_of_not_shrinksOn N a hc s hn
  rw [mk_real, he] at h
  exact not_le_of_gt ((nat_lt_aleph0 _).trans aleph0_lt_continuum) h

/-- The exact single-omission count tests shrinking on the matching completions. -/
theorem one_omission_count_iff (j : ℕ) :
    #(Candidates N a {j}) = ((q j).totient : Cardinal) ↔ ShrinksOn N a {j} := by
  simpa only [Finset.coe_singleton, Finset.prod_singleton] using
    finite_omission_count_iff N a hc {j}

/-- With finitely many omissions there are no intermediate cardinalities. -/
theorem finite_omission_dichotomy (s : Finset ℕ) :
    #(Candidates N a s) = ((∏ j ∈ s, (q j).totient : ℕ) : Cardinal) ∨
    #ℝ ≤ #(Candidates N a s) := by
  by_cases h : ShrinksOn N a s
  · exact Or.inl (finite_omission_count_of_shrinksOn N a s h)
  · exact Or.inr (continuum_of_not_shrinksOn N a hc s h)

theorem one_omission_dichotomy (j : ℕ) :
    #(Candidates N a {j}) = ((q j).totient : Cardinal) ∨ #ℝ ≤ #(Candidates N a {j}) := by
  simpa only [Finset.coe_singleton, Finset.prod_singleton] using
    finite_omission_dichotomy N a hc {j}

/-- For any one fixed omission index, the exact count on every record
already entails global shrinking. -/
theorem shrinks_iff_corollary (j : ℕ) :
    N.Shrinks ↔ ∀ b : Address q, #(Candidates N b {j}) = ((q j).totient : Cardinal) := by
  constructor
  · intro hs b
    exact (one_omission_count_iff N b hc j).mpr fun c _ => hs c
  · intro h b
    exact (one_omission_count_iff N b hc j).mp (h b) b (fun _ _ => rfl)

omit hc in
/-- In the complex plane the continuum lower bound is exact. -/
theorem planar_one_omission_dichotomy (P : Family q ℂ) (a : Address q)
    (hcP : ∀ b n, IsConnected (P.cell b n)) (j : ℕ) :
    #(Candidates P a {j}) = ((q j).totient : Cardinal) ∨ #(Candidates P a {j}) = #ℝ := by
  rcases one_omission_dichotomy P a hcP j with small | big
  · exact Or.inl small
  refine Or.inr (le_antisymm ?_ big)
  let f : ℂ → ℝ × ℝ := fun z => (z.re, z.im)
  have inj : Function.Injective f :=
    fun _ _ h => Complex.ext (congrArg Prod.fst h) (congrArg Prod.snd h)
  exact (mk_set_le _).trans (by
    simpa only [mk_prod, lift_id, mk_real, continuum_mul_self] using mk_le_of_injective inj)

end Resolution
