import R2DProofs.RefinementLimit

/-!
# When individual finite resolution is uniform

A chain is a choice of one attained class at each depth, with successive
choices agreeing on all earlier comparisons. Realization of all such
chains is an additional property of the chosen comparison domain.
It does not follow from return of an individual cycle.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.CompatibleLimits
open CountedContext RefinementLimit
variable {X M A : Type} (r : X → M) (E : Counter A X)

def Resolved (n : ℕ) (x : X) := ∀ y, same r E n x y → Full r E x y
def Individual := ∀ x, ∃ n, Resolved r E n x
def Chain (w : ℕ → X) := ∀ n, same r E n (w n) (w (n+1))
def Realizes := ∀ w, Chain r E w → ∃ x, ∀ n, same r E n (w n) x

theorem resolved_later {x : X} {n k : ℕ} (a : Resolved r E n x) (h : n ≤ k) :
    Resolved r E k x := fun y e => a y (earlier r E h e)

theorem neighbor {x y : X} {n : ℕ} (a : Resolved r E n x) (h : same r E n x y) :
    Resolved r E n y := by
  intro z e j
  exact (equiv r E j).trans ((equiv r E j).symm (a _ h j))
    (a _ ((equiv r E n).trans h e) j)

theorem uniform (n : ℕ) : Settled r E n ↔ ∀ x, Resolved r E n x := by
  rw [complete_iff]
  constructor
  · intro h x y e
    exact h ▸ e
  · intro h
    funext x y
    exact propext ⟨h x y,fun k => k n⟩

theorem chain_agreement {w : ℕ → X} (c : Chain r E w) {i j : ℕ} (h : i ≤ j) :
    same r E i (w i) (w j) := by
  induction h with
  | refl => exact (equiv r E i).refl _
  | step h ih => exact (equiv r E i).trans ih (earlier r E h (c _))

theorem realizes_of_stop {N : ℕ} (h : Settled r E N) : Realizes r E := by
  intro w c
  refine ⟨w N,fun n => ?_⟩
  rcases le_total n N with k | k
  · exact chain_agreement r E c k
  · exact (equiv r E n).symm (((uniform r E N).mp h) (w N) _ (chain_agreement r E c k) n)

/-- The class at n has no common finite resolving depth, even if each
of its members separately has one. -/
def OpenClass (n : ℕ) (x : X) :=
  ∀ k, ∃ y, same r E n x y ∧ ¬ Resolved r E k y

variable (finite : ∀ n, Finite (Level r E n))
include finite

private theorem select (n : ℕ) (P : X → Prop)
    (h : ∀ k, ∃ y, P y ∧ ¬ Resolved r E k y) :
    ∃ x, P x ∧ OpenClass r E n x := by
  letI := @Fintype.ofFinite _ (finite n)
  by_contra! no
  have b (z : Level r E n) : ∃ k, ∀ y, P y → mark r E n y = z → Resolved r E k y := by
    by_cases hz : ∃ x, P x ∧ mark r E n x = z
    · obtain ⟨x,hx,hz⟩ := hz
      have v := no x hx
      unfold OpenClass at v
      push_neg at v
      obtain ⟨k,hk⟩ := v
      exact ⟨k,fun y _ hy => hk y ((mark_eq _ _ _ _ _).mp (hz.trans hy.symm))⟩
    · exact ⟨0,fun y hy e => (hz ⟨y,hy,e⟩).elim⟩
  choose k ok using b
  obtain ⟨y,hy,u⟩ := h (Finset.univ.sup k)
  exact u (resolved_later r E (ok _ _ hy rfl)
    (Finset.le_sup (f := k) (Finset.mem_univ _)))

/-- If there is no uniform stopping depth, some nested sequence of
compatible classes remains open at every depth. Its witnesses may vary. -/
theorem open_chain (never : ∀ n, ¬ Settled r E n) :
    ∃ w, Chain r E w ∧ ∀ n, OpenClass r E n (w n) := by
  have seed : ∃ x, True ∧ OpenClass r E 0 x := by
    apply select r E finite 0
    intro k
    have h := mt (uniform r E k).mpr (never k)
    push_neg at h
    obtain ⟨x,e⟩ := h
    exact ⟨x,trivial,e⟩
  obtain ⟨x,_,hx⟩ := seed
  let C := fun n => {z : X // OpenClass r E n z}
  have step (n : ℕ) (z : C n) : ∃ y : C (n+1), same r E n z.val y.val := by
    obtain ⟨y,h,e⟩ := select r E finite (n+1) (same r E n z.val) z.property
    exact ⟨⟨y,e⟩,h⟩
  choose next ok using step
  let w : (n : ℕ) → C n := Nat.rec (motive := C) ⟨x,hx⟩ next
  exact ⟨fun i => (w i).val,fun i => ok i (w i),fun i => (w i).property⟩

/-- With finite depth classes, uniform stopping is equivalent to
individual finite resolution together with realization of each chain. -/
theorem criterion :
    (∃ N, Settled r E N) ↔ Individual r E ∧ Realizes r E := by
  constructor
  · rintro ⟨n,h⟩
    exact ⟨fun x => ⟨n,(uniform r E n).mp h x⟩,realizes_of_stop r E h⟩
  · rintro ⟨one,all⟩
    by_contra! never
    obtain ⟨w,c,d⟩ := open_chain r E finite never
    obtain ⟨x,e⟩ := all w c
    obtain ⟨n,k⟩ := one x
    obtain ⟨y,v,u⟩ := d n n
    exact u (neighbor r E k ((equiv r E n).trans ((equiv r E n).symm (e n)) v))

theorem common_iff :
    (∃ K, JointCapacity.CommonDomain (answer r E) K) ↔ Individual r E ∧ Realizes r E := by
  rw [Exhaustion.criterion,exhaustion_iff,criterion r E finite]
  exact and_iff_right finite

end R2D.Proofs.CompatibleLimits
