import R2DPartI.Carry
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Max

/-!
# A fixed classification for a family of possible comparisons

All queries act on the same set of complete admitted records. The record
domain, the set of queries, and each answer type may be infinite. Comparisons
need not be independent. A finite panel is read jointly on a single record.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.JointCapacity
open R2D.PartI.Carry
variable {X I : Type} {Y : I → Type} (q : (i : I) → X → Y i)

def Agree (s : Finset I) (x y : X) := ∀ i ∈ s, q i x = q i y
def Complete (s : Finset I) := ∀ x y, Agree q s x y → ∀ i, q i x = q i y

/-- The label witnessing the bound is allowed to vary with the panel. -/
def FinitePanels (K : ℕ) :=
  ∀ s : Finset I, ∃ p : X → Fin K, ∀ x y, p x = p y → Agree q s x y

/-- One single label suffices for all comparisons simultaneously. -/
def CommonDomain (K : ℕ) := ∃ p : X → Fin K, ∀ i, Determines p (q i)

private def Apart (s : Finset I) (a : Finset X) :=
  ∀ x ∈ a, ∀ y ∈ a, Agree q s x y → x = y

private theorem enlarge (s : Finset I) (a : Finset X)
    (sep : Apart q s a) (fail : ¬ Complete q s) :
    ∃ t : Finset I, ∃ c : Finset X, t.card ≤ s.card+1 ∧
      c.card = a.card+1 ∧ Apart q t c := by
  unfold Complete at fail
  push_neg at fail
  obtain ⟨x,y,e,i,ne⟩ := fail
  let t := insert i s
  have old : Apart q t a :=
    fun u hu v hv z => sep u hu v hv (fun j hj => z j (Finset.mem_insert_of_mem hj))
  have fresh : ∃ v, ∀ u ∈ a, ¬ Agree q t v u := by
    by_cases h : ∃ u ∈ a, Agree q t x u
    · obtain ⟨u,hu,g⟩ := h
      refine ⟨y,?_⟩
      intro v hv p
      have uv : u = v := by
        apply sep u hu v hv
        intro j hj
        have m : j ∈ t := Finset.mem_insert_of_mem hj
        exact (g j m).symm.trans ((e j hj).trans (p j m))
      subst v
      have m : i ∈ t := Finset.mem_insert_self _ _
      exact ne ((g i m).trans (p i m).symm)
    · exact ⟨x, fun u hu k => h ⟨u,hu,k⟩⟩
  obtain ⟨v,hv⟩ := fresh
  have nv : v ∉ a := fun h => hv v h (fun _ _ => rfl)
  refine ⟨t,insert v a,Finset.card_insert_le _ _,Finset.card_insert_of_not_mem nv,?_⟩
  intro w hw z hz g
  rcases Finset.mem_insert.mp hw with rfl|hw1
  · rcases Finset.mem_insert.mp hz with h|hz
    · exact h.symm
    · exact (hv z hz g).elim
  · rcases Finset.mem_insert.mp hz with rfl|hz
    · exact (hv w hw1 (fun j hj => (g j hj).symm)).elim
    · exact old w hw1 z hz g

/-- At most K-1 carefully selected queries generate all distinctions,
even on an infinite record domain. There is no assertion that the first
K-1 queries in a prescribed ordering suffice. -/
theorem finite_basis {K : ℕ} (h : FinitePanels q K) :
    ∃ s : Finset I, s.card ≤ K-1 ∧ Complete q s := by
  by_cases empty : IsEmpty X
  · exact ⟨∅,by simp, fun x => isEmptyElim x⟩
  obtain ⟨x⟩ := not_isEmpty_iff.mp empty
  by_contra no
  push_neg at no
  have grow (n : ℕ) (hn : n ≤ K) :
      ∃ s : Finset I, ∃ a : Finset X, s.card ≤ n ∧ a.card = n+1 ∧ Apart q s a := by
    induction n with
    | zero =>
      refine ⟨∅,{x},by simp,by simp,?_⟩
      intro u hu v hv _
      exact (Finset.mem_singleton.mp hu).trans (Finset.mem_singleton.mp hv).symm
    | succ n ih =>
      obtain ⟨s,a,k,c,sep⟩ := ih (by omega)
      obtain ⟨t,b,f,g,v⟩ := enlarge q s a sep (no s (by omega))
      exact ⟨t,b,by omega,by omega,v⟩
  obtain ⟨s,a,_,c,sep⟩ := grow K le_rfl
  obtain ⟨p,hp⟩ := h s
  have inj : Set.InjOn p (↑a : Set X) := fun u hu v hv e => sep u hu v hv (hp _ _ e)
  have z := Finset.card_le_univ (a.image p)
  rw [Finset.card_image_of_injOn inj,Fintype.card_fin] at z
  omega

theorem uniform_iff (K : ℕ) : FinitePanels q K ↔ CommonDomain q K := by
  constructor
  · intro h
    obtain ⟨s,_,a⟩ := finite_basis q h
    obtain ⟨p,e⟩ := h s
    exact ⟨p,fun i => (determines_iff _ _).mpr fun x y k => a x y (e x y k) i⟩
  · rintro ⟨p,h⟩ s
    exact ⟨p,fun x y e i _ => (determines_iff _ _).mp (h i) x y e⟩

/-- One finite domain of complete possible records, as in Addendum 139.2. -/
theorem owner [Fintype X] : FinitePanels q (Fintype.card X) := by
  intro s
  exact ⟨Fintype.equivFin X,fun x y e i _ => congrArg (q i) ((Fintype.equivFin X).injective e)⟩

/-- One finite domain for a sequence of queries forces eventual stabilization.
Here the prefix includes query n. -/
theorem stabilizes {V : ℕ → Type} (f : (n : ℕ) → X → V n) {K : ℕ}
    (h : FinitePanels f K) : ∃ n : ℕ, ∀ m ≥ n, Complete f (Finset.range (m+1)) := by
  obtain ⟨s,_,e⟩ := finite_basis f h
  refine ⟨s.sup id,?_⟩
  intro m hm x y hxy
  apply e x y
  intro i hi
  have le : i ≤ s.sup id := Finset.le_sup (f := id) hi
  exact hxy i (Finset.mem_range.mpr (by omega))

/-- A single late split defeats any universal deadline even with only two
possible complete records. -/
def delayed (N i : ℕ) (x : Bool) := if i < N then false else x

theorem late (N : ℕ) :
    FinitePanels (delayed N) 2 ∧ ¬ Complete (delayed N) (Finset.range N) ∧
    Complete (delayed N) (Finset.range (N+1)) := by
  refine ⟨by simpa using owner (delayed N),?_,?_⟩
  · intro f
    have t := f false true (fun i hi => by simp [delayed,Finset.mem_range.mp hi]) N
    simp [delayed] at t
  · intro x y e i
    have k := e N (Finset.mem_range.mpr (by omega))
    have hxy : x = y := by simpa [delayed] using k
    rw [hxy]

/-- Each answer is binary. Jointly the answers distinguish every count. -/
def threshold (i n : ℕ) := decide (i < n)

theorem binary_alone :
    (∀ i, ∃ p : ℕ → Bool, Determines p (threshold i)) ∧
    ∀ K, ¬ FinitePanels threshold K := by
  refine ⟨fun i => ⟨threshold i,(determines_iff _ _).mpr fun _ _ e => e⟩,?_⟩
  intro K h
  obtain ⟨p,d⟩ := (uniform_iff threshold K).mp h
  have inj : Function.Injective (fun i : Fin (K+1) => p i.val) := by
    intro i j e
    have a := (determines_iff _ _).mp (d i.val) i.val j.val e
    have b := (determines_iff _ _).mp (d j.val) i.val j.val e
    simp [threshold] at a b
    omega
  have z := Fintype.card_le_of_injective _ inj
  simp at z
  omega

/-- Sharpness of the K-1 bound. Omitting the threshold at i merges
the two consecutive counts i and i+1. -/
theorem sharp (n : ℕ) (s : Finset ℕ)
    (h : Complete (fun i (x : Fin (n+1)) => threshold i x.val) s) :
    Finset.range n ⊆ s := by
  intro i hi
  have hin := Finset.mem_range.mp hi
  by_contra miss
  have e := h ⟨i,by omega⟩ ⟨i+1,by omega⟩ (by
    intro j hj
    have ne : j ≠ i := fun v => miss (v ▸ hj)
    simp [threshold]
    omega) i
  simp [threshold] at e

end R2D.Proofs.JointCapacity
