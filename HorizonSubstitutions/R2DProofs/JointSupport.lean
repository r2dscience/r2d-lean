import R2DProofs.HorizonRecovery

/-!
# Finite compatible support and the least possible extra reference

All counts refer to attained readings on the same domain. The optional
additional label may be assigned freely on that domain. This is a sharp
existence result, not a claim that an instrument realizes the assignment.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.JointSupport
open R2D.PartI R2D.PartI.Carry FixedRead HorizonRecovery Filter

variable {X Q U V : Type} [Fintype X] (s : X → Q) (u : X → U) (j : X → V)

/-- A joint record is a refinement of s. Its support grows exactly
when s alone cannot determine the joint record. -/
theorem strict (h : Determines j s) : ¬ Determines s j ↔ count s < count j := by
  rw [← equality_iff _ _ h]
  exact ⟨lt_of_le_of_ne (monotone _ _ h),ne_of_lt⟩

theorem grows :
    ¬ Determines s u ↔ count s < count (fun x => (s x,u x)) := by
  rw [← strict s (fun x => (s x,u x)) ((determines_iff _ _).mpr fun _ _ e => (Prod.mk.inj e).1)]
  simp only [determines_iff,Prod.mk.injEq]
  exact not_congr ⟨fun h x y e => ⟨e,h x y e⟩,fun h x y e => (h x y e).2⟩

/-- With equal support sizes, recovery either works both ways or fails
both ways. A functional relation would have to be a bijection. -/
theorem equal_size (h : count s = count u) : Determines s u ↔ Determines u s :=
  ⟨fun k => (equality_iff _ _ k).mp h.symm, fun k => (equality_iff _ _ k).mp h⟩

/-- Along each admitted surviving value, count distinct target answers,
irrespective of how many realizations yield each answer. -/
def width (y : Q) := count (fun x : {x // s x = y} => u x.val)

private theorem size {Z : Type} [Fintype Z] (f : X → Z) :
    count f ≤ Fintype.card Z :=
  Fintype.card_le_of_injective (fun i : Set.range f => i.val) Subtype.val_injective

theorem reference_iff (m : ℕ) :
    (∃ r : X → Fin m, Determines (fun x => (s x,r x)) u) ↔
    ∀ y, width s u y ≤ m := by
  constructor
  · rintro ⟨r,k⟩ y
    let h := fun x : {x // s x = y} => r x.val
    have k' : Determines h (fun x => u x.val) :=
      (determines_iff _ _).mpr fun x z e =>
        (determines_iff _ _).mp k x.val z.val (Prod.ext (x.property.trans z.property.symm) e)
    exact (monotone _ _ k').trans ((size h).trans (Fintype.card_fin m).le)
  · intro k
    let T (y : Q) := fun x : {x // s x = y} => u x.val
    let enc (y : Q) (t : Set.range (T y)) : Fin m :=
      Fin.castLE (k y) (Fintype.equivFin _ t)
    have inj (y : Q) : Function.Injective (enc y) := by
      intro x z e
      have k0 := congrArg (@Fin.val m) e
      exact (Fintype.equivFin _).injective (Fin.ext k0)
    let val (x : X) (y : Q) (h : s x = y) : Set.range (T y) :=
      ⟨u x,⟨⟨x,h⟩,rfl⟩⟩
    let r (x : X) := enc (s x) (val x (s x) rfl)
    have alt (x : X) (y : Q) (h : s x = y) : r x = enc y (val x y h) := by
      subst y
      rfl
    refine ⟨r, (determines_iff _ _).mpr ?_⟩
    intro x z e
    obtain ⟨h,d⟩ := Prod.mk.inj e
    rw [alt x _ h] at d
    exact congrArg Subtype.val (inj (s z) d)

theorem singleton : Determines s u ↔ ∀ y, width s u y ≤ 1 := by
  rw [← reference_iff]
  constructor
  · exact fun h => ⟨fun _ => 0,(determines_iff _ _).mpr fun x y e =>
      (determines_iff _ _).mp h x y (Prod.mk.inj e).1⟩
  · rintro ⟨r,h⟩
    exact (determines_iff _ _).mpr fun x y e =>
      (determines_iff _ _).mp h x y (Prod.ext e (Subsingleton.elim _ _))

variable (g : X → Q) (axes : X → Horizons.Record)

theorem gravity_count :
    ¬ Determines (first g axes) (fun x => (axes x).2) ↔
      count (first g axes) < count (joint g axes) := by
  have sub : Determines (joint g axes) (first g axes) :=
    (determines_iff _ _).mpr fun _ _ e =>
      Prod.ext (Prod.mk.inj e).1 (congrArg Prod.fst (Prod.mk.inj e).2)
  rw [← strict _ _ sub]
  apply not_congr
  rw [determines_iff,determines_iff]
  exact ⟨fun h x y e => Prod.ext (Prod.mk.inj e).1 (Prod.ext (Prod.mk.inj e).2 (h x y e)),
    fun h x y e => congrArg Prod.snd (Prod.mk.inj (h x y e)).2⟩

theorem quantum_count :
    ¬ Determines (second g axes) (fun x => (axes x).1) ↔
      count (second g axes) < count (joint g axes) := by
  have sub : Determines (joint g axes) (second g axes) :=
    (determines_iff _ _).mpr fun _ _ e =>
      Prod.ext (Prod.mk.inj e).1 (congrArg (fun z : Horizons.Record => z.2) (Prod.mk.inj e).2)
  rw [← strict _ _ sub]
  apply not_congr
  rw [determines_iff,determines_iff]
  exact ⟨fun h x y e => Prod.ext (Prod.mk.inj e).1 (Prod.ext (h x y e) (Prod.mk.inj e).2),
    fun h x y e => congrArg Prod.fst (Prod.mk.inj (h x y e)).2⟩

/-- The two oriented comparisons here use the same compatibility and
reference. They need not coincide for unrelated physical systems. -/
theorem both_iff {D R : ℕ → ℕ} {b : ℕ}
    (hd : ∀ i, 0 < D i) (hr : ∀ i, 0 < R i) (hb : 0 < b)
    (h : Tendsto (Relative.contrast D R) atTop atTop) :
    ((view g axes D R b).distinctionHorizon (Relative.contrast D R) ∧
      (view g axes R D b).recurrenceHorizon (Relative.contrast R D)) ↔
    max (count (first g axes)) (count (second g axes)) < count (joint g axes) := by
  rw [gravity_iff _ _ hd hr hb h, quantum_iff _ _ hr hd hb (reverse_diverges h),
    gravity_count,quantum_count,max_lt_iff]
end R2D.Proofs.JointSupport
