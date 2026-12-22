import R2DProofs.MetricRead

/-!
# Separate comparisons and recovery from the entire admitted record

X is the domain of admitted comparison records. The two binary labels
need not vary independently there. The reference g remains readable.
The integer capacities concern the two separate comparisons, with no
allowance asserted for storing g or computing from the whole record.
-/
set_option autoImplicit false
noncomputable section
namespace R2D.Proofs.Recovery185
open R2D.PartI.Carry Horizons MetricRead Span
variable {X Y : Type} (g : X → Y) (q : X → Record) {b d r : ℕ}

def observed (b d r : ℕ) (x : X) := (g x,record b d r (q x))

theorem same (x y : X) :
    observed g q b d r x = observed g q b d r y ↔
      g x = g y ∧ (CanCompare b (max d r) d → (q x).1 = (q y).1) ∧
        (CanCompare b (max d r) r → (q x).2 = (q y).2) := by
  have bit (P : Prop) (i j : Bool) :
      (P ∧ i = true) = (P ∧ j = true) ↔ (P → i = j) := by
    cases i <;> cases j <;> simp
  simp only [observed,record,Prod.mk.injEq,bit]

theorem only_d (h : OnlyFirst b d r) (x y : X) :
    observed g q b d r x = observed g q b d r y ↔
      g x = g y ∧ (q x).1 = (q y).1 := by
  simp [same,h.1,h.2]

theorem only_r (h : OnlyFirst b r d) (x y : X) :
    observed g q b d r x = observed g q b d r y ↔
      g x = g y ∧ (q x).2 = (q y).2 := by
  simp [same,max_comm d r,h.1,h.2]

theorem recurrence_iff (h : OnlyFirst b d r) :
    Determines (observed g q b d r) (fun x => (q x).2) ↔
    ∀ x y, g x = g y → (q x).1 = (q y).1 → (q x).2 = (q y).2 := by
  simp only [determines_iff,only_d g q h,and_imp]

theorem distinction_iff (h : OnlyFirst b r d) :
    Determines (observed g q b d r) (fun x => (q x).1) ↔
    ∀ x y, g x = g y → (q x).2 = (q y).2 → (q x).1 = (q y).1 := by
  simp only [determines_iff,only_r g q h,and_imp]

theorem both (h : Both b d r) : Determines (observed g q b d r) q := by
  apply (determines_iff _ _).mpr
  intro x y e
  have k := (same _ _ _ _).mp e
  exact Prod.ext (k.2.1 h.1) (k.2.2 h.2)

/-- At one reference value all four combinations are admitted. -/
theorem square_d (h : OnlyFirst b d r) :
    Determines (observed (fun _ : Record => ()) id b d r) Prod.fst ∧
    ¬ Determines (observed (fun _ : Record => ()) id b d r) Prod.snd := by
  refine ⟨(determines_iff _ _).mpr (fun x y e => ((only_d _ _ h x y).mp e).2),?_⟩
  intro k
  exact Bool.false_ne_true ((recurrence_iff _ _ h).mp k (false,false) (false,true) rfl rfl)

theorem square_r (h : OnlyFirst b r d) :
    Determines (observed (fun _ : Record => ()) id b d r) Prod.snd ∧
    ¬ Determines (observed (fun _ : Record => ()) id b d r) Prod.fst := by
  refine ⟨(determines_iff _ _).mpr (fun x y e => ((only_r _ _ h x y).mp e).2),?_⟩
  intro k
  exact Bool.false_ne_true ((distinction_iff _ _ h).mp k (false,false) (true,false) rfl rfl)

/-- On the diagonal, either surviving comparison determines the pair. -/
theorem diagonal (h : OnlyFirst b d r ∨ OnlyFirst b r d) :
    Determines (observed (fun _ : Bool => ()) (fun i => (i,i)) b d r) (fun i => (i,i)) := by
  apply (determines_iff _ _).mpr
  intro x y e
  have k : x = y := by
    rcases h with a|a
    · exact ((only_d _ _ a x y).mp e).2
    · exact ((only_r _ _ a x y).mp e).2
  rw [k]

/-- On the full square an independently retained agreement reference
can restore the pair, even though the separate comparison fails. -/
theorem agreement (h : OnlyFirst b d r ∨ OnlyFirst b r d) :
    Determines (observed (fun x : Record => x.1 == x.2) id b d r) id := by
  apply (determines_iff _ _).mpr
  rintro ⟨x,y⟩ ⟨z,w⟩ e
  rcases h with a|a
  · have k := (only_d _ _ a _ _).mp e
    change (x == y) = (z == w) ∧ x = z at k
    cases x <;> cases y <;> cases z <;> cases w <;> simp_all
  · have k := (only_r _ _ a _ _).mp e
    change (x == y) = (z == w) ∧ y = w at k
    cases x <;> cases y <;> cases z <;> cases w <;> simp_all

end R2D.Proofs.Recovery185
