import R2D.A265

/-! # 265.3. What fixed-total exchanges determine

A configuration is an element of X. Connectivity on each level of
the total is an explicit hypothesis, separate from agreement of ratios.
-/

namespace R2D.Exchange

open R2D.A265

variable {X : Type}

/-- A finite path of permitted exchanges, in either direction. -/
inductive Path (move : X → X → Prop) (x : X) : X → Prop where
  | refl : Path move x x
  | step {y z} : Path move x y → (move y z ∨ move z y) → Path move x z

def Connected (move : X → X → Prop) (total : X → Nat) : Prop :=
  ∀ x y, total x = total y → Path move x y

/-- Positive count tables on the same configurations. -/
structure Tables (X : Type) where
  W : X → Nat
  A : X → Nat
  positiveW : ∀ x, 0 < W x
  positiveA : ∀ x, 0 < A x

variable (C : Tables X) {move : X → X → Prop} {total : X → Nat}

def residual (x : X) : Ratio :=
  ⟨C.W x, C.A x, C.positiveW x, C.positiveA x⟩

/-- The exchange ratios agree after clearing positive denominators. -/
def Agree (move : X → X → Prop) : Prop :=
  ∀ x y, move x y → C.W x * C.A y = C.W y * C.A x

theorem path_invariant (h : Agree C move) {x y : X} (p : Path move x y) :
    Ratio.Same (residual C x) (residual C y) := by
  induction p with
  | refl => exact Ratio.Same.refl _
  | @step u v _ edge ih =>
    apply ih.trans
    cases edge with
    | inl f => exact h u v f
    | inr b => exact (h v u b).symm

/-- Equation (265.3). Unattained totals can be assigned value one. -/
theorem fixed_total (conn : Connected move total) (h : Agree C move) :
    ∃ G : Nat → Ratio, ∀ x, C.W x * (G (total x)).den = (G (total x)).num * C.A x := by
  classical
  let G : Nat → Ratio := fun k =>
    if hk : ∃ x, total x = k then residual C (Classical.choose hk) else Ratio.one
  refine ⟨G, fun x => ?_⟩
  have hx : ∃ y, total y = total x := ⟨x,rfl⟩
  dsimp only [G]
  rw [dif_pos hx]
  exact path_invariant C h (conn x _ (Classical.choose_spec hx).symm)

/-- With exchanges preserving the total, this describes the entire freedom. -/
theorem agree_iff (conn : Connected move total)
    (conserve : ∀ x y, move x y → total x = total y) :
    Agree C move ↔ ∃ G : Nat → Ratio,
      ∀ x, C.W x * (G (total x)).den = (G (total x)).num * C.A x := by
  constructor
  · exact fixed_total C conn
  · rintro ⟨G,h⟩ x y e
    have hx : Ratio.Same (residual C x) (G (total x)) := h x
    have hy : Ratio.Same (residual C y) (G (total y)) := h y
    rw [conserve x y e] at hx
    exact hx.trans hy.symm

/-- One common denominator for all totals from zero through N. -/
theorem common_scale (G : Nat → Ratio) (N : Nat) :
    ∃ D : Nat, 0 < D ∧ ∃ g : Nat → Nat, (∀ k, 0 < g k) ∧
      ∀ k, k ≤ N → (G k).num * D = g k * (G k).den := by
  induction N with
  | zero =>
    refine ⟨(G 0).den, (G 0).den_pos, fun k => (G k).num, fun k => (G k).num_pos, ?_⟩
    intro k hk
    have : k = 0 := by omega
    subst k
    rfl
  | succ n ih =>
    obtain ⟨D,hD,g,hg,e⟩ := ih
    let d := (G (n+1)).den
    have hd : 0 < d := (G (n+1)).den_pos
    refine ⟨D*d, Nat.mul_pos hD hd,
      fun k => if k = n+1 then (G k).num * D else g k * d, ?_, ?_⟩
    · intro k
      dsimp only
      split
      · exact Nat.mul_pos (G k).num_pos hD
      · exact Nat.mul_pos (hg k) hd
    · intro k hk
      dsimp only
      split
      · rename_i e'
        subst k
        exact (Nat.mul_assoc _ _ _).symm
      · rw [← Nat.mul_assoc, e k (by omega)]
        ac_rfl

/-- A single rescaling of W realizes the residual as positive integers. -/
theorem fixed_total_integer (conn : Connected move total) (h : Agree C move)
    (N : Nat) (bound : ∀ x, total x ≤ N) :
    ∃ D : Nat, 0 < D ∧ ∃ g : Nat → Nat, (∀ k, 0 < g k) ∧
      ∀ x, C.W x * D = g (total x) * C.A x := by
  obtain ⟨G,e⟩ := fixed_total C conn h
  obtain ⟨D,hD,g,hg,e'⟩ := common_scale G N
  refine ⟨D,hD,g,hg,fun x => ?_⟩
  apply Nat.mul_left_cancel (G (total x)).den_pos
  calc
    _ = C.W x * (G (total x)).den * D := by ac_rfl
    _ = (G (total x)).num * D * C.A x := by rw [e]; ac_rfl
    _ = _ := by rw [e' _ (bound x)]; ac_rfl

end R2D.Exchange
