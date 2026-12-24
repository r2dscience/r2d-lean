import R2D195

open R2D195

example : offset (11 : ZMod 12) 2 = 3 := by decide

example : Fintype.card {p : ZMod 12 × ZMod 12 // offset p.1 p.2 = 3} = 12 :=
  (pair_count (3 : ZMod 12)).trans (ZMod.card 12)

example : ¬∃ f : ZMod 12 → ZMod 12 → ZMod 12,
    (∀ a b, f a b = f b a) ∧ (∀ a b t, f (a+t) (b+t) = f a b + t) :=
  no_symmetric_selector (6 : ZMod 12) (by decide) (by decide)

example (x : Fin 5 → ZMod 12) :
    ZMod 12 ≃ {y : Fin 5 → ZMod 12 //
      ∀ i j, offset (x i) (x j) = offset (y i) (y j)} :=
  profileFiber 0 x

/-! Four-position clocks and the larger comparison table. -/

example : Fintype.card {p : (ZMod 4 × ZMod 4) × (ZMod 4 × ZMod 4) //
    p.1 ≠ p.2 ∧ offset p.1.1 p.1.2 = offset p.2.1 p.2.2} = 48 := by
  rw [substitution_count, ZMod.card]; decide

example (I G : Type) [Fintype I] [DecidableEq I] [AddCommGroup G] [Fintype G]
    [DecidableEq G] (p : I) (roles : Fintype.card I = 4) (marks : Fintype.card G = 4) :
    Fintype.card {D : I → I → G // ∀ i j k, D i j + D j k = D i k} = 64 := by
  rw [table_count p, roles, marks]
  decide

example : Fintype.card {p : ZMod 4 × ZMod 4 // offset p.1 p.2 = 1} = 4 := by
  rw [pair_count, ZMod.card]

example : offset (3 : ZMod 4) 0 = 1 := by decide

example : (3 : ℤ) • clockMark 3 1 = (3 : ℤ) • clockMark 3 0 := by
  rw [clockMark_smul, clockMark_smul, clockMark_eq 3 _ _ (by decide)]
  decide

example : clockMark 3 1 ≠ clockMark 3 0 := by
  rw [Ne, clockMark_eq 3 _ _ (by decide)]
  decide

example (n : ℕ) : Nat.Coprime 3 (2^n) :=
  Nat.Coprime.pow_right n (by decide)

/-! Two turns and an exact output. -/

example : CarriesDistinct 2 1 2 :=
  (distinct_iff 2 1 2 (by decide)).mpr ((exact_iff 2 2 (by decide)).mpr (by decide))

example : ¬ Carries 2 1 1 := by rw [exact_iff 2 1 (by decide)]; decide

example : ¬ Carries 2 1 3 := by rw [exact_iff 2 3 (by decide)]; decide

example : Carries 2 1 4 := two_turn_doublings 1

example : ¬ Carries 0 1 200 := no_fixed_finite_choice _ (by decide)

example : Carries 0 0 3 := same_target 0 3 (by decide)

example : Carries (-3) 1 6 := (exact_iff _ _ (by decide)).mpr (by decide)

example (k : ℤ) : (Carries k 1 2 ∧ Carries k 1 3) ↔ k = 1 ∨ k = -1 :=
  coprime_sizes _ _ _ (by decide) (by decide) (by decide)

/-! Different required outputs and a strict inequality under composition. -/

example : leastSize 6 1 = 6 ∧ leastSize 6 2 = 3 ∧
    leastSize 6 3 = 2 ∧ leastSize 6 6 = 1 := by decide

example : CarriesDistinct 6 2 3 := by
  rw [distinct_iff _ _ _ (by decide), carries_iff _ _ _ (by decide)]
  decide

example : ¬ Carries 6 2 2 := by rw [carries_iff _ _ _ (by decide)]; decide

example : leastSize 2 2 < leastSize 2 1 * leastSize 1 2 := by decide

example : Carries 2 2 2 :=
  compose_sizes (l:=1) (r:=2) (s:=1) (by decide) (by decide)
    ((exact_iff 2 2 (by decide)).mpr (by decide))
    ((carries_iff 1 2 1 (by decide)).mpr (by decide))

/-! The upper and lower pole use the same projection. -/

example : hopf (1,0) = (0,1) := by simp [hopf]

example : hopf (0,1) = (0,-1) := by simp [hopf]
