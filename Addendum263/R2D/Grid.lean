import Std

/-!
# Addendum 263, Figures 3A and 4

A site is a pair of signed imbalances. Its weight relative to the peak is
a product of two binomial ratios. We compare integers after clearing
denominators. The cutoff multiplier may be any positive rational in
[271/100, 272/100]. The usual real inequality 2.71 < e < 2.72 is an
external analytic input to the interpretation.
-/

namespace R2D.Geometry.Grid

abbrev Site := Int × Int

/-- Numerator of the relative multiplicity at absolute imbalance i.
It becomes zero when the imbalance exceeds m. -/
def falling (m : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => falling m i * (m - i)

/-- Denominator of the same relative multiplicity. -/
def rising (m : Nat) : Nat → Nat
  | 0 => 1
  | i + 1 => rising m i * (m + i + 1)

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => fact n * (n + 1)

theorem falling_eq (m i : Nat) (hi : i ≤ m) :
    falling m i * fact (m-i) = fact m := by
  induction i with
  | zero => simp [falling]
  | succ i ih =>
    rw [falling, Nat.mul_assoc, Nat.mul_comm (m-i)]
    have step : fact (m-(i+1)) * (m-i) = fact (m-i) := by
      have eq : m-i = m-(i+1)+1 := by omega
      rw [eq, fact]
    rw [step, ih (by omega)]

theorem rising_eq (m i : Nat) : rising m i * fact m = fact (m+i) := by
  induction i with
  | zero => simp [rising]
  | succ i ih =>
    rw [rising, Nat.mul_right_comm, ih, ← Nat.add_assoc, fact]

/-- After cancelling (2m)! in C(2m,m+i)/C(2m,m), the factorial
formula is m!² / ((m-i)! (m+i)!). Here it is cross-multiplied. -/
theorem binomial_ratio (m i : Nat) (hi : i ≤ m) :
    falling m i * fact (m-i) * fact (m+i) = fact m * fact m * rising m i := by
  rw [falling_eq m i hi, ← rising_eq m i]
  ac_rfl

/-- The cutoff multiplier is p/q, so the threshold is q/p. -/
def Admits (m p q i j : Nat) : Prop :=
  rising m i * rising m j * q ≤ falling m i * falling m j * p

instance (m p q i j : Nat) : Decidable (Admits m p q i j) := by
  unfold Admits
  infer_instance

variable {m p q i j k : Nat}

theorem transpose (h : Admits m p q i j) : Admits m p q j i := by
  unfold Admits at *
  rw [Nat.mul_comm (rising m j), Nat.mul_comm (falling m j)]
  exact h

theorem step_in (h : Admits m p q (i+1) j) : Admits m p q i j := by
  unfold Admits at *
  apply Nat.le_of_mul_le_mul_right _ (show 0 < m+i+1 by omega)
  calc
    _ = rising m (i+1) * rising m j * q := by rw [rising]; ac_rfl
    _ ≤ falling m (i+1) * falling m j * p := h
    _ = falling m i * falling m j * p * (m-i) := by rw [falling]; ac_rfl
    _ ≤ _ := Nat.mul_le_mul_left _ (by omega)

/-- Moving inward cannot remove a site. -/
theorem inward (h : Admits m p q i j) (hk : k ≤ i) : Admits m p q k j := by
  induction i with
  | zero =>
    have : k = 0 := by omega
    subst k
    exact h
  | succ i ih =>
    by_cases he : k = i+1
    · rw [he]; exact h
    · exact ih (step_in h) (by omega)

/-- An excluded site on one axis bounds the entire grid. -/
theorem within {b : Nat} (cut : ¬ Admits m p q (b+1) 0)
    (h : Admits m p q i j) : i ≤ b := by
  by_cases he : i ≤ b
  · exact he
  · have hi : Admits m p q (b+1) j := inward h (by omega)
    exact False.elim (cut (transpose (inward (transpose hi) (Nat.zero_le j))))

theorem enlarge {a d : Nat} (hq : 0 < q) (bound : p * d ≤ a * q)
    (h : Admits m p q i j) : Admits m a d i j := by
  unfold Admits at *
  apply Nat.le_of_mul_le_mul_right _ hq
  calc
    _ = rising m i * rising m j * q * d := by ac_rfl
    _ ≤ falling m i * falling m j * p * d := Nat.mul_le_mul_right d h
    _ ≤ _ := by
      rw [Nat.mul_assoc (falling m i * falling m j),
          Nat.mul_assoc (falling m i * falling m j)]
      exact Nat.mul_le_mul_left _ bound

def axis (b : Nat) : List Int :=
  (List.range (2*b+1)).map fun (n : Nat) => (n : Int) - (b : Int)

theorem axis_mem {x : Int} {b : Nat} : x ∈ axis b ↔ x.natAbs ≤ b := by
  simp only [axis, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨n, hn, rfl⟩
    omega
  · intro h
    exact ⟨(x + (b : Int)).toNat, by omega, by omega⟩

def box (b : Nat) : List Site :=
  (axis b).flatMap fun x => (axis b).map fun y => (x,y)

theorem box_mem {x y : Int} {b : Nat} :
    (x,y) ∈ box b ↔ x.natAbs ≤ b ∧ y.natAbs ≤ b := by
  simp only [box, List.mem_flatMap, List.mem_map, axis_mem]
  constructor
  · rintro ⟨_, hx, _, hy, hxy⟩
    cases hxy
    exact ⟨hx, hy⟩
  · rintro ⟨hx, hy⟩
    exact ⟨x, hx, y, hy, rfl⟩

def grid (m b p : Nat) : List Site :=
  (box b).filter fun z => decide (Admits m p 100 z.1.natAbs z.2.natAbs)

/-- Every admitted pair is counted once, independently of its weight. -/
theorem grid_nodup (m b p : Nat) : (grid m b p).Nodup := by
  have ax : (axis b).Nodup := by
    unfold axis List.Nodup
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ List.nodup_range
    intro i j h eq
    exact h (by omega)
  unfold grid List.Nodup
  apply List.Pairwise.filter
  unfold box
  apply List.pairwise_flatMap.mpr
  constructor
  · intro a _
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ ax
    intro i j h eq
    exact h (congrArg Prod.snd eq)
  · apply List.Pairwise.imp _ ax
    intro a b hab x hx y hy eq
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hx
    obtain ⟨_, _, rfl⟩ := List.mem_map.mp hy
    exact hab (congrArg Prod.fst eq)

/-- Both rational endpoints give the same list, and the larger
multiplier already excludes the first axis point outside the box. -/
def Certified (m b count : Nat) : Prop :=
  (¬ Admits m 272 100 (b+1) 0) ∧ grid m b 271 = grid m b 272 ∧
  (grid m b 271).length = count

/-- The computed grid captures *all* signed pairs for any multiplier
in the bracket, including pairs beyond the enumerated square. -/
theorem exact_grid {b count : Nat} (cert : Certified m b count)
    (hq : 0 < q) (lo : 271*q ≤ p*100) (hi : p*100 ≤ 272*q) (x y : Int) :
    (x,y) ∈ grid m b 271 ↔ Admits m p q x.natAbs y.natAbs := by
  constructor
  · intro h
    exact enlarge (by decide : 0 < 100) lo
      (of_decide_eq_true (List.mem_filter.mp h).2)
  · intro h
    have h' := enlarge hq hi h
    rw [cert.2.1]
    exact List.mem_filter.mpr ⟨box_mem.mpr
      ⟨within cert.1 h', within cert.1 (transpose h')⟩, decide_eq_true h'⟩

theorem four_places : Certified 2 1 9 := by
  unfold Certified
  decide +kernel

theorem sixty_four_places : Certified 32 5 101 := by
  unfold Certified
  decide +kernel

theorem two_hundred_fifty_six_places : Certified 128 11 405 := by
  unfold Certified
  decide +kernel

/-- At fixed positive area a/d, the squares of the ruler steps are
a/(d*s) and a/(d*t). The conclusion is the strict inequality between
these fractions, written by cross multiplication. -/
theorem finer_ruler_squared {a d s t : Nat} (ha : 0 < a) (hd : 0 < d)
    (hs : 0 < s) (more : s < t) :
    0 < d*s ∧ a*(d*s) < a*(d*t) :=
  ⟨Nat.mul_pos hd hs, Nat.mul_lt_mul_of_pos_left
    (Nat.mul_lt_mul_of_pos_left more hd) ha⟩

/-- The four horizontal and vertical neighbors. -/
def neighbors (z : Site) : List Site :=
  [(z.1+1, z.2), (z.1-1, z.2), (z.1, z.2+1), (z.1, z.2-1)]

/-- The edge of the 101-site figure contains those sites with an
excluded neighbor. The same threshold as the grid tests each neighbor. -/
def edge : List Site :=
  (grid 32 5 271).filter fun z =>
    (neighbors z).any fun w => decide (¬Admits 32 271 100 w.1.natAbs w.2.natAbs)

def quarter : List Site :=
  [(5,0), (5,1), (5,2), (4,3), (4,4), (3,4), (2,5), (1,5)]

def turn (z : Site) : Site := (-z.2, z.1)

def lap : List Site :=
  quarter ++ quarter.map turn ++ quarter.map (turn ∘ turn) ++
    quarter.map (turn ∘ turn ∘ turn)

theorem all_mem (xs ys : List Site)
    (check : xs.all (fun x => decide (x ∈ ys)) = true) :
    ∀ x, x ∈ xs → x ∈ ys := by
  intro x hx
  exact of_decide_eq_true (List.all_eq_true.mp check x hx)

/-- The listed walk includes every boundary site and no other site. -/
theorem edge_coverage (z : Site) : z ∈ edge ↔ z ∈ lap :=
  ⟨all_mem edge lap (by decide +kernel) z,
   all_mem lap edge (by decide +kernel) z⟩

theorem thirty_two_sites :
    edge.length = 32 ∧ lap.length = 32 ∧ lap.Nodup := by decide +kernel

def squared (z : Site) : Int := z.1 * z.1 + z.2 * z.2

def profile : List Int := [25,26,29,25,32,25,29,26]

theorem readings :
    lap.map squared = profile ++ profile ++ profile ++ profile := by decide +kernel

def atTick (t : Nat) : Site :=
  lap[t % 32]'(by rw [thirty_two_sites.2.1]; exact Nat.mod_lt t (by decide))

theorem visit_edge (t : Nat) : atTick t ∈ edge :=
  (edge_coverage _).mpr (List.getElem_mem _)

theorem returns (t : Nat) : atTick (t+32) = atTick t := by
  simp [atTick, Nat.add_mod_right]

/-- A positive oriented area and at most one grid step on each axis
for every consecutive pair, including the step back to the start. -/
theorem counterclockwise_steps :
    ∀ i : Fin 32,
      let u := atTick i.val
      let v := atTick (i.val+1)
      u.2 * v.1 < u.1 * v.2 ∧
      (v.1-u.1).natAbs ≤ 1 ∧ (v.2-u.2).natAbs ≤ 1 := by
  decide +kernel

theorem exact_variation :
    squared (atTick 0) = 25 ∧ squared (atTick 4) = 32 := by decide +kernel

end R2D.Geometry.Grid
