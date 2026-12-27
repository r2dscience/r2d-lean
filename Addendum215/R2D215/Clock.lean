import Std

/-!
# Which clock agrees at every mark?

The list xs labels equally weighted phase marks. An integer clock h assigns
a positive count to each mark. A second table r represents its reciprocal
weights with one common denominator A, so h i * r i = A at every mark.

Clock totals and reciprocal denominators may differ between tables. All
normalizations are expressed by cross multiplication. The proofs concern
finite counts. Passing to a continuous ellipse with a specified geometric
phase is a separate analytical step.
-/
namespace R2D215.Clock

variable {ι : Type} {xs : List ι} {h w r s : ι → Nat} {A B : Nat}

/-- Total over the registered list, counting each appearance once. -/
def total (xs : List ι) (h : ι → Nat) : Nat := (xs.map h).sum

/-- Equal fractions of the respective totals, mark by mark. -/
def SameShare (xs : List ι) (h w : ι → Nat) : Prop :=
  ∀ i ∈ xs, h i * total xs w = w i * total xs h

/-- The positive product excludes a zero count in either table. -/
def Reciprocal (xs : List ι) (h r : ι → Nat) (A : Nat) : Prop :=
  0 < A ∧ ∀ i ∈ xs, h i * r i = A

private theorem positive_total (i : ι) (hi : i ∈ xs) (hp : 0 < h i) :
    0 < total xs h := by
  induction xs with
  | nil => simp at hi
  | cons j xs ih =>
    rw [show total (j::xs) h = h j + total xs h by simp [total]]
    rcases List.mem_cons.mp hi with hij | hx
    · subst j
      omega
    · have := ih hx
      omega

private theorem sum_scaled (a b : Nat) (eq : ∀ i ∈ xs, h i * a = w i * b) :
    total xs h * a = total xs w * b := by
  induction xs with
  | nil => simp [total]
  | cons i xs ih =>
    have head := eq i (by simp)
    have tail := ih (fun j hj => eq j (List.mem_cons_of_mem _ hj))
    simp only [total, List.map_cons, List.sum_cons, Nat.add_mul, head] at tail ⊢
    rw [tail]

private theorem shares_of_scaled (a b : Nat) (ha : 0 < a)
    (eq : ∀ i ∈ xs, h i * a = w i * b) : SameShare xs h w := by
  have totals := sum_scaled a b eq
  intro i hi
  apply Nat.mul_right_cancel ha
  calc
    _ = (h i * a) * total xs w := by ac_rfl
    _ = w i * (total xs w * b) := by rw [eq i hi]; ac_rfl
    _ = _ := by rw [← totals]; ac_rfl

/-- Agreement of the reciprocal shares forces agreement of the clock shares.
The proof permits different common denominators on the two sides. -/
theorem clock_of_reciprocal_shares (hr : Reciprocal xs h r A)
    (ws : Reciprocal xs w s B) (eq : SameShare xs r s) :
    SameShare xs h w := by
  by_cases hx : ∃ i, i ∈ xs
  · obtain ⟨i, hi⟩ := hx
    have ri : 0 < r i := by
      apply Nat.pos_of_ne_zero
      intro hn
      have := hr.2 i hi
      rw [hn, Nat.mul_zero] at this
      exact (Nat.ne_of_gt hr.1) this.symm
    apply shares_of_scaled (B * total xs r) (A * total xs s)
      (Nat.mul_pos ws.1 (positive_total i hi ri))
    intro j hj
    calc
      _ = h j * w j * (s j * total xs r) := by rw [← ws.2 j hj]; ac_rfl
      _ = _ := by rw [← eq j hj, ← hr.2 j hj]; ac_rfl
  · exact fun i hi => (hx ⟨i, hi⟩).elim

/-- The normalized reciprocal comparison is injective up to clock scale. -/
theorem reciprocal_shares_iff (hr : Reciprocal xs h r A)
    (ws : Reciprocal xs w s B) :
    SameShare xs r s ↔ SameShare xs h w := by
  have rh : Reciprocal xs r h A :=
    ⟨hr.1, fun i hi => by rw [Nat.mul_comm, hr.2 i hi]⟩
  have sw : Reciprocal xs s w B :=
    ⟨ws.1, fun i hi => by rw [Nat.mul_comm, ws.2 i hi]⟩
  exact ⟨clock_of_reciprocal_shares hr ws, clock_of_reciprocal_shares rh sw⟩

/-- At one common positive total, the entire normalized profile selects
the clock at every registered mark. -/
theorem fixed_total_iff (hr : Reciprocal xs h r A) (ws : Reciprocal xs w s B)
    (pos : 0 < total xs h) (same : total xs h = total xs w) :
    SameShare xs r s ↔ ∀ i ∈ xs, h i = w i := by
  rw [reciprocal_shares_iff hr ws]
  constructor
  · intro eq i hi
    have e := eq i hi
    rw [← same] at e
    exact Nat.mul_right_cancel pos e
  · intro eq i hi
    rw [eq i hi, same]


/-! ## The four registered marks

These are a discrete comparison of the four samples at phases
0, 1/4, 1/2, 3/4. They are not integrated quarter-period durations.
-/

def marks : List Nat := [0,1,2,3]
def clock : Nat → Nat
  | 0 => 4
  | 2 => 16
  | _ => 10

def exchanged : Nat → Nat
  | 0 => 16
  | 2 => 4
  | _ => 10

def angle (c : Nat → Nat) (i : Nat) := 80 / c i

/-- Both reciprocal comparisons use the same denominator 80. -/
theorem four_reciprocals :
    Reciprocal marks clock (angle clock) 80 ∧
    Reciprocal marks exchanged (angle exchanged) 80 := by
  constructor <;> constructor
  · decide
  · intro i hi
    simp [marks] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> decide
  · decide
  · intro i hi
    simp [marks] at hi
    rcases hi with rfl|rfl|rfl|rfl <;> decide

/-- The count tables and their reciprocal weights exchange two entries. -/
theorem four_profiles :
    marks.map clock = [4,10,16,10] ∧
    marks.map exchanged = [16,10,4,10] ∧
    marks.map (angle clock) = [20,8,5,8] ∧
    marks.map (angle exchanged) = [5,8,20,8] := by decide

/-- With four equal phase classes, B is 4²·80/(40·41) = 32/41
for both clocks. -/
theorem four_totals :
    total marks clock = 40 ∧ total marks exchanged = 40 ∧
    total marks (angle clock) = 41 ∧ total marks (angle exchanged) = 41 ∧
    marks.length^2 * 80 * 41 = 32 * total marks clock * total marks (angle clock) ∧
    marks.length^2 * 80 * 41 =
      32 * total marks exchanged * total marks (angle exchanged) := by decide

/-- Same reciprocal sum, different normalized profiles. -/
theorem exchanged_fails :
    ¬ SameShare marks (angle clock) (angle exchanged) := by
  intro eq
  have h := eq 0 (by simp [marks])
  revert h
  decide

end R2D215.Clock
