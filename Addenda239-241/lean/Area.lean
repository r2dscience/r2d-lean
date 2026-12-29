/-
  R²D Addendum 239. Continuous gravitational geometry from discrete multiplicity.
  Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

namespace R2D.A239

/-! Finite comparisons. Ratios are stored as cross products, with no rounding. -/

def fact : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * fact n

theorem fact_pos (n : Nat) : 0 < fact n := by
  induction n with
  | zero => decide
  | succ n ih => exact Nat.mul_pos (Nat.succ_pos n) ih

/-- The equation for c = (u+v)!/(u! v!). -/
def Binomial (u v c : Nat) : Prop := c * (fact u * fact v) = fact (u+v)

/-- The peak and first neighbor at resolution m = s+1. -/
theorem peak_ratio {a b s : Nat} (ha : Binomial (s+1) (s+1) a)
    (hb : Binomial (s+2) s b) : a * (s+1) = b * (s+2) := by
  apply Nat.mul_right_cancel (Nat.mul_pos (fact_pos (s+1)) (fact_pos s))
  unfold Binomial at ha hb
  calc
    _ = a * (fact (s+1) * fact (s+1)) := by simp only [fact]; ac_rfl
    _ = b * (fact (s+2) * fact s) := by
      rw [ha,hb,show s+1+(s+1)=s+2+s by omega]
    _ = _ := by simp only [fact]; ac_rfl

/-- t jointly admitted positions. Exactly n use the peak comparison. -/
def receiving (a b t n : Nat) : Nat := a^n * b^(t-n)

/-- The same t positions are used on both sides. Rectangular admission
of native assignments gives the two products in the definition above. -/
theorem common_ratio {a b t n m k : Nat} (peak : a*m = b*(m+1))
    (within : n+k ≤ t) :
    receiving a b t (n+k) * m^k = receiving a b t n * (m+1)^k := by
  have h := congrArg (fun z : Nat => z^k) peak
  simp only [Nat.mul_pow] at h
  unfold receiving
  rw [Nat.pow_add, show t-n = k + (t-(n+k)) by omega, Nat.pow_add]
  calc
    _ = (a^k * m^k) * (a^n * b^(t-(n+k))) := by ac_rfl
    _ = _ := by rw [h]; ac_rfl

theorem ratio_strict {m k : Nat} (hk : 0 < k) : m^k < (m+1)^k :=
  Nat.pow_lt_pow_left (Nat.lt_succ_self m) (by omega)

/-- The common ratio has denominator m^k even after reduction. -/
theorem ratio_reduced (m k : Nat) : Nat.gcd (m^k) ((m+1)^k) = 1 := by
  apply Nat.gcd_pow_right_of_gcd_eq_one
  apply Nat.gcd_pow_left_of_gcd_eq_one
  rw [Nat.add_comm m 1, Nat.gcd_add_self_right, Nat.gcd_one_right]

theorem numerator_residue {m : Nat} (hm : 1 < m) (k : Nat) :
    (m+1)^k % m = 1 := by
  have h : (m+1)%m = 1 := by
    rw [Nat.mod_eq_sub_mod (by omega), show m+1-m=1 by omega, Nat.mod_eq_of_lt hm]
  induction k with
  | zero => exact Nat.mod_eq_of_lt hm
  | succ k ih => rw [Nat.pow_succ, Nat.mul_mod, ih, h, Nat.one_mul, Nat.mod_eq_of_lt hm]

/-- No nontrivial forward comparison at m > 1 is an integer multiple. -/
theorem no_integer_ratio {m k : Nat} (hm : 1 < m) (hk : 0 < k) (d : Nat) :
    (m+1)^k ≠ d * m^k := by
  intro h
  have h1 := numerator_residue hm k
  rw [h] at h1
  cases k with
  | zero => omega
  | succ k => rw [Nat.pow_succ, ← Nat.mul_assoc, Nat.mul_mod_left] at h1; omega

theorem no_integer_increase {w v m k : Nat} (hw : 0 < w)
    (hm : 1 < m) (hk : 0 < k) (eq : v*m^k = w*(m+1)^k) (d : Nat) :
    v ≠ w*d := by
  intro h
  rw [h, Nat.mul_assoc] at eq
  exact no_integer_ratio hm hk d (Nat.mul_left_cancel hw eq.symm)

/-! Open rational cuts. The two predicates of a cut encode positive-
denominator comparisons a/b < s and s < a/b. Only the stated density
properties are used. No representation of real numbers is required. -/

structure Cut where
  below : Nat → Nat → Prop
  above : Nat → Nat → Prop
  belowRoom : ∀ a b, 0 < b → below a b →
    ∃ c d, 0 < d ∧ below c d ∧ a*d < c*b
  aboveRoom : ∀ a b, 0 < b → above a b →
    ∃ c d, 0 < d ∧ above c d ∧ c*b < a*d

/-- lower m a b means a/b < x_m. upper m a b means x_m < a/b. -/
structure Reading where
  lower : Nat → Nat → Nat → Prop
  upper : Nat → Nat → Nat → Prop

def Tends (x : Reading) (s : Cut) : Prop :=
  (∀ a b, 0 < b → s.below a b → ∃ M, ∀ m ≥ M, x.lower m a b) ∧
  (∀ a b, 0 < b → s.above a b → ∃ M, ∀ m ≥ M, x.upper m a b)

def normalized (k : Nat → Nat) : Reading where
  lower m a b := a*m < b*k m
  upper m a b := b*k m < a*m

/-- Input for x_m = k_m log(1+1/m). The four implications are exactly
the comparisons supplied by k_m/(m+1) ≤ x_m ≤ k_m/m for m positive. -/
structure Bounds (k : Nat → Nat) (x : Reading) : Prop where
  inLower : ∀ m a b, 0 < m → 0 < b → a*(m+1) < b*k m → x.lower m a b
  outLower : ∀ m a b, 0 < m → 0 < b → x.lower m a b → a*m < b*k m
  inUpper : ∀ m a b, 0 < m → 0 < b → b*k m < a*m → x.upper m a b
  outUpper : ∀ m a b, 0 < m → 0 < b → x.upper m a b → b*k m < a*(m+1)

theorem room {a b c d m : Nat} (gap : a*d < c*b) (large : a*d ≤ m) :
    a*(m+1)*d ≤ c*m*b := by
  calc
    _ = a*d*m + a*d := by rw [Nat.mul_succ,Nat.add_mul]; ac_rfl
    _ ≤ a*d*m + m := Nat.add_le_add_left large _
    _ = (a*d+1)*m := (Nat.succ_mul _ _).symm
    _ ≤ c*b*m := Nat.mul_le_mul_right _ gap
    _ = _ := by ac_rfl

/-- Transfer in both directions, at every target described by an open cut. -/
theorem limit_transfer {k : Nat → Nat} {x : Reading} (h : Bounds k x) (s : Cut) :
    Tends x s ↔ Tends (normalized k) s := by
  constructor
  · rintro ⟨lo,hi⟩
    constructor
    · intro a b hb below
      obtain ⟨M,hM⟩ := lo a b hb below
      refine ⟨M+1,?_⟩
      intro m hm
      exact h.outLower _ _ _ (by omega) hb (hM m (by omega))
    · intro a b hb above
      obtain ⟨c,d,hd,above',gap⟩ := s.aboveRoom a b hb above
      obtain ⟨M,hM⟩ := hi c d hd above'
      refine ⟨M+c*b+1,?_⟩
      intro m hm
      have t := h.outUpper m c d (by omega) hd (hM m (by omega))
      apply Nat.lt_of_mul_lt_mul_right (a := d)
      calc
        b*k m*d = d*k m*b := by ac_rfl
        _ < c*(m+1)*b := Nat.mul_lt_mul_of_pos_right t hb
        _ ≤ a*m*d := room gap (by omega)
  · rintro ⟨lo,hi⟩
    constructor
    · intro a b hb below
      obtain ⟨c,d,hd,below',gap⟩ := s.belowRoom a b hb below
      obtain ⟨M,hM⟩ := lo c d hd below'
      refine ⟨M+a*d+1,?_⟩
      intro m hm
      have t : c*m < d*k m := hM m (by omega)
      apply h.inLower _ _ _ (by omega) hb
      apply Nat.lt_of_mul_lt_mul_right (a := d)
      calc
        a*(m+1)*d ≤ c*m*b := room gap (by omega)
        _ < d*k m*b := Nat.mul_lt_mul_of_pos_right t hb
        _ = b*k m*d := by ac_rfl
    · intro a b hb above
      obtain ⟨M,hM⟩ := hi a b hb above
      refine ⟨M+1,?_⟩
      intro m hm
      exact h.inUpper _ _ _ (by omega) hb (hM m (by omega))

/-- Arbitrarily narrow intervals around the common positive target.
The two bracket endpoints have been given a common denominator. -/
def Tight (s : Cut) : Prop :=
  ∀ d, 0 < d → ∃ a b c, 0 < b ∧ s.below a b ∧ s.above c b ∧ d*c ≤ d*a+b

/-- An arbitrarily small upper bound for a nonnegative reading. -/
def Vanishes (x : Reading) : Prop :=
  ∀ d, 0 < d → ∃ M, ∀ m ≥ M, x.upper m 1 d

theorem bracket_difference {a b c d m u v : Nat} (hd : 0 < d)
    (narrow : d*c ≤ d*a+b) (lo : a*m < b*u) (hi : b*v < c*m) :
    d*(v-u) < m := by
  have h₁ : d*a*m < d*b*u := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left lo hd
  have h₂ : d*b*v < d*c*m := by
    rw [Nat.mul_assoc,Nat.mul_assoc]
    exact Nat.mul_lt_mul_of_pos_left hi hd
  have h₃ : d*c*m ≤ d*a*m+b*m := by
    rw [← Nat.add_mul]
    exact Nat.mul_le_mul_right m narrow
  apply Nat.lt_of_mul_lt_mul_left (a := b)
  rw [← Nat.mul_assoc, Nat.mul_comm b d, Nat.mul_sub]
  have h₄ : 0 < b*m := by
    have hb : 0 < b := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.zero_mul] at lo; omega)
    have hm : 0 < m := Nat.pos_of_ne_zero (by intro e; rw [e,Nat.mul_zero] at hi; omega)
    exact Nat.mul_pos hb hm
  omega

/-- Includes the adjacent-mark case for any two sequences whose normalized
counts have the same positive limit. The proof uses no expansion in 1/m. -/
theorem adjacent_vanishes {u v : Nat → Nat} {s : Cut} {x : Reading}
    (tight : Tight s) (left : Tends (normalized u) s)
    (right : Tends (normalized v) s) (h : Bounds (fun m => v m-u m) x) :
    Vanishes x := by
  intro d hd
  obtain ⟨a,b,c,hb,ha,hc,hn⟩ := tight d hd
  obtain ⟨K,hK⟩ := left.1 a b hb ha
  obtain ⟨L,hL⟩ := right.2 c b hb hc
  refine ⟨K+L+1,?_⟩
  intro m hm
  apply h.inUpper _ _ _ (by omega) hd
  rw [Nat.one_mul]
  exact bracket_difference hd hn (hK m (by omega)) (hL m (by omega))

/-! Equal subdivision in the squared-threshold coordinate. A, B, D
encode endpoints A/D and B/D. All intermediate numerators have common
denominator r*D. The letter r counts subintervals. -/

def grid (A B r i : Nat) : Nat := r*A + i*(B-A)

theorem grid_endpoints {A B : Nat} (r : Nat) (le : A ≤ B) :
    grid A B r 0 = r*A ∧ grid A B r r = r*B := by
  simp only [grid,Nat.zero_mul,Nat.add_zero]
  rw [← Nat.mul_add,Nat.add_sub_of_le le]
  exact ⟨trivial,rfl⟩

theorem grid_increment (A B r i : Nat) :
    grid A B r (i+1) = grid A B r i + (B-A) := by
  simp only [grid, Nat.succ_mul,Nat.add_assoc]

theorem fine_grid {A B D : Nat} (h : A < B) (hd : 0 < D) (q : Nat) :
    ∃ r, 0 < r ∧ grid A B r 0 = r*A ∧ grid A B r r = r*B ∧
      ∀ i, i < r → grid A B r i < grid A B r (i+1) ∧
        q*(grid A B r (i+1) - grid A B r i) < r*D := by
  let r := q*(B-A)+1
  have e := grid_endpoints r (Nat.le_of_lt h)
  refine ⟨r,Nat.succ_pos _,e.1,e.2,?_⟩
  intro i _
  rw [grid_increment, Nat.add_sub_cancel_left]
  have hle : r ≤ r*D := Nat.le_mul_of_pos_right _ hd
  dsimp [r] at *
  omega

/-! A concrete exact threshold test using the m = 4 binomial row. -/

def row4 : List Nat := [1,8,28,56,70,56,28,8,1]

def count4 (weight : Nat) : Nat :=
  (row4.flatMap fun a => row4.filter fun b => 70*weight ≤ a*b).length

theorem binomial_four :
    row4 = (List.range 9).map (fun i => fact 8 / (fact i * fact (8-i))) := by
  decide

theorem marks_four :
    count4 56 = 5 ∧ count4 28 = 13 ∧ count4 8 = 29 := by
  decide

/-! Whole adjacent marks. Four distinct axial labels enter together. -/

theorem count_bonus {X : Type} [DecidableEq X] {P Q : X → Bool}
    (mono : ∀ x, P x = true → Q x = true)
    (extra : List X) (all : List X) (unique : extra.Nodup)
    (bonus : ∀ x ∈ extra, x ∈ all ∧ P x = false ∧ Q x = true) :
    all.countP P + extra.length ≤ all.countP Q := by
  induction extra generalizing all with
  | nil => exact List.countP_mono_left (fun x _ => mono x)
  | cons a t ih =>
    obtain ⟨ha,pa,qa⟩ := bonus a (by simp)
    obtain ⟨hn,ht⟩ := List.nodup_cons.mp unique
    have rest := ih (all.erase a) ht (by
      intro x hx
      have ne : x ≠ a := by intro e; exact hn (e ▸ hx)
      rw [List.mem_erase_of_ne ne]
      exact bonus x (List.mem_cons_of_mem _ hx))
    have eq (p : X → Bool) : all.countP p = (a :: all.erase a).countP p := by
      simp only [List.countP_eq_length_filter]
      exact ((List.perm_cons_erase ha).filter p).length_eq
    rw [eq P,eq Q]
    simp only [List.countP_cons,pa,qa,List.length_cons]
    simp
    omega

def axes (r : Nat) : List (Int × Int) :=
  [(r,0), (-(r : Int),0), (0,r), (0,-(r : Int))]

def admitted (B : Nat → Nat) (r : Nat) (a : Int × Int) : Bool :=
  decide (B 0 * B r ≤ B a.1.natAbs * B a.2.natAbs)

/-- B is the binomial weight at absolute coordinate. Only its positive
peak and the strict drop at the marks in question are needed. The list
can enumerate the full signed square in any order. -/
theorem axial_growth {B : Nat → Nat} {j : Nat} (peak : 0 < B 0)
    (drop : B (j+1) < B j) (all : List (Int × Int))
    (covers : ∀ x ∈ axes (j+1), x ∈ all) :
    all.countP (admitted B j) + 4 ≤ all.countP (admitted B (j+1)) := by
  have strict := Nat.mul_lt_mul_of_pos_left drop peak
  apply count_bonus (extra := axes (j+1))
  · intro x h
    simp only [admitted,decide_eq_true_eq] at *
    omega
  · simp [axes,List.nodup_cons]; omega
  · intro x hx
    refine ⟨covers x hx,?_⟩
    simp [axes] at hx
    have e : (↑j + (1 : Int)).natAbs = j+1 := by omega
    rcases hx with rfl|rfl|rfl|rfl <;> simp [admitted,e,Nat.mul_comm] at strict ⊢ <;> omega

/-! Arbitrary limiting coordinates. The ambient theory supplies a positive
share whose r-fold sum is the required difference. In real squared radius
coordinates this is (y²−x²)/r. No individual finite mark is subdivided. -/

def steps {E : Type} (add : E → E → E) (start share : E) : Nat → E
  | 0 => start
  | n+1 => add (steps add start share n) share

theorem steps_shift {E : Type} (add : E → E → E) (zero : E)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (right : ∀ x, add x zero = x) (start share : E) (r : Nat) :
    steps add start share r = add start (steps add zero share r) := by
  induction r with
  | zero => exact (right start).symm
  | succ r ih => rw [steps, ih, assoc, steps]

theorem equal_subdivision {E : Type} (add : E → E → E) (zero : E)
    (assoc : ∀ x y z, add (add x y) z = add x (add y z))
    (right : ∀ x, add x zero = x)
    (cancel : ∀ x y z, add x y = add x z → y = z)
    (lt : E → E → Prop) (u v share : E) (r : Nat)
    (advance : ∀ x, lt x (add x share))
    (division : add u (steps add zero share r) = v) :
    ∃ f : Nat → E, f 0 = u ∧ f r = v ∧
      ∀ i, i < r → lt (f i) (f (i+1)) ∧
        ∀ d, add (f i) d = f (i+1) ↔ d = share := by
  refine ⟨steps add u share,rfl,(steps_shift add zero assoc right u share r).trans division,?_⟩
  intro i _
  refine ⟨advance _,?_⟩
  intro d
  exact ⟨fun h => cancel _ _ _ h, fun h => by rw [h,steps]⟩

end R2D.A239
