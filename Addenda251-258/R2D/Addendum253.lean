import Std

/-! What the finite chart model proves. All analytic inputs are separated from
    the counts and the conditional closure argument. -/
namespace R2D.Addendum253

/- Independent binary choices. The unnormalized second moment is computed by
   summing the squares of all path endpoints, with a freely chosen start. -/
def mass : Nat → Nat
  | 0 => 1
  | n+1 => mass n + mass n

def energy : Nat → Int → Int
  | 0, z => z*z
  | n+1, z => energy n (z+1) + energy n (z-1)

theorem mass_count (n : Nat) : mass n = 2^n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [mass,ih,Nat.pow_succ,Nat.mul_two]

theorem energy_count (n : Nat) (z : Int) :
    energy n z = (2:Int)^n * (z*z + n) := by
  induction n generalizing z with
  | zero => simp [energy]
  | succ n ih =>
    rw [energy,ih,ih, ← Int.mul_add, Int.pow_succ, Int.mul_assoc]
    congr 1
    simp only [Int.add_mul,Int.mul_add,Int.sub_mul,Int.mul_sub,Int.one_mul,
      Int.mul_one,Int.natCast_succ]
    omega

theorem moment_at_zero (n : Nat) :
    energy n 0 = (mass n : Int)*n := by simp [energy_count,mass_count,Int.natCast_pow]

/-- For k=m+1 labels, k matching pairs score m, k*m other pairs score -1.
    First absolute positive/negative masses balance and the second sum is k²*m. -/
theorem score_moments (m : Nat) :
    ((m+1)*m = (m+1)*m*1) ∧
    ((m+1)*(m*m) + (m+1)*m*1 = (m+1)^2*m) := by
  constructor
  · simp
  · rw [Nat.mul_one,← Nat.mul_add,Nat.pow_two,Nat.mul_assoc, Nat.succ_mul m m]

/-- The three proper binary readings. -/
inductive Axis | x | y | parity deriving DecidableEq, Repr
def readAxis : Axis → Bool × Bool → Bool
  | .x, a => a.1
  | .y, a => a.2
  | .parity, a => a.1 ^^ a.2

theorem pair_injective (i j : Axis) (d : i ≠ j) (p q : Bool × Bool)
    (hi : readAxis i p = readAxis i q) (hj : readAxis j p = readAxis j q) :
    p = q := by
  obtain ⟨a,b⟩ := p
  obtain ⟨c,e⟩ := q
  cases i <;> cases j <;> first | exact False.elim (d rfl) |
    (cases a <;> cases b <;> cases c <;> cases e <;> simp_all [readAxis])

def pointFor (i j : Axis) (a b : Bool) : Bool × Bool :=
  match i,j with
  | .x,.y => (a,b)
  | .y,.x => (b,a)
  | .x,.parity => (a,a ^^ b)
  | .parity,.x => (b,a ^^ b)
  | .y,.parity => (a ^^ b,a)
  | .parity,.y => (a ^^ b,b)
  | _,_ => (a,b)

theorem pair_surjective (i j : Axis) (d : i ≠ j) (a b : Bool) :
    readAxis i (pointFor i j a b) = a ∧ readAxis j (pointFor i j a b) = b := by
  cases i <;> cases j <;> first | exact False.elim (d rfl) |
    (cases a <;> cases b <;> decide)

/-- Cancellation on one joint sample space, valid outside any common null set. -/
theorem forced_equality {R : Type} (add : R → R → R)
    (cancel : ∀ x y z, add x y = add x z → y = z)
    (x y z : R) (h : add x y = add x z) : y = z := cancel x y z h

/-- Zero, the three lines, and the plane. -/
inductive Cut | bot | line (i : Axis) | top deriving DecidableEq, Repr
open Cut Axis

def dim : Cut → Nat
  | bot => 0
  | line _ => 1
  | top => 2

def meet : Cut → Cut → Cut
  | bot,_ | _,bot => bot
  | top,c | c,top => c
  | line i,line j => if i = j then line i else bot

def join : Cut → Cut → Cut
  | top,_ | _,top => top
  | bot,c | c,bot => c
  | line i,line j => if i = j then line i else top

theorem modular_rank (p q : Cut) : dim (meet p q) + dim (join p q) = dim p + dim q := by
  cases p <;> cases q <;> simp [dim,meet,join]
  rename_i i j
  by_cases h : i = j <;> simp [h,dim]

theorem diamond :
    meet (line x) (join (line y) (line parity)) ≠
    join (meet (line x) (line y)) (meet (line x) (line parity)) := by decide

/-- Each pair of distinct lines realizes all four subsets of the two assignments. -/
def event (i j : Axis) (a b : Bool) : Cut :=
  if a then (if b then top else line i) else (if b then line j else bot)

theorem event_rank (i j : Axis) (a b : Bool) :
    dim (event i j a b) = a.toNat + b.toNat := by cases a <;> cases b <;> rfl

theorem event_lattice (i j : Axis) (h : i ≠ j) (a b c d : Bool) :
    meet (event i j a b) (event i j c d) = event i j (a && c) (b && d) ∧
    join (event i j a b) (event i j c d) = event i j (a || c) (b || d) := by
  have k := Ne.symm h
  cases a <;> cases b <;> cases c <;> cases d <;> simp [meet, join, event, h, k]

/-- Outside the two selected lines a common scalar sample could only give
    one sum. Both assignments here give that sum at equal weights. -/
theorem symmetric_sum (hi lo c : Int) :
    c*hi+c*lo = c*lo+c*hi := Int.add_comm _ _

/-- Bounded carries for a fixed coefficient, as opposed to transfer of a block. -/
theorem bounded_carry {L x y : Nat} (hx : x < L) (hy : y < L) (m : Nat) :
    (m*x+y)/L ≤ m := by
  have hp : 0 < L := by omega
  apply Nat.le_of_lt_succ
  apply (Nat.div_lt_iff_lt_mul hp).mpr
  rw [Nat.succ_mul]
  exact Nat.add_lt_add_of_le_of_lt (Nat.mul_le_mul_left _ (Nat.le_of_lt hx)) hy

theorem full_block {L y : Nat} (hy : y < L) (x : Nat) :
    (L*x+y)/L = x := by
  have hp : 0 < L := by omega
  rw [Nat.mul_add_div hp, Nat.div_eq_of_lt hy,Nat.add_zero]

/-! Why an affine model with invisible translations cannot just be declared
    natural under every permutation of the eight points. -/
abbrev Cube := Bool × Bool × Bool
def translation (p : Cube) : Cube := (p.1,p.2.1,!p.2.2)
def conditional (p : Cube) : Cube :=
  if p.1 then (p.1,p.2.2,p.2.1) else p
def shear (p : Cube) : Cube := (p.1,p.2.1 ^^ p.1,p.2.2 ^^ p.1)

theorem conditional_twice : conditional ∘ conditional = id := by
  funext p
  rcases p with ⟨a,b,c⟩
  cases a <;> rfl

theorem translation_twice : translation ∘ translation = id := by
  funext p
  rcases p with ⟨a,b,c⟩
  cases c <;> rfl

theorem shear_factor :
    translation ∘ (conditional ∘ (translation ∘ conditional)) = shear := by
  funext p
  rcases p with ⟨a,b,c⟩
  cases a <;> cases b <;> cases c <;> rfl

theorem shear_changes_reading :
    ∃ p q : Cube, p.2.1 = q.2.1 ∧ (shear p).2.1 ≠ (shear q).2.1 :=
  ⟨(false,false,false),(true,false,false),rfl,by decide⟩

/-- The only group laws required are the displayed instances of composition. -/
theorem invisible_shear {Y : Type} (act : (Cube → Cube) → Y → Y)
    (unit : ∀ z, act id z = z)
    (t : ∀ g z, act (translation ∘ g) z = act translation (act g z))
    (h : ∀ g z, act (conditional ∘ g) z = act conditional (act g z))
    (invisible : ∀ z, act translation z = z) (z : Y) :
    act shear z = z := by
  rw [← shear_factor,t,invisible,h,t,invisible,← h,conditional_twice,unit]

/-- A reversal of the two lines leaves their sum score unchanged. -/
theorem weighted_gap (a b h l : Int) :
    (a*h+b*l) - (a*l+b*h) = (a-b)*(h-l) := by
  simp only [Int.sub_mul,Int.mul_sub]
  omega

/-! The zero-height obstruction, stated for arbitrary value types.
    The rules are hypotheses on an input system, never global axioms. -/
structure Background (C V : Type) where
  zero : V
  add : V → V → V
  le : V → V → Prop
  zero_add : add zero zero = zero
  nonnegative_pair : ∀ a b, le (add a b) zero → a = zero ∧ b = zero
  h : C → V
  infimum : C → C → C
  supremum : C → C → C
  shift : C → C → Prop
  tends : (Nat → C) → C → Prop
  basic : C → Prop
  basic_zero : ∀ a, basic a → h a = zero
  submod : ∀ a b, le (add (h (infimum a b)) (h (supremum a b))) (add (h a) (h b))
  preserved : ∀ a b, shift a b → h b = h a
  closed : ∀ s x, tends s x → (∀ n, h (s n) = zero) → h x = zero

variable {C V : Type} (W : Background C V)

inductive Generated : C → Prop where
  | chart (x) : W.basic x → Generated x
  | cap {a b} : Generated a → Generated b → Generated (W.infimum a b)
  | cup {a b} : Generated a → Generated b → Generated (W.supremum a b)
  | move {a b} : Generated a → W.shift a b → Generated b
  | limit {s b} : (∀ n, Generated (s n)) → W.tends s b → Generated b

theorem neutral_pair {a b : C} (ha : W.h a = W.zero) (hb : W.h b = W.zero) :
    W.h (W.infimum a b) = W.zero ∧ W.h (W.supremum a b) = W.zero := by
  have h := W.submod a b
  rw [ha,hb,W.zero_add] at h
  exact W.nonnegative_pair _ _ h

theorem neutral {a : C} (h : Generated W a) : W.h a = W.zero := by
  induction h with
  | chart a ha => exact W.basic_zero a ha
  | cap _ _ ha hb => exact (neutral_pair W ha hb).1
  | cup _ _ ha hb => exact (neutral_pair W ha hb).2
  | move _ hs ha => exact (W.preserved _ _ hs).trans ha
  | limit _ hl ih => exact W.closed _ _ hl ih

theorem outside {a : C} (h : W.h a ≠ W.zero) : ¬Generated W a :=
  fun g => h (neutral W g)

theorem reduction_test {R : Type} (before after : C → C → R)
    (law : ∀ a b, W.h a = W.zero → W.h b = W.zero → before a b = after a b)
    {a b : C} (change : before a b ≠ after a b) (ha : Generated W a) :
    ¬Generated W b :=
  fun hb => change (law _ _ (neutral W ha) (neutral W hb))

end R2D.Addendum253
