import Std

/-!
# 252. How Much Arithmetic Does Enclosure Determine?

A code consists of a list of *pairs* of reversible signed alternatives.
Its matrix sums the two members of every pair. Repetitions count.
-/

namespace R2D.Addendum252

variable {α : Type}

structure Gate (α : Type) where
  move : α → α
  back : α → α
  forward : ∀ j, move (back j) = j
  backward : ∀ j, back (move j) = j
  flips : α → Bool

def Gate.send (g : Gate α) (x : α × Bool) := (g.move x.1, g.flips x.1 ^^ x.2)
def Gate.undo (g : Gate α) (x : α × Bool) := (g.back x.1, g.flips (g.back x.1) ^^ x.2)

theorem reversible (g : Gate α) (x : α × Bool) :
    g.undo (g.send x) = x ∧ g.send (g.undo x) = x := by
  simp [Gate.send, Gate.undo, g.forward, g.backward]

abbrev Code (α : Type) := List (Gate α × Gate α)

variable [DecidableEq α]

def entry (g : Gate α) (r c : α) : Int :=
  if g.move c = r then (if g.flips c then -1 else 1) else 0

def net : Code α → α → α → Int
  | [], _, _ => 0
  | (g,h) :: l, r, c => entry g r c + entry h r c + net l r c

theorem net_append (l m : Code α) (r c : α) :
    net (l ++ m) r c = net l r c + net m r c := by
  induction l with
  | nil => simp [net]
  | cons a l ih => rcases a with ⟨g,h⟩; simp [net, ih, Int.add_assoc]

def exchange (i j c : α) := if c = j then i else if c = i then j else c

theorem exchange_twice (i j c : α) : exchange i j (exchange i j c) = c := by
  by_cases h : c = j
  · subst c; by_cases e : i = j <;> simp [exchange,e]
  · by_cases e : c = i
    · subst c; simp [exchange,h]
    · simp [exchange,h,e]

def swapGate (i j : α) (s : α → Bool) : Gate α :=
  ⟨exchange i j, exchange i j, exchange_twice i j, exchange_twice i j, s⟩

def unitPair (i j : α) (b : Bool) : Gate α × Gate α :=
  (swapGate i j (fun _ => b), swapGate i j (fun c => if c = j then b else !b))

theorem matrix_unit (i j r c : α) (b : Bool) :
    entry (unitPair i j b).1 r c + entry (unitPair i j b).2 r c =
      if i = r ∧ j = c then (if b then -2 else 2) else 0 := by
  by_cases e : c = j
  · subst c
    by_cases e' : i = r <;> cases b <;> simp [entry, unitPair, swapGate, exchange, e']
  · by_cases h : exchange i j c = r <;> cases b <;>
      simp [entry, unitPair, swapGate, e, Ne.symm e, h]

theorem copies (i j r c : α) (b : Bool) (n : Nat) :
    net (List.replicate n (unitPair i j b)) r c =
    if i = r ∧ j = c then (if b then -2 * (n : Int) else 2 * n) else 0 := by
  induction n with
  | zero => simp [net]
  | succ n ih =>
    rw [List.replicate_succ, net]
    have key := matrix_unit i j r c b
    simp only [unitPair] at key ih ⊢
    rw [key, ih]
    split <;> cases b <;> simp <;> omega

def scalar (i j : α) : Int → Code α
  | .ofNat n => List.replicate n (unitPair i j false)
  | .negSucc n => List.replicate (n+1) (unitPair i j true)

theorem scalar_entry (i j r c : α) (z : Int) :
    net (scalar i j z) r c = if i = r ∧ j = c then 2 * z else 0 := by
  cases z with
  | ofNat n => simp [scalar, copies]
  | negSucc n =>
    rw [scalar, copies, Int.negSucc_eq]
    split <;> simp <;> omega

/-- The active contribution of a concatenated list can be selected by its index. -/
theorem gather (f : α → Code α) (r c k : α) (z : Int)
    (support : ∀ i, net (f i) r c = if i = k then z else 0)
    (l : List α) (nd : l.Nodup) :
    net (l.flatMap f) r c = if k ∈ l then z else 0 := by
  induction l with
  | nil => simp [net]
  | cons i l ih =>
    obtain ⟨hi, hl⟩ := List.nodup_cons.mp nd
    rw [List.flatMap_cons, net_append, ih hl, support]
    by_cases e : i = k
    · subst i; simp [hi]
    · simp [e, Ne.symm e]

def program (A : α → α → Int) (l : List α) : Code α :=
  l.flatMap (fun i => l.flatMap (fun j => scalar i j (A i j)))

theorem program_correct (A : α → α → Int) (l : List α) (nd : l.Nodup)
    (r c : α) (hr : r ∈ l) (hc : c ∈ l) : net (program A l) r c = 2 * A r c := by
  have rows (i : α) : net (l.flatMap (fun j => scalar i j (A i j))) r c =
      if i = r then 2 * A r c else 0 := by
    have inner (j : α) : net (scalar i j (A i j)) r c =
        if j = c then (if i = r then 2 * A r c else 0) else 0 := by
      rw [scalar_entry]
      by_cases e : i = r <;> by_cases e' : j = c <;> simp [e,e']
    exact (gather (fun j => scalar i j (A i j)) r c c _ inner l nd).trans (if_pos hc)
  exact (gather _ r c r _ rows l nd).trans (if_pos hr)

theorem finite_program (n : Nat) (A : Fin n → Fin n → Int) :
    ∀ r c, net (program A (List.finRange n)) r c = 2 * A r c := by
  have all (r : Fin n) : r ∈ List.finRange n := by
    apply List.mem_iff_getElem.mpr
    exact ⟨r.val, by simp, by rw [List.getElem_finRange]; rfl⟩
  have nd : (List.finRange n).Nodup := by
    apply List.pairwise_iff_getElem.mpr
    intro i j hi hj h e
    have := congrArg Fin.val e
    simp at this
    omega
  exact fun r c => program_correct A _ nd r c (all r) (all c)

def straight (b : Bool) : Gate α := ⟨id,id,fun _ => rfl,fun _ => rfl,fun _ => b⟩

def padding (n : Nat) : Code α := List.replicate n (straight false, straight true)

theorem zero_padding (n : Nat) (r c : α) : net (padding n) r c = 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold padding at ih ⊢
    rw [List.replicate_succ, net, ih]
    by_cases e : c = r <;> simp [straight, entry, e]

/-- Exactly two branches per code entry, with the total number a power of two. -/
theorem binary_realization (n : Nat) (A : Fin n → Fin n → Int) :
    ∃ (l : Code (Fin n)) (b : Nat), l.length * 2 = 2^b ∧ ∀ r c, net l r c = 2 * A r c := by
  let l := program A (List.finRange n)
  refine ⟨l ++ padding (2^l.length - l.length), l.length + 1, ?_, ?_⟩
  · rw [Nat.pow_succ, List.length_append, padding, List.length_replicate]
    have : l.length < 2 ^ l.length := Nat.lt_two_pow_self
    omega
  · intro r c
    rw [net_append, zero_padding, Int.add_zero]
    exact finite_program n A r c

/- A 64-branch realization. Every branch rotates the four labels. A true
   component reverses orientation on that source pair. -/
abbrev Pattern := Bool × Bool × Bool × Bool

def pattern (a i : Nat) : Pattern :=
  if i < 16 then
    (decide (i%2 = 1), decide (i/2%2 = 1), decide (i/4%2 = 1), decide (i/8%2 = 1))
  else
    (decide (41 ≤ i), decide (41 ≤ i), decide (41 ≤ i), decide (40+a ≤ i))

def index (p : Pattern) : Nat :=
  p.1.toNat + 2*p.2.1.toNat + 4*p.2.2.1.toNat + 8*p.2.2.2.toNat

theorem full_support (a : Nat) (p : Pattern) : index p < 64 ∧ pattern a (index p) = p := by
  rcases p with ⟨w,x,y,z⟩
  cases w <;> cases x <;> cases y <;> cases z <;> simp [index, pattern]

def margins (a : Nat) : Nat × Nat × Nat × Nat :=
  let rows := (List.range 64).map (pattern a)
  (rows.countP (fun s => !s.1), rows.countP (fun s => !s.2.1),
   rows.countP (fun s => !s.2.2.1), rows.countP (fun s => !s.2.2.2))

set_option maxRecDepth 4096 in
theorem two_lists : margins 6 = (33,33,33,38) ∧ margins 24 = (33,33,33,56) := by
  decide

abbrev V := Int × Int × Int × Int

def step (a : Int) (v : V) : V := (a*v.2.2.2, v.1, v.2.1, v.2.2.1)

theorem fourth_power (a : Int) (v : V) :
    step a (step a (step a (step a v))) =
    (a*v.1, a*v.2.1, a*v.2.2.1, a*v.2.2.2) := by rfl

theorem cyclic_basis (a : Int) :
    let v : V := (1,0,0,0)
    step a v = (0,1,0,0) ∧ step a (step a v) = (0,0,1,0) ∧
    step a (step a (step a v)) = (0,0,0,1) := by simp [step]

theorem prime_step (a x : Nat) (h : x^4 % 5 = a % 5) : x^5 % 5 = (a*x) % 5 := by
  rw [Nat.pow_succ, Nat.mul_mod, h, ← Nat.mul_mod]

def fixedRoots (a : Nat) : List Nat := (List.range 5).filter (fun x => x^4 % 5 == a % 5)

theorem distinct_readings : fixedRoots 6 = [1,2,3,4] ∧ fixedRoots 24 = [] := by decide

/- Quadratic twists unramified outside 2,3, represented in the basis
   -1,2,3 of square classes. The two inner changes toggle -1 or 6. -/

abbrev Twist := Bool × Bool × Bool

def innerChange (d : Twist) (s t : Bool) : Twist :=
  (d.1 ^^ s, d.2.1 ^^ t, d.2.2 ^^ t)

def testAtFive (d : Twist) := d.2.1 ^^ d.2.2

theorem lift_classes (d e : Twist) :
    (∃ s t, innerChange d s t = e) ↔ testAtFive d = testAtFive e := by
  constructor
  · rintro ⟨s,t,rfl⟩
    simp [testAtFive, innerChange, Bool.xor_assoc, Bool.xor_comm, Bool.xor_left_comm]
  · intro h
    refine ⟨d.1 ^^ e.1, d.2.1 ^^ e.2.1, ?_⟩
    rcases d with ⟨x,y,z⟩
    rcases e with ⟨w,v,u⟩
    cases y <;> cases z <;> cases v <;> cases u <;> simp_all [testAtFive, innerChange]

theorem both_classes : testAtFive (false,false,false) ≠ testAtFive (false,true,false) := by
  decide

/-- Distance from a point to its transform equals the distance to the inverse transform. -/
theorem inverse_cost {S D : Type} (d : S → S → D) (f g : S → S)
    (symm : ∀ x y, d x y = d y x) (iso : ∀ x y, d (f x) (f y) = d x y)
    (inv : ∀ x, f (g x) = x) (x : S) : d x (f x) = d x (g x) := by
  calc
    d x (f x) = d (f x) x := symm _ _
    _ = d (f x) (f (g x)) := by rw [inv]
    _ = d x (g x) := iso _ _


/- Check that the actual list of alternatives, before dividing by two,
   acts by twice the quartic companion operator on arbitrary vectors. -/
def signed (b : Bool) (x : Int) := if b then -x else x

def total (rows : List Pattern) (flip : Pattern → Bool) (x : Int) :=
  (rows.map (fun p => signed (flip p) x)).sum

theorem signed_sum (rows : List Pattern) (flip : Pattern → Bool) (x : Int) :
    total rows flip x =
      (2 * (rows.countP (fun p => !flip p) : Int) - (rows.length : Int)) * x := by
  induction rows with
  | nil => simp [total]
  | cons p rows ih =>
    unfold total at ih ⊢
    rw [List.map_cons, List.sum_cons, ih, List.countP_cons, List.length_cons]
    cases e : flip p <;> simp [signed, Int.sub_mul, Int.add_mul, Int.mul_add] <;> omega

def branchSum (a : Nat) (v : V) : V :=
  let l := (List.range 64).map (pattern a)
  (total l (fun p => p.2.2.2) v.2.2.2, total l (fun p => p.1) v.1,
   total l (fun p => p.2.1) v.2.1, total l (fun p => p.2.2.1) v.2.2.1)

def twice (v : V) : V := (2*v.1,2*v.2.1,2*v.2.2.1,2*v.2.2.2)

theorem signed_action (a : Nat) (ha : a = 6 ∨ a = 24) (v : V) :
    branchSum a v = twice (step a v) := by
  have h : margins a = (33,33,33,32+a) := by
    rcases ha with rfl|rfl
    · exact two_lists.1
    · exact two_lists.2
  simp only [margins, Prod.mk.injEq] at h
  rcases h with ⟨h1,h2,h3,h4⟩
  simp only [branchSum, signed_sum, h1,h2,h3,h4, List.length_map, List.length_range,
    twice, step, ← Int.mul_assoc]
  have k : 2 * ((32+a : Nat) : Int) - (64 : Nat) = 2 * (a : Int) := by omega
  rw [k]
  rfl

end R2D.Addendum252
