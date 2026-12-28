/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
At a split (b,c), U sums over removals and D sums over insertions.
Weights count positions. Diagonal n of the Pascal grid supplies the
contrast of order n. The iterated lift t levels higher is scaled by t!
because the t deleted positions are ordered.
-/
namespace R2D.Addendum237.Lifts

abbrev Profile := Nat → Nat → Int

def U (f : Profile) (b c : Nat) : Int :=
  b * f (b-1) c + c * f b (c-1)

def D (f : Profile) (b c : Nat) : Int :=
  ((b:Int)+1) * f (b+1) c + ((c:Int)+1) * f b (c+1)

/-- The two orders of composition differ by the full incidence count. -/
theorem commutator (f : Profile) (b c : Nat) :
    D (U f) b c = U (D f) b c + 2*((b:Int)+c+1)*f b c := by
  rw [show (2:Int) = 1+1 by decide]
  cases b <;> cases c <;>
    simp only [D,U,Nat.succ_eq_add_one,Nat.add_sub_cancel,Nat.zero_sub,
      Int.natCast_zero, Int.natCast_add, Int.natCast_one,
      Int.mul_add,Int.add_mul,Int.one_mul,Int.zero_mul,Int.add_zero,Int.zero_add,
      Int.mul_comm,Int.mul_assoc,Int.mul_left_comm] <;> omega

/-- Pascal's triangle, with indices giving the two complementary counts. -/
def pascal : Nat → Nat → Int
  | 0, _ => 1
  | _+1, 0 => 1
  | b+1, c+1 => pascal b (c+1) + pascal (b+1) c

theorem expand (b c : Nat) :
    pascal (b+1) (c+1) = pascal b (c+1) + pascal (b+1) c := by rw [pascal]

theorem pascal_balance (b c : Nat) :
    ((b:Int)+1) * pascal (b+1) c = ((c:Int)+1) * pascal b (c+1) := by
  induction b generalizing c with
  | zero =>
    induction c with
    | zero => simp [pascal]
    | succ c ih =>
      simp only [pascal,Int.natCast_zero,Int.zero_add,Int.natCast_add,
        Int.natCast_one,Int.one_mul,Int.mul_one] at ih ⊢
      omega
  | succ b ih =>
    induction c with
    | zero =>
      have h := ih 0
      simp only [pascal,Int.natCast_zero,Int.zero_add,Int.natCast_add,
        Int.natCast_one,Int.one_mul,Int.mul_one] at h ⊢
      omega
    | succ c recu =>
      have h := ih (c+1)
      rw [expand (b+1) c, expand b (c+1)]
      rw [expand b c] at h recu ⊢
      simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,Int.add_mul,
        Int.one_mul] at h recu ⊢
      omega

def seed (b c : Nat) : Int := (-1)^b * pascal b c

theorem seed_invisible (b c : Nat) : D seed b c = 0 := by
  unfold D seed
  rw [Int.pow_succ, Int.mul_neg_one, Int.neg_mul, Int.mul_neg,
    Int.mul_left_comm ((b:Int)+1), pascal_balance, Int.mul_left_comm ((c:Int)+1)]
  omega

theorem second_order :
    (seed 0 2, seed 1 1, seed 2 0) = (1,-2,1) := by
  simp only [seed, pascal]
  decide

def raised : Nat → Profile
  | 0 => seed
  | t+1 => U (raised t)


/-- A scalar common to each level can be taken out of the removal sum. -/
theorem pull_level (f g : Profile) (w : Nat → Int)
    (same : ∀ b c, f b c = w (b+c+1) * g b c) (b c : Nat) :
    U f b c = w (b+c) * U g b c := by
  unfold U
  rw [same, same, Int.mul_add (w (b+c))]
  congr 1
  · cases b with
    | zero => simp
    | succ b =>
      rw [show b.succ-1+c+1 = b.succ+c by omega]
      ac_rfl
  · cases c with
    | zero => simp
    | succ c =>
      rw [show b+(c.succ-1)+1 = b+c.succ by omega]
      ac_rfl

theorem step_factor (s t : Int) :
    (t+1)*(2*s-t)+2*(s+1) = (t+1+1)*(2*(s+1)-(t+1)) := by
  rw [show (2:Int) = 1+1 by decide]
  simp only [Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul,Int.one_mul,
    Int.mul_one,Int.mul_comm,Int.mul_left_comm,Int.mul_assoc]
  omega

/-- Inserting a mark in the order t+1 lift and reading back at
level j = b+c+1 gives (t+1)(2j−t) times the order t lift. -/
theorem insert_raised (t b c : Nat) :
    D (raised (t+1)) b c =
      ((t:Int)+1)*(2*((↑(b+c+1):Int))-t)*raised t b c := by
  induction t generalizing b c with
  | zero =>
    rw [show raised (0+1) = U seed by rfl, commutator, raised]
    simp [U,seed_invisible]
  | succ t ih =>
    have pulled := pull_level (D (raised (t+1))) (raised t)
      (fun j => ((t:Int)+1)*(2*(j:Int)-t)) ih b c
    rw [show raised (t+1+1) = U (raised (t+1)) by rfl, commutator, pulled]
    rw [← show raised (t+1) = U (raised t) by rfl]
    rw [show (b:Int)+c+1 = (↑(b+c):Int)+1 by omega,
      ← Int.add_mul, step_factor]
    simp only [Int.natCast_add,Int.natCast_one]

def fact : Nat → Int
  | 0 => 1
  | t+1 => ((t:Int)+1)*fact t

theorem fact_positive (t : Nat) : 0 < fact t := by
  induction t with
  | zero => simp [fact]
  | succ t ih =>
    rw [fact]
    exact Int.mul_pos (by omega) ih


/-- The ordinary binomial, including the zero outside the triangle. -/
def ways (b i : Nat) : Int := if i ≤ b then pascal i (b-i) else 0

theorem self_ways (b : Nat) : ways b b = 1 := by
  cases b <;> simp [ways,pascal]

theorem skip_position (b i : Nat) :
    (b:Int) * ways (b-1) i = ((b:Int)-i) * ways b i := by
  by_cases h : i < b
  · obtain ⟨d,hd⟩ : ∃ d, b = i+d+1 := ⟨b-i-1,by omega⟩
    rw [ways,ways, if_pos (by omega),if_pos (by omega),
      show b-1-i=d by omega, show b-i=d+1 by omega]
    cases i with
    | zero =>
      simp [pascal]
    | succ i =>
      have e := pascal_balance i d
      rw [expand i d, hd]
      simp only [Int.natCast_add,Int.natCast_one,Int.mul_add,
        Int.add_mul,Int.sub_mul,Int.one_mul] at e ⊢
      omega
  · by_cases k : i = b
    · subst i
      cases b with
      | zero => simp
      | succ b =>
        rw [ways, if_neg (by omega)]
        simp
    · rw [ways,ways,if_neg (by omega),if_neg (by omega)]
      simp

def term (ℓ i b c : Nat) := seed i (ℓ-i) * ways b i * ways c (ℓ-i)

def H (ℓ b c : Nat) := ((List.range (ℓ+1)).map (fun i => term ℓ i b c)).sum

theorem only_one (f : Nat → Int) (x : Nat) (vanish : ∀ i, i ≠ x → f i = 0)
    (xs : List Nat) (distinct : xs.Nodup) :
    (xs.map f).sum = if x ∈ xs then f x else 0 := by
  induction xs with
  | nil => simp
  | cons y ys ih =>
    rw [List.nodup_cons] at distinct
    rw [List.map_cons, List.sum_cons, ih distinct.2]
    by_cases h : y = x
    · subst y
      simp [distinct.1]
    · simp [vanish y h, Ne.symm h]

theorem first_level (ℓ b c : Nat) (h : b+c=ℓ) :
    H ℓ b c = seed b c := by
  have zero (i : Nat) (ne : i ≠ b) : term ℓ i b c = 0 := by
    unfold term
    by_cases k : b < i
    · rw [ways, if_neg (by omega)]
      simp
    · simp [ways, show ¬ ℓ-i ≤ c by omega]
  unfold H
  rw [only_one (fun i => term ℓ i b c) b zero _ List.nodup_range,
      if_pos (List.mem_range.mpr (by omega)), term, show ℓ-b=c by omega]
  simp [self_ways]

theorem term_remove (ℓ i b c : Nat) (h : i ≤ ℓ) :
    U (term ℓ i) b c = ((b:Int)+c-ℓ)*term ℓ i b c := by
  have hl : (b:Int)*term ℓ i (b-1) c = ((b:Int)-i)*term ℓ i b c := by
    unfold term
    rw [← Int.mul_assoc,Int.mul_left_comm (b:Int),skip_position]
    ac_rfl
  have hr : (c:Int)*term ℓ i b (c-1) = ((c:Int)-↑(ℓ-i))*term ℓ i b c := by
    unfold term
    rw [Int.mul_left_comm (c:Int),skip_position]
    ac_rfl
  rw [U,hl,hr,← Int.add_mul, Int.ofNat_sub h]
  have eq : (b:Int)-i+((c:Int)-(ℓ-i: Int)) = (b:Int)+c-ℓ := by omega
  rw [eq]

theorem remove_H (ℓ b c : Nat) :
    U (H ℓ) b c = ((b:Int)+c-ℓ)*H ℓ b c := by
  have lift (xs : List Nat) (h : ∀ i ∈ xs, i ≤ ℓ) :
      U (fun u v => (xs.map (fun i => term ℓ i u v)).sum) b c =
      ((b:Int)+c-ℓ)*(xs.map (fun i => term ℓ i b c)).sum := by
    induction xs with
    | nil => simp [U]
    | cons i is ih =>
      have e := term_remove ℓ i b c (h i (by simp))
      specialize ih (fun t ht => h t (by simp [ht]))
      simp only [U,List.map_cons,List.sum_cons,Int.mul_add] at e ih ⊢
      omega
  exact lift _ (fun i hi => Nat.le_of_lt_succ (List.mem_range.mp hi))


theorem lower_level (f g : Profile) (b c : Nat) (k : Int)
    (h : ∀ i j, i+j+1 = b+c → f i j = k*g i j) :
    U f b c = k * U g b c := by
  unfold U
  rw [Int.mul_add k]
  congr 1
  · cases b with
    | zero => simp
    | succ b => rw [h _ _ (by omega)]; ac_rfl
  · cases c with
    | zero => simp
    | succ c => rw [h _ _ (by omega)]; ac_rfl

theorem raised_formula (ℓ t b c : Nat) (h : b+c=ℓ+t) :
    raised t b c = fact t * H ℓ b c := by
  induction t generalizing b c with
  | zero =>
    rw [raised, fact, Int.one_mul, first_level ℓ b c (by omega)]
  | succ t ih =>
    have eq := lower_level (raised t) (H ℓ) b c (fact t)
      (fun i j sum => ih i j (by omega))
    rw [show raised (t+1) = U (raised t) by rfl, eq, remove_H,
        show (b:Int)+c-ℓ=(t:Int)+1 by omega, fact]
    ac_rfl

/-- The companion to remove_H. Together these give the two radial
coefficients j−ℓ−1 and j+ℓ+1 on every occupied level j = b+c+1. -/
theorem insert_H (ℓ b c : Nat) (h : ℓ ≤ b+c) :
    D (H ℓ) b c = ((b:Int)+c+ℓ+2) * H ℓ b c := by
  obtain ⟨t,ht⟩ : ∃ t, b+c=ℓ+t := ⟨b+c-ℓ,by omega⟩
  have e := insert_raised t b c
  have lift : D (raised (t+1)) b c = fact (t+1) * D (H ℓ) b c := by
    rw [D, D, raised_formula ℓ (t+1) (b+1) c (by omega),
      raised_formula ℓ (t+1) b (c+1) (by omega), Int.mul_add (fact (t+1))]
    congr 1 <;> ac_rfl
  rw [lift, raised_formula ℓ t b c ht,
      show 2*↑(b+c+1:Nat)-(t:Int)=(b:Int)+c+ℓ+2 by omega] at e
  apply Int.eq_of_mul_eq_mul_left (show fact (t+1) ≠ 0 by
    have tpos := fact_positive (t+1)
    omega)
  rw [e, show fact (t+1) = ((t:Int)+1)*fact t by rfl]
  ac_rfl

/-- At its first level, the new order has zero reverse reading
at every split of the level immediately below it. -/
theorem below_H (ℓ b c : Nat) (h : b+c+1=ℓ) :
    D (H ℓ) b c = 0 := by
  rw [D,first_level ℓ (b+1) c (by omega),first_level ℓ b (c+1) h]
  exact seed_invisible b c


/-- The radial average with the incidence denominator 2j cleared.
The function F is indexed by the level j = b+c+1. -/
theorem separate (ℓ b c : Nat) (h : ℓ ≤ b+c) (F : Nat → Int) :
    let f := fun i j => H ℓ i j * F (i+j+1)
    let j := b+c+1
    U f b c + D f b c =
      H ℓ b c * (((j:Int)-ℓ-1)*F (j-1) + ((j:Int)+ℓ+1)*F (j+1)) := by
  let f := fun i j => H ℓ i j * F (i+j+1)
  have u : U f b c = F (b+c) * U (H ℓ) b c := by
    apply lower_level
    intro i j eq
    unfold f
    rw [eq,Int.mul_comm]
  have d : D f b c = F (b+c+1+1) * D (H ℓ) b c := by
    unfold D f
    rw [show b+1+c+1=b+c+1+1 by omega,
        show b+(c+1)+1=b+c+1+1 by omega, Int.mul_add (F _)]
    congr 1 <;> ac_rfl
  change U f b c + D f b c = _
  rw [u,d,remove_H,insert_H ℓ b c h, Nat.add_sub_cancel,
    show (↑(b+c+1:Nat):Int)-ℓ-1=(b:Int)+c-ℓ by omega,
    show (↑(b+c+1:Nat):Int)+ℓ+1=(b:Int)+c+ℓ+2 by omega,
    Int.mul_add (H ℓ b c)]
  ac_rfl

end R2D.Addendum237.Lifts
