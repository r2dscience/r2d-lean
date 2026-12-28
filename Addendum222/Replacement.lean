/-
Copyright © 2026 Josh E. Baker. All rights reserved.
Which subsequent readings can be taken after replacement?
-/
import Std
namespace R2D.Replacement

variable {X Y Z : Type}

def sufficient (p : X → Y) (f : X → Z) : Prop :=
  ∀ x y, p x = p y → f x = f y

/-- The map is defined on the actual image, with no arbitrary default. -/
theorem factor_iff (p : X → Y) (f : X → Z) :
    sufficient p f ↔
      ∃ g : {y : Y // ∃ x, p x = y} → Z, ∀ x, g ⟨p x, x, rfl⟩ = f x := by
  constructor
  · intro h
    refine ⟨fun y => f (Classical.choose y.property), fun x => ?_⟩
    apply h
    exact Classical.choose_spec (show ∃ w, p w = p x from ⟨x,rfl⟩)
  · rintro ⟨g,h⟩ x y e
    rw [← h x, ← h y]
    exact congrArg g (Subtype.ext e)

/-- Equal under all compatible subsequent readings. -/
def indist (p : X → Y) (admit : (X → X) → Prop) (x y : X) : Prop :=
  ∀ T, admit T → p (T x) = p (T y)

theorem complete (p : X → Y) (admit : (X → X) → Prop)
    (hid : admit id) (hc : ∀ T U, admit T → admit U → admit (T ∘ U))
    (x y : X) (h : indist p admit x y) :
    p x = p y ∧ ∀ T, admit T → indist p admit (T x) (T y) := by
  exact ⟨h id hid, fun T ht U hu => h (U ∘ T) (hc U T hu ht)⟩

theorem coarsest (p : X → Y) (admit : (X → X) → Prop) (r : X → X → Prop)
    (hp : ∀ x y, r x y → p x = p y)
    (ht : ∀ t, admit t → ∀ x y, r x y → r (t x) (t y)) :
    ∀ x y, r x y → indist p admit x y :=
  fun x y h t a => hp _ _ (ht t a x y h)

structure Table where
  a : Int
  b : Int
  c : Int
  d : Int
  deriving DecidableEq, Repr

def screen (q : Table) :=
  (q.a+q.b+q.c+q.d, q.a+q.b, q.a+q.c)
def agreement (q : Table) := q.a+q.d
def flip (q : Table) : Table := ⟨q.a,q.b,q.d,q.c⟩
def trade (q : Table) (k : Int) : Table := ⟨q.a+k,q.b-k,q.c-k,q.d+k⟩
def score (g q : Table) := g.a*q.a+g.b*q.b+g.c*q.c+g.d*q.d
def mixed (g : Table) := g.a-g.b-g.c+g.d

theorem involution (q : Table) : flip (flip q) = q := by rfl

theorem interchanged (q : Table) :
    (screen (flip q)).2 = ((screen q).2.1,agreement q) ∧
    agreement (flip q) = (screen q).2.2 := by exact ⟨rfl,rfl⟩

theorem same_iff (p q : Table) : screen p = screen q ↔ q = trade p (q.a-p.a) := by
  cases p; cases q
  simp only [screen,trade,Table.mk.injEq, Prod.mk.injEq]
  omega

theorem joint (p q : Table) :
    screen p = screen q ∧ screen (flip p) = screen (flip q) ↔ p=q := by
  cases p; cases q
  simp only [screen,flip,Table.mk.injEq,Prod.mk.injEq]
  omega

theorem shift (g q : Table) (k : Int) :
    score g (trade q k) - score g q = mixed g * k := by
  simp only [score,trade,mixed,Int.mul_add,Int.mul_sub,Int.add_mul,Int.sub_mul]
  omega

theorem linear_iff (g : Table) :
    sufficient screen (score g) ↔ mixed g = 0 := by
  constructor
  · intro h
    let p : Table := ⟨1,0,0,1⟩
    let q : Table := ⟨0,1,1,0⟩
    have he := h p q (by decide)
    simp only [p,q,score,Int.mul_one,Int.mul_zero] at he
    unfold mixed
    omega
  · intro h p q hp
    have e := shift g p (q.a-p.a)
    rw [← (same_iff _ _).mp hp,h,Int.zero_mul] at e
    omega

theorem splits (g : Table) (h : mixed g ≠ 0) (p q : Table)
    (he : screen p = screen q) (hf : score g p = score g q) : p = q := by
  have e := shift g p (q.a-p.a)
  rw [← (same_iff _ _).mp he,hf,Int.sub_self] at e
  have t := Int.eq_of_mul_eq_mul_left h (show mixed g * (q.a-p.a) = mixed g * 0 by
    rw [Int.mul_zero,e])
  have s := (same_iff _ _).mp he
  rw [t] at s
  simpa [trade] using s.symm

theorem cannot_descend : ¬ sufficient screen (screen ∘ flip) := by
  intro h
  have := h ⟨1,0,0,1⟩ ⟨0,1,1,0⟩ (by decide)
  contradiction

def squaredGaps (l L r R : Int) : Table :=
  ⟨(l-r)*(l-r),(l-R)*(l-R),(L-r)*(L-r),(L-R)*(L-R)⟩

theorem gap_coefficient (l L r R : Int) :
    mixed (squaredGaps l L r R) = -2*((L-l)*(R-r)) := by
  simp only [squaredGaps,mixed,Int.sub_mul,Int.mul_sub,Int.mul_neg,Int.neg_mul]
  simp only [Int.mul_comm r l,Int.mul_comm R l,Int.mul_comm r L,Int.mul_comm R L]
  omega

theorem identifies (l L r R : Int) (hl : L ≠ l) (hr : R ≠ r) (p q : Table)
    (hs : screen p = screen q) (hg : score (squaredGaps l L r R) p =
      score (squaredGaps l L r R) q) : p = q := by
  apply splits _ _ p q hs hg
  rw [gap_coefficient]
  exact Int.mul_ne_zero (by decide) (Int.mul_ne_zero (by omega) (by omega))

end R2D.Replacement
