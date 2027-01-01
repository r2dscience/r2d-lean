import Std

/-!
Transfer from finite volumes to the common infinite-volume pressure.
Only order, translations, a countable infimum and decay of the error
are needed. The sequences below are indexed from 1. The stabilized
truncation p n estimates each volume f L with L ≥ 4 and L > 2n from above.
No convergence of either p or f is assumed.
-/
namespace R2D.Limit
variable {A : Type} [LE A] [Add A] [Sub A] [Zero A]

def Infimum (p : Nat → A) (x : A) : Prop :=
  (∀ n, 0 < n → x ≤ p n) ∧ (∀ y, (∀ n, 0 < n → y ≤ p n) → y ≤ x)

/-- Fragment of completeness and order of the real line used below. -/
structure OrderLaws (A : Type) [LE A] [Add A] [Sub A] [Zero A] : Prop where
  trans : ∀ {a b c : A}, a ≤ b → b ≤ c → a ≤ c
  left : ∀ (a : A) {b c : A}, b ≤ c → a+b ≤ a+c
  right : ∀ {a b : A} (c : A), a ≤ b → a+c ≤ b+c
  sub_le : ∀ a b c : A, a - b ≤ c ↔ a ≤ c + b
  add_zero : ∀ a : A, a + 0 = a
  complete : ∀ p : Nat → A, (∃ l, ∀ n, 0 < n → l ≤ p n) → ∃ x, Infimum p x

/-- A one-sided approximation in every sufficiently large box. -/
def Stable (p f err : Nat → A) : Prop :=
  ∀ n L, 0 < n → 4 ≤ L → 2*n < L → f L ≤ p n ∧ p n ≤ f L + err n

def Tends (f : Nat → A) (x : A) : Prop :=
  ∀ ε : A, 0 ≤ ε → ε ≠ 0 → ∃ N, ∀ n, N ≤ n → f n ≤ x + ε ∧ x ≤ f n + ε

def Decays (err : Nat → A) : Prop :=
  ∀ ε : A, 0 ≤ ε → ε ≠ 0 → ∃ N, ∀ n, N ≤ n → err n ≤ ε

variable (ord : OrderLaws A) {p f err : Nat → A}
include ord

/-- A single larger box compares two truncations of any orders. -/
theorem compare (h : Stable p f err) {n m : Nat} (hn : 0 < n) (hm : 0 < m) :
    p n - err n ≤ p m := by
  let L := 2*(n+m)+1
  have h₁ := (h n L hn (by unfold L; omega) (by unfold L; omega)).2
  have h₂ := (h m L hm (by unfold L; omega) (by unfold L; omega)).1
  exact (ord.sub_le _ _ _).mpr (ord.trans h₁ (ord.right _ h₂))

/-- Existence of a common value with the same one-sided error. -/
theorem bounded_limit (h : Stable p f err) :
    ∃ x, ∀ n, 0 < n → x ≤ p n ∧ p n ≤ x + err n := by
  obtain ⟨x,hx,hmax⟩ := ord.complete p
    ⟨p 1 - err 1, fun _ hm => compare ord h (by decide) hm⟩
  refine ⟨x, fun n hn => ⟨hx n hn, (ord.sub_le _ _ _).mp ?_⟩⟩
  exact hmax _ (fun _ hm => compare ord h hn hm)

/-- Both sequences converge. The first inequality in the conclusion
is the truncation error with its sign. -/
theorem pressure_limit (h : Stable p f err) (d : Decays err) :
    ∃ x, (∀ n, 0 < n → x ≤ p n ∧ p n ≤ x + err n) ∧ Tends p x ∧ Tends f x := by
  obtain ⟨x,hx⟩ := bounded_limit ord h
  refine ⟨x,hx,?_,?_⟩
  · intro ε hε hne
    obtain ⟨N,hN⟩ := d ε hε hne
    refine ⟨N+1,fun n hn => ?_⟩
    obtain ⟨a,b⟩ := hx n (by omega)
    refine ⟨ord.trans b (ord.left _ (hN n (by omega))),?_⟩
    have c := ord.left (p n) hε
    rw [ord.add_zero] at c
    exact ord.trans a c
  · intro ε hε hne
    obtain ⟨N,hN⟩ := d ε hε hne
    have small := hN (N+1) (by omega)
    obtain ⟨a,b⟩ := hx (N+1) (by omega)
    refine ⟨2*(N+1)+4,fun L hL => ?_⟩
    obtain ⟨c,e⟩ := h (N+1) L (by omega) (by omega) (by omega)
    exact ⟨ord.trans c (ord.trans b (ord.left _ small)),
           ord.trans a (ord.trans e (ord.left _ small))⟩

end R2D.Limit
