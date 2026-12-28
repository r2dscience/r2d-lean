/-
R²D • Comparing repeated passages with balanced returns
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Mirror
namespace R2D.Bracket

/-- A proposed n/m is at or below the reading if one permitted
    re-expression of k*m copies covers k*n in both directions. The
    full comparison here allows every rational reciprocal relation. -/
def Lower (p q n m : Nat) : Prop :=
  ∃ k a b c d x y, 0 < k ∧ Mirror.Positive a b c d ∧ Mirror.Reciprocal a b c d ∧
    Mirror.Change a b c d (k*m*p) (k*m*q) x y ∧ k*n ≤ x ∧ k*n ≤ y

def Upper (p q n m : Nat) : Prop :=
  ∃ k a b c d x y, 0 < k ∧ Mirror.Positive a b c d ∧ Mirror.Reciprocal a b c d ∧
    Mirror.Change a b c d (k*m*p) (k*m*q) x y ∧ x ≤ k*n ∧ y ≤ k*n

variable {p q n m k a b c d x y : Nat}

theorem scaled_product (g : Mirror.Positive a b c d) (r : Mirror.Reciprocal a b c d)
    (h : Mirror.Change a b c d (k*m*p) (k*m*q) x y) :
    x*y=k*k*(m*m*(p*q)) := by
  have e := Mirror.pair_count_kept g r h
  unfold Mirror.PairCount at e
  rw [←e]
  ac_rfl

theorem lower_bound (h : Lower p q n m) : n*n ≤ m*m*(p*q) := by
  obtain ⟨k,a,b,c,d,x,y,hk,g,r,h,hx,hy⟩ := h
  have e := Nat.mul_le_mul hx hy
  rw [scaled_product g r h,show k*n*(k*n)=k*k*(n*n) by ac_rfl] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.mul_pos hk hk)

theorem upper_bound (h : Upper p q n m) : m*m*(p*q) ≤ n*n := by
  obtain ⟨k,a,b,c,d,x,y,hk,g,r,h,hx,hy⟩ := h
  have e := Nat.mul_le_mul hx hy
  rw [scaled_product g r h,show k*n*(k*n)=k*k*(n*n) by ac_rfl] at e
  exact Nat.le_of_mul_le_mul_left e (Nat.mul_pos hk hk)

/-- Repeating the whole test n times admits one integer witness on
    either side. No choice of a real number or square root is needed. -/
theorem witness (p q n m : Nat) :
    Mirror.Change n (m*p) (m*p) n (n*m*p) (n*m*q) (n*n) (m*m*(p*q)) :=
  ⟨by ac_rfl,by ac_rfl⟩

theorem lower_iff (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) :
    Lower p q n m ↔ n*n ≤ m*m*(p*q) := by
  have a := Nat.mul_pos hm hp
  exact ⟨lower_bound,fun h => ⟨n,n,m*p,m*p,n,n*n,m*m*(p*q),hn,
    ⟨hn,a,a,hn⟩,Nat.mul_comm _ _,witness _ _ _ _,Nat.le_refl _,h⟩⟩

theorem upper_iff (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) :
    Upper p q n m ↔ m*m*(p*q) ≤ n*n := by
  have a := Nat.mul_pos hm hp
  exact ⟨upper_bound,fun h => ⟨n,n,m*p,m*p,n,n*n,m*m*(p*q),hn,
    ⟨hn,a,a,hn⟩,Nat.mul_comm _ _,witness _ _ _ _,Nat.le_refl _,h⟩⟩

theorem total (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) :
    Lower p q n m ∨ Upper p q n m := by
  rw [lower_iff hp hn hm,upper_iff hp hn hm]
  exact Nat.le_total _ _

theorem meet (hp : 0 < p) (hn : 0 < n) (hm : 0 < m) :
    Lower p q n m ∧ Upper p q n m ↔ n*n = m*m*(p*q) := by
  rw [lower_iff hp hn hm,upper_iff hp hn hm]
  exact ⟨fun h => Nat.le_antisymm h.1 h.2,fun e => ⟨Nat.le_of_eq e,Nat.le_of_eq e.symm⟩⟩

theorem balanced_match (hp : 0 < p) (hn : 0 < n) :
    Lower p q n 1 ∧ Upper p q n 1 ↔ n*n=p*q := by
  rw [meet hp hn (by decide),Nat.one_mul]

theorem strict_bracket :
    Lower 2 1 7 5 ∧ ¬ Upper 2 1 7 5 ∧ Upper 2 1 3 2 ∧ ¬ Lower 2 1 3 2 := by
  rw [lower_iff (by decide) (by decide) (by decide),upper_iff (by decide) (by decide) (by decide),
      upper_iff (by decide) (by decide) (by decide),lower_iff (by decide) (by decide) (by decide)]
  decide

theorem finer_bracket :
    Lower 2 1 1414 1000 ∧ Upper 2 1 1415 1000 := by
  rw [lower_iff (by decide) (by decide) (by decide),upper_iff (by decide) (by decide) (by decide)]
  decide
end R2D.Bracket
