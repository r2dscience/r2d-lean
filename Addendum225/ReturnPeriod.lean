/-
R²D • What a repeatable reading can retain after two counts agree
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
A label r n is the entire answer used to continue the comparison
after n copies of one admitted return. Stability is an explicit
assumption. Equal present displays alone need not be stable.

The results concern an arbitrarily repeatable comparison. No
finiteness of the set of answers and no elapsed-time scale are assumed.
-/
namespace R2D.ReturnPeriod

variable {α : Type}

/-- No common number of further returns can split an identified pair. -/
def Stable (r : Nat → α) : Prop :=
  ∀ {n m}, r n = r m → ∀ k, r (n+k) = r (m+k)

def Hit (r : Nat → α) (b d : Nat) : Prop :=
  0 < d ∧ r b = r (b+d)

def LeastPeriod (r : Nat → α) (b d : Nat) : Prop :=
  Hit r b d ∧ ∀ e, Hit r b e → d ≤ e

def FirstRepeat (r : Nat → α) (b : Nat) : Prop :=
  (∃ d, Hit r b d) ∧ ∀ j, (∃ e, Hit r j e) → b ≤ j

variable {r : Nat → α} {b d n m : Nat}

/-- Equivalently one more return must be determined by the current answer. -/
theorem stable_iff_step :
    Stable r ↔ ∀ {i j}, r i = r j → r (i+1) = r (j+1) := by
  constructor
  · exact fun h _ _ e => h e 1
  · intro h i j e k
    induction k with
    | zero => exact e
    | succ k ih => exact h ih

theorem least_witness (P : Nat → Prop) (hp : ∃ k, P k) :
    ∃ j, P j ∧ ∀ k, P k → j ≤ k := by
  obtain ⟨k,hk⟩ := hp
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases t : ∃ l, l < k ∧ P l
    · obtain ⟨l,h,g⟩ := t
      exact ih l h g
    · refine ⟨k,hk,fun l hl => ?_⟩
      by_cases h : l < k
      · exact False.elim (t ⟨l,h,hl⟩)
      · omega

theorem period_exists (h : ∃ d, Hit r b d) : ∃ d, LeastPeriod r b d :=
  least_witness (Hit r b) h

theorem period_unique {e : Nat} (h : LeastPeriod r b d)
    (k : LeastPeriod r b e) : d = e :=
  Nat.le_antisymm (h.2 e k.1) (k.2 d h.1)

theorem propagate (s : Stable r) (h : r b = r (b+d)) (hn : b ≤ n) :
    r n = r (n+d) := by
  have e := s h (n-b)
  rwa [show b+(n-b)=n by omega, show b+d+(n-b)=n+d by omega] at e

theorem multiples (s : Stable r) (h : r b = r (b+d)) (hn : b ≤ n)
    (k : Nat) : r n = r (n+d*k) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, ←Nat.add_assoc]
    exact ih.trans (propagate s h (by omega))

theorem reduce_offset (s : Stable r) (h : r b = r (b+d)) (i : Nat) :
    r (b+i) = r (b+i%d) := by
  have e := multiples s h (Nat.le_add_right b (i%d)) (i/d)
  rw [Nat.add_assoc, Nat.mod_add_div] at e
  exact e.symm

/-- Within one least period, no two different offsets can agree.
    Shift the first to the end of the period. The second then reads
    as a shorter positive return of the base label. -/
theorem no_shortcut (s : Stable r) (h : LeastPeriod r b d)
    {i j : Nat} (lt : i < j) (hj : j < d) :
    r (b+i) ≠ r (b+j) := by
  intro e
  have f := s e (d-i)
  rw [show b+i+(d-i)=b+d by omega,
      show b+j+(d-i)=b+(j-i)+d by omega] at f
  have g := propagate s h.1.2 (Nat.le_add_right b (j-i))
  have t := h.2 (j-i) ⟨by omega,h.1.2.trans (f.trans g.symm)⟩
  omega

theorem offsets_iff (s : Stable r) (h : LeastPeriod r b d) (i j : Nat) :
    r (b+i) = r (b+j) ↔ i%d = j%d := by
  rw [reduce_offset s h.1.2 i, reduce_offset s h.1.2 j]
  constructor
  · intro e
    rcases Nat.lt_trichotomy (i%d) (j%d) with lt|eq|gt
    · exact False.elim (no_shortcut s h lt (Nat.mod_lt j h.1.1) e)
    · exact eq
    · exact False.elim (no_shortcut s h gt (Nat.mod_lt i h.1.1) e.symm)
  · intro e
    rw [e]

theorem shift_mod (b i j d : Nat) (hd : 0 < d) :
    (b+i)%d = (b+j)%d ↔ i%d = j%d := by
  constructor
  · intro e
    let k := d - b%d
    have z (n : Nat) : (k + (b+n)%d)%d = n%d := by
      have t : (k + (b+n)%d)%d = (k + (b+n))%d := by
        rw [Nat.add_mod k ((b+n)%d),Nat.mod_mod,←Nat.add_mod]
      have u : (k+b)%d = 0 := by
        have p : k+b%d = d := by
          have := Nat.mod_lt b hd
          unfold k
          omega
        rw [Nat.add_mod,←Nat.mod_mod b d,←Nat.add_mod,p,Nat.mod_self]
      rw [t,←Nat.add_assoc,Nat.add_mod,u,Nat.zero_add,Nat.mod_mod]
    rw [←z i,←z j,e]
  · intro e
    rw [Nat.add_mod b i, Nat.add_mod b j, e]

theorem tail_iff (s : Stable r) (h : LeastPeriod r b d) (hn : b ≤ n)
    (hm : b ≤ m) : r n = r m ↔ n%d = m%d := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le hn
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le hm
  exact (offsets_iff s h i j).trans (shift_mod b i j d h.1.1).symm

theorem smaller_index (f : FirstRepeat r b) (lt : n < m) (e : r n = r m) :
    b ≤ n := by
  apply f.2
  exact ⟨m-n,by omega,by rwa [show n+(m-n)=m by omega]⟩

/-- Exact description including the transient counts before the first repeat. -/
theorem classification (s : Stable r) (f : FirstRepeat r b)
    (h : LeastPeriod r b d) (i j : Nat) :
    r i = r j ↔ i = j ∨ (b ≤ i ∧ b ≤ j ∧ i%d = j%d) := by
  constructor
  · intro e
    rcases Nat.lt_trichotomy i j with lt|eq|gt
    · have hi := smaller_index f lt e
      have hj : b ≤ j := by omega
      exact Or.inr ⟨hi,hj,(tail_iff s h hi hj).mp e⟩
    · exact Or.inl eq
    · have hj := smaller_index f gt e.symm
      have hi : b ≤ i := by omega
      exact Or.inr ⟨hi,hj,(tail_iff s h hi hj).mp e⟩
  · rintro (rfl|⟨hi,hj,e⟩)
    · rfl
    · exact (tail_iff s h hi hj).mpr e

theorem classification_exists (s : Stable r)
    (h : ∃ i j, i < j ∧ r i = r j) :
    ∃ b d, FirstRepeat r b ∧ LeastPeriod r b d ∧
      ∀ i j, r i = r j ↔ i = j ∨ (b ≤ i ∧ b ≤ j ∧ i%d = j%d) := by
  obtain ⟨i,j,lt,e⟩ := h
  have z : ∃ b, ∃ d, Hit r b d :=
    ⟨i,j-i,by omega,by rwa [show i+(j-i)=j by omega]⟩
  obtain ⟨b,w,f⟩ := least_witness (fun k => ∃ d, Hit r k d) z
  obtain ⟨d,h⟩ := period_exists w
  exact ⟨b,d,⟨w,f⟩,h,classification s ⟨w,f⟩ h⟩

theorem positive_counts (s : Stable r) (h : LeastPeriod r 1 d)
    (hn : 0 < n) (hm : 0 < m) : r n = r m ↔ n%d = m%d :=
  tail_iff s h hn hm

theorem one_and_several (s : Stable r) (h : r 1 = r (1+d))
    (hn : 0 < n) (k : Nat) : r n = r (n+d*k) :=
  multiples s h hn k

theorem one_and_two (s : Stable r) (h : r 1 = r 2)
    (hn : 0 < n) : r n = r 1 := by
  have e := multiples (d:=1) s h (Nat.le_refl 1) (n-1)
  rw [Nat.one_mul, show 1+(n-1)=n by omega] at e
  exact e.symm

/-- Zero need not be a member of the cycle. If it is, its class is
    determined by the least period starting at one. -/
theorem initial_label (s : Stable r) (h : LeastPeriod r 1 d) (hn : 0 < n) :
    r 0 = r n ↔ r 0 = r d ∧ n%d = 0 := by
  constructor
  · intro e
    have g := s e 1
    rw [Nat.zero_add, Nat.add_comm n 1] at g
    have t := (offsets_iff s h 0 n).mp g
    rw [Nat.zero_mod] at t
    have v := (positive_counts s h hn h.1.1).mpr (t.symm.trans (Nat.mod_self d).symm)
    exact ⟨e.trans v,t.symm⟩
  · rintro ⟨e,t⟩
    exact e.trans ((positive_counts s h h.1.1 hn).mpr ((Nat.mod_self d).trans t.symm))

end R2D.ReturnPeriod
