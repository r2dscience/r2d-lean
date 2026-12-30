import R2D247.Profiles
import R2D247.Inverse

/-!
# The finite recurrence criterion

Only cancellation by nonzero outputs, the absorbing zero and a distinguished
unit are needed. Complex-valued functions are a specialization. The hypotheses
do not presuppose either a finite range or a finite exceptional set.
-/
namespace R2D247

variable {A : Type} [Zero A] [OfNat A 1] [Mul A] {F : Nat → A}

/-- Algebraic laws used in the scalar proof, restricted to positive inputs. -/
structure Scalar (F : Nat → A) : Prop where
  one : F 1 = 1
  nontrivial : (1 : A) ≠ 0
  mul : ∀ {m n : Nat}, 0 < m → 0 < n → F (m*n) = F m * F n
  absorb : ∀ x : A, x * 0 = 0
  cancel : ∀ {a x y : A}, a ≠ 0 → a*x = a*y → x = y

def Continues (F : Nat → A) : Prop := ∃ b, 1 < b ∧ F b ≠ 0

/-- A normalized multiplicative table on the residues, zero exactly off the
units. For complex scalars this is a Dirichlet character modulo M. -/
structure CharacterTable (A : Type) [Zero A] [OfNat A 1] [Mul A] (M : Nat) where
  pos : 0 < M
  value : Fin M → A
  one : value ⟨1 % M, Nat.mod_lt _ pos⟩ = 1
  product : ∀ i j : Fin M,
    value ⟨i.val*j.val % M, Nat.mod_lt _ pos⟩ = value i * value j
  units : ∀ i : Fin M, value i ≠ 0 ↔ Nat.gcd i.val M = 1

def CharacterTable.atNat {M : Nat} (C : CharacterTable A M) (n : Nat) : A :=
  C.value ⟨n % M, Nat.mod_lt _ C.pos⟩

def Realized (F : Nat → A) (M : Nat) : Prop :=
  ∃ C : CharacterTable A M, ∀ n, 0 < n → C.atNat n = F n

theorem Scalar.one_ne (s : Scalar F) : F 1 ≠ 0 := by
  rw [s.one]
  exact s.nontrivial

theorem Scalar.nonzero_powers (s : Scalar F) {b : Nat} (hb : 0 < b) (he : F b ≠ 0)
    (t : Nat) : F (b^t) ≠ 0 := by
  induction t with
  | zero => simpa using s.one_ne
  | succ t ih =>
    rw [Nat.pow_succ, Nat.mul_comm, s.mul hb (Nat.pow_pos hb)]
    exact fun h => ih (s.cancel he (h.trans (s.absorb _).symm))

theorem Scalar.large_multiplier (s : Scalar F) (c : Continues F) (i : Nat) :
    ∃ a, i < a ∧ F a ≠ 0 := by
  obtain ⟨b, hb, he⟩ := c
  exact ⟨b^i, Nat.lt_of_lt_of_le Nat.lt_two_pow_self (Nat.pow_le_pow_left hb i),
    s.nonzero_powers (by omega) he i⟩

/-- A tail period propagates backwards by dilation and cancellation. -/
theorem Scalar.erase_transient (s : Scalar F) (c : Continues F) {i d : Nat}
    (hd : 0 < d) (tail : From F i d) : Period F d := by
  refine ⟨hd, ?_⟩
  intro n hn
  obtain ⟨a, ha, he⟩ := s.large_multiplier c i
  have ha' : 0 < a := by omega
  have hia : i ≤ a*n := Nat.le_trans (Nat.le_of_lt ha) (Nat.le_mul_of_pos_right _ hn)
  apply s.cancel he
  rw [← s.mul ha' (show 0 < n+d by omega), ← s.mul ha' hn, Nat.mul_add, Nat.mul_comm a d]
  exact tail.multiples hia a

theorem Scalar.least (s : Scalar F) (c : Continues F) (pf : FiniteProfiles F) :
    ∃ M, LeastPeriod F M := by
  obtain ⟨_, _, _, hd, p⟩ := finite_implies_eventual pf
  exact exists_least_period (s.erase_transient c hd p)

/-- Cancellation at n shortens the period by gcd(n,M). -/
theorem Scalar.shorten (s : Scalar F) {M n : Nat} (p : Period F M)
    (hn : 0 < n) (he : F n ≠ 0) : Period F (M / Nat.gcd n M) := by
  have hM := p.1
  let g := Nat.gcd n M
  have hgn : g ∣ n := Nat.gcd_dvd_left n M
  have hgM : g ∣ M := Nat.gcd_dvd_right n M
  have hpos : 0 < M / g :=
    Nat.div_pos (Nat.le_of_dvd hM hgM) (Nat.gcd_pos_of_pos_right _ hM)
  refine ⟨hpos, ?_⟩
  intro k hk
  have step : n * (M/g) = M * (n/g) := by
    calc
      n * (M/g) = (g * (n/g)) * (M/g) :=
        congrArg (· * (M/g)) (Nat.mul_div_cancel' hgn).symm
      _ = (g * (M/g)) * (n/g) := by rw [Nat.mul_assoc, Nat.mul_comm (n/g), Nat.mul_assoc]
      _ = M * (n/g) := by rw [Nat.mul_div_cancel' hgM]
  apply s.cancel he
  change F n * F (k + M/g) = F n * F k
  rw [← s.mul hn (show 0 < k + M/g by omega), ← s.mul hn hk, Nat.mul_add, step]
  exact p.2.multiples (Nat.mul_pos hn hk) _

/-- Nonzero readings occur precisely on the units of the least period. -/
theorem Scalar.units (s : Scalar F) {M : Nat} (p : LeastPeriod F M)
    {n : Nat} (hn : 0 < n) : F n ≠ 0 ↔ Nat.gcd n M = 1 := by
  have hm := p.1.1
  constructor
  · intro good
    have le := p.2 _ (s.shorten p.1 hn good)
    have pos := Nat.gcd_pos_of_pos_right n hm
    by_cases h : 1 < Nat.gcd n M
    · exact False.elim (Nat.not_le_of_lt (Nat.div_lt_self hm h) le)
    · omega
  · intro unit hz
    obtain ⟨k, _, inv⟩ := Samples.inverse_mod hm ((Nat.gcd_comm M n).trans unit)
    have e : ((k+M)*n) % M = 1 % M := by
      rw [Nat.mul_comm, Nat.mul_add, Nat.add_mul_mod_self_right, inv]
    have hk : 0 < k+M := by omega
    have he := p.1.congruent (Nat.mul_pos hk hn) Nat.zero_lt_one e
    rw [s.mul hk hn, hz, s.absorb] at he
    exact s.one_ne he.symm

/-- Construct the actual finite table, using a positive lift for residue zero. -/
theorem Scalar.to_table (s : Scalar F) {M : Nat} (p : LeastPeriod F M) :
    Realized F M := by
  have hm := p.1.1
  let val := fun i : Fin M => F (i.val + M)
  have lift (n : Nat) (hn : 0 < n) : val ⟨n % M, Nat.mod_lt _ hm⟩ = F n := by
    apply p.1.congruent (Nat.add_pos_right _ hm) hn
    rw [Nat.add_mod_right, Nat.mod_mod]
  refine ⟨⟨hm, val, (lift 1 Nat.zero_lt_one).trans s.one, ?_, ?_⟩, lift⟩
  · intro i j
    change F (i.val*j.val % M + M) = F (i.val+M) * F (j.val+M)
    rw [← s.mul (Nat.add_pos_right _ hm) (Nat.add_pos_right _ hm)]
    apply p.1.congruent (Nat.add_pos_right _ hm)
      (Nat.mul_pos (Nat.add_pos_right _ hm) (Nat.add_pos_right _ hm))
    rw [Nat.add_mod_right, Nat.mod_mod, Nat.mul_mod (i.val + M), Nat.add_mod_right,
        Nat.add_mod_right, ← Nat.mul_mod]
  · intro i
    change F (i.val + M) ≠ 0 ↔ _
    rw [s.units p (Nat.add_pos_right _ hm), Nat.gcd_add_self_left]

theorem Realized.period {M : Nat} (h : Realized F M) : Period F M := by
  obtain ⟨C, e⟩ := h
  refine ⟨C.pos, ?_⟩
  intro n hn
  rw [← e (n+M) (by omega), ← e n hn]
  apply congrArg C.value
  exact Fin.ext (Nat.add_mod_right n M)

/-- The exact criterion, including the positive nonzero recurrence assumption. -/
theorem finite_profiles_iff_character (s : Scalar F) (c : Continues F) :
    FiniteProfiles F ↔ ∃ M, Realized F M := by
  constructor
  · intro h
    obtain ⟨M, p⟩ := s.least c h
    exact ⟨M, s.to_table p⟩
  · rintro ⟨_, h⟩
    exact h.period.finite

/-- The same modulus describes the table and the exact continuation classes. -/
theorem exact_classification (s : Scalar F) (c : Continues F) (h : FiniteProfiles F) :
    ∃ M, LeastPeriod F M ∧ Realized F M ∧
      (∀ n, 0 < n → (F n ≠ 0 ↔ Nat.gcd n M = 1)) ∧
      (∀ n m, 0 < n → 0 < m → (profile F n = profile F m ↔ n % M = m % M)) := by
  obtain ⟨M, p⟩ := s.least c h
  exact ⟨M, p, s.to_table p, fun _ hn => s.units p hn, fun _ _ hn hm => p.profile_iff hn hm⟩

theorem constant_if_never_zero (s : Scalar F) (nz : ∀ n, 0 < n → F n ≠ 0)
    (h : FiniteProfiles F) (n : Nat) (hn : 0 < n) : F n = 1 := by
  obtain ⟨M, p⟩ := s.least ⟨2, by decide, nz 2 (by decide)⟩ h
  have hm := p.1.1
  have e := (s.units p hm).mp (nz M hm)
  rw [Nat.gcd_self] at e
  exact (p.1.congruent hn Nat.zero_lt_one (by rw [e]; omega)).trans s.one

end R2D247
