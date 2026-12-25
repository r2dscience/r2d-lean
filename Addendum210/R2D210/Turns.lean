import Mathlib.Data.ZMod.Basic
import Mathlib.Data.Nat.ModEq
import Mathlib.Data.Fintype.Card
import Mathlib.Tactic.Ring

/-! # Two returns and the direction count

A radial cycle takes L steps. Its completion translates a direction on a
K-place clock by h marks. The zero direction is measured from one fixed
reference. Counts include the possibility of no advance.
-/

namespace R2D210.Turns
set_option autoImplicit false

def endpoint (K n h : ℕ) : ℕ := (n*h)%K

def record (L K h t : ℕ) : ℕ × ℕ := (t%L, endpoint K (t/L) h)

variable {L K : ℕ}

/-- Every possible shift permutes the same labels. -/
theorem translates (K h : ℕ) : Function.Bijective (fun i : ZMod K => i + (h : ZMod K)) :=
  (Equiv.addRight (h : ZMod K)).bijective

/-- The recorded change is relative to the reference used to read it. -/
theorem relative (K : ℕ) (i j h k : ZMod K) :
    ((i+h)-(j+k)) - (i-j) = h-k := by ring

theorem radial_history (L K h k t : ℕ) :
    (record L K h t).1 = (record L K k t).1 := rfl

theorem at_return (hL : 0 < L) (K h n : ℕ) :
    record L K h (L*n) = (0, endpoint K n h) := by
  rw [record,Nat.mul_mod_right,Nat.mul_div_cancel_left _ hL]

theorem same_endpoint (hK : 0 < K) (n h k : ℕ) :
    endpoint K n h = endpoint K n k ↔ h % (K / K.gcd n) = k % (K / K.gcd n) := by
  change n*h ≡ n*k [MOD K] ↔ h ≡ k [MOD K / K.gcd n]
  constructor
  · exact Nat.ModEq.cancel_left_div_gcd hK
  · intro a
    have q := a.mul_left' (K.gcd n)
    rw [Nat.mul_div_cancel' (Nat.gcd_dvd_left K n)] at q
    obtain ⟨d,hd⟩ := Nat.gcd_dvd_right K n
    have b := q.mul_left d
    rw [← mul_assoc,← mul_assoc, mul_comm d (K.gcd n),← hd] at b
    exact b

/-- All h with one specified endpoint, indexed by the quotient in division
by K / gcd(K,n). The remainder is determined by the endpoint. -/
def alternatives (hK : 0 < K) (n h : ℕ) :
    {k : Fin K // endpoint K n k.val = endpoint K n h} ≃ Fin (K.gcd n) where
  toFun k := ⟨k.val.val / (K / K.gcd n), by
    rw [Nat.div_lt_iff_lt_mul (Nat.div_gcd_pos_of_pos_left n hK),
        Nat.mul_div_cancel' (Nat.gcd_dvd_left K n)]
    exact k.val.isLt⟩
  invFun i :=
    let d := K / K.gcd n
    have hp : 0 < d := Nat.div_gcd_pos_of_pos_left n hK
    ⟨⟨h%d+d*i.val, by
      calc
        h%d+d*i.val < d+d*i.val := Nat.add_lt_add_right (Nat.mod_lt h hp) _
        _ = (i.val+1)*d := by ring
        _ ≤ (K.gcd n)*d := Nat.mul_le_mul_right _ i.isLt
        _ = K := Nat.mul_div_cancel' (Nat.gcd_dvd_left K n)⟩, by
      rw [same_endpoint hK]
      exact (Nat.add_mul_mod_self_left _ _ _).trans (Nat.mod_mod _ _)⟩
  left_inv k := by
    apply Subtype.ext
    apply Fin.ext
    change h%(K/K.gcd n)+(K/K.gcd n)*(k.val.val/(K/K.gcd n))=k.val.val
    rw [← (same_endpoint hK _ _ _).mp k.property, Nat.mod_add_div]
  right_inv i := by
    apply Fin.ext
    let d := K / K.gcd n
    have hp : 0 < d := Nat.div_gcd_pos_of_pos_left n hK
    change (h%d+d*i.val)/d=i.val
    rw [Nat.add_mul_div_left _ _ hp, Nat.div_eq_of_lt (Nat.mod_lt _ hp),zero_add]

theorem endpoint_count (hK : 0 < K) (n h : ℕ) :
    Fintype.card {k : Fin K // endpoint K n k.val = endpoint K n h} = K.gcd n :=
  (Fintype.card_congr (alternatives hK n h)).trans (Fintype.card_fin _)

theorem closed_laps (hK : 0 < K) (n h : ℕ) :
    endpoint K n h = 0 ↔ K / K.gcd h ∣ n := by
  have hh := same_endpoint hK h n 0
  rw [endpoint,endpoint,Nat.mul_comm h n,mul_zero,Nat.zero_mod,Nat.zero_mod] at hh
  exact hh.trans ⟨Nat.dvd_of_mod_eq_zero, Nat.mod_eq_zero_of_dvd⟩

theorem return_iff (hL : 0 < L) (hK : 0 < K) (h t : ℕ) :
    record L K h t = record L K h 0 ↔ L*(K / K.gcd h) ∣ t := by
  have origin : record L K h 0 = (0,0) := by simp [record,endpoint]
  rw [origin,record,Prod.mk.injEq,closed_laps hK]
  constructor
  · rintro ⟨a,b⟩
    have e := Nat.mod_add_div t L
    rw [a,zero_add] at e
    exact e ▸ Nat.mul_dvd_mul_left L b
  · rintro ⟨q,rfl⟩
    rw [mul_assoc, Nat.mul_mod_right,Nat.mul_div_cancel_left _ hL]
    exact ⟨rfl,dvd_mul_right _ _⟩

theorem period (hL : 0 < L) (hK : 0 < K) (h : ℕ) :
    IsLeast {t : ℕ | 0 < t ∧ record L K h t = record L K h 0} (L*(K / K.gcd h)) :=
  ⟨⟨Nat.mul_pos hL (Nat.div_gcd_pos_of_pos_left h hK),
    (return_iff hL hK _ _).mpr (dvd_refl _)⟩,
    fun _ ht => Nat.le_of_dvd ht.1 ((return_iff hL hK _ _).mp ht.2)⟩

theorem stationary (hL : 0 < L) (hK : 0 < K) :
    IsLeast {t : ℕ | 0 < t ∧ record L K 0 t = record L K 0 0} L := by
  simpa only [Nat.gcd_zero_right,Nat.div_self hK,mul_one] using period hL hK 0

theorem opposite (hL : 0 < L) (hK : 2 < K) :
    record L K 1 L ≠ record L K (K-1) L ∧
    IsLeast {t : ℕ | 0 < t ∧ record L K 1 t = record L K 1 0} (L*K) ∧
    IsLeast {t : ℕ | 0 < t ∧ record L K (K-1) t = record L K (K-1) 0} (L*K) := by
  have pos : 0 < K := by omega
  have cop : K.gcd (K-1) = 1 := by
    rw [Nat.gcd_comm, Nat.gcd_rec, show K%(K-1) = 1 by
      rw [Nat.mod_eq_sub_mod (by omega : K-1 ≤ K),show K-(K-1)=1 by omega,
        Nat.mod_eq_of_lt (by omega : 1 < K-1)]]
    simp
  refine ⟨?_,?_,?_⟩
  · intro eq
    have bad := congrArg Prod.snd eq
    simp only [record,endpoint,Nat.div_self hL,one_mul,
      Nat.mod_eq_of_lt (by omega : 1 < K), Nat.mod_eq_of_lt (by omega : K-1 < K)] at bad
    omega
  · simpa only [Nat.gcd_one_right,Nat.div_one] using period hL pos 1
  · simpa only [cop,Nat.div_one] using period hL pos (K-1)

end R2D210.Turns
