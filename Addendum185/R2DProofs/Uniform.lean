import R2DProofs.Receiver
import Mathlib.Data.Finset.Max

/-!
# The exact quantifier needed for a universal horizon

The stage index is held fixed. A witness to necessity does not reorder
or discard any stages. Capacities may grow or shrink arbitrarily.
-/
set_option autoImplicit false
noncomputable section
open scoped Classical
namespace R2D.Proofs.Uniform
open R2D.Proofs Filter MetricRead

def Bounded (b : ℕ → ℕ) := ∃ K, ∀ n, b n ≤ K

/-- The quantifier over positive external spans matters. -/
def Universal (b : ℕ → ℕ) :=
  ∀ D R : ℕ → ℕ, (∀ n, 0 < D n) → (∀ n, 0 < R n) →
    Tendsto (Relative.contrast D R) atTop atTop →
    ∀ᶠ n in atTop, OnlyFirst (b n) (D n) (R n)

def High (b : ℕ → ℕ) (n : ℕ) := ∀ i, i ≤ n → b i ≤ b n

/-- Use the receiver's own span at every running high. -/
def challenge (b : ℕ → ℕ) (n : ℕ) := if High b n then b n else n+1

variable (b : ℕ → ℕ) (hb : ∀ n, 0 < b n)

theorem peak (m : ℕ) : ∃ i, High b i ∧ b m ≤ b i := by
  obtain ⟨i,h,d⟩ := Finset.exists_max_image (Finset.range (m+1)) b
    ⟨m,Finset.mem_range.mpr (by omega)⟩
  have k := Finset.mem_range.mp h
  exact ⟨i,fun j hj => d j (Finset.mem_range.mpr (by omega)),
    d m (Finset.mem_range.mpr (by omega))⟩

theorem arbitrarily_late (u : ¬ Bounded b) (N : ℕ) : ∃ i ≥ N, High b i := by
  by_contra! h
  apply u
  refine ⟨(Finset.range N).sup b,fun m => ?_⟩
  obtain ⟨i,t,z⟩ := peak b m
  exact z.trans (Finset.le_sup (f := b)
    (Finset.mem_range.mpr (lt_of_not_ge fun w => h i w t)))

include hb

theorem positive (n : ℕ) : 0 < challenge b n := by
  unfold challenge
  split
  · exact hb n
  · omega

theorem diverges (u : ¬ Bounded b) :
    Tendsto (Relative.contrast (challenge b) (fun _ => 1)) atTop atTop := by
  apply (Relative.growth _ _ (positive b hb) (fun _ => Nat.zero_lt_one)).mpr
  intro K _
  unfold Bounded at u
  push_neg at u
  obtain ⟨i,hi⟩ := u K
  filter_upwards [eventually_ge_atTop (max K i)] with n hn
  simp only [Nat.mul_one,challenge]
  split
  · rename_i h
    exact hi.trans_le (h i (by omega))
  · omega

/-- A divergent comparison still fits both readings arbitrarily late
if the receiver has unbounded capacity, even at sparse stages. -/
theorem escapes (u : ¬ Bounded b) :
    Tendsto (Relative.contrast (challenge b) (fun _ => 1)) atTop atTop ∧
    ∀ N, ∃ i ≥ N, Both (b i) (challenge b i) 1 := by
  refine ⟨diverges b hb u,fun N => ?_⟩
  obtain ⟨i,hi,h⟩ := arbitrarily_late b u N
  refine ⟨i,hi,?_⟩
  rw [challenge,if_pos h,both_iff (hb i) Nat.zero_lt_one (hb i),Nat.mul_one]
  exact ⟨Nat.mul_pos (hb i) (hb i),le_rfl⟩

theorem universal_iff : Universal b ↔ Bounded b := by
  constructor
  · intro all
    by_contra u
    obtain ⟨lim,ok⟩ := escapes b hb u
    obtain ⟨N,h⟩ := eventually_atTop.1 (all _ _ (positive b hb) (fun _ => Nat.zero_lt_one) lim)
    obtain ⟨i,hi,p⟩ := ok N
    exact (h i hi).2 p.2
  · rintro ⟨K,bound⟩ D R hd hr t
    have k : 0 < K := (hb 0).trans_le (bound 0)
    filter_upwards [(Relative.growth D R hd hr).mp t K k] with n hn
    exact (first_iff (hd n) (hr n) (hb n)).mpr
      ((Nat.mul_le_mul_right (R n) (bound n)).trans_lt hn)

/-- The same condition handles either orientation. -/
theorem reverse_iff :
    (∀ D R : ℕ → ℕ, (∀ n, 0 < D n) → (∀ n, 0 < R n) →
      Tendsto (Relative.contrast D R) atTop atBot →
      ∀ᶠ n in atTop, OnlyFirst (b n) (R n) (D n)) ↔ Bounded b := by
  rw [← universal_iff b hb]
  constructor
  · intro h D R hd hr t
    exact h R D hr hd ((quantum R D hr hd).mpr ((gravitational D R hd hr).mp t))
  · intro h D R hd hr t
    exact h R D hr hd ((gravitational R D hr hd).mpr ((quantum D R hd hr).mp t))

omit hb in
/-- For one specified divergence, a growing capacity can also fall behind. -/
theorem slower :
    ¬ Bounded (fun n => n+1) ∧
    Tendsto (Relative.contrast (fun n => n+2) (fun _ => 1)) atTop atTop ∧
    ∀ n, OnlyFirst (n+1) (n+2) 1 := by
  refine ⟨?_,?_,fun n => (first_iff (by omega) (by omega) (by omega)).mpr (by omega)⟩
  · rintro ⟨K,h⟩
    exact Nat.not_succ_le_self K (h K)
  · apply (Relative.growth _ _ (fun n => by omega) (fun _ => Nat.zero_lt_one)).mpr
    intro K _
    filter_upwards [eventually_ge_atTop K] with n hn
    omega

end R2D.Proofs.Uniform
