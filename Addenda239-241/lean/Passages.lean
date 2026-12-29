import ExactMean
import Gains
import Readability
import Renewal

/-!
R²D Addendum 241. Josh E. Baker. December 2026.
The observation, the native classification and the history are separate
arguments. Equal records never silently identify two physical processes.
-/

namespace R2D.A241
open R2D.A240

section OneCut
variable {w p v : Nat}

/-- A collision in the native map makes its mean strictly larger than one. -/
theorem one_native_collision (f : Fin w × Fin p → Fin v) (onto : Covers f)
    {x y} (eq : f x = f y) (diff : x ≠ y) : v+1 ≤ w*p := by
  have le := count_bound f onto
  have ne : v ≠ w*p := fun h => diff ((maximal_iff_separates f onto).mp h x y eq)
  omega

/-- A lower bound shared by all fibers gives a lower bound on the mean. -/
theorem common_lower (f : Fin w × Fin p → Fin v) {t : Nat}
    (lower : ∀ y, t ≤ fiber f y) : v*t ≤ w*p := by
  have h := tally_le (fun _ => t) (fiber f) lower
  rwa [tally_const, fiber_total] at h

theorem binary_no_growth (f : Fin w × Fin 2 → Fin v)
    (lower : ∀ y, 2 ≤ fiber f y) : v ≤ w := by
  have h := common_lower f lower
  omega

/-- The second component encodes two directed rates. An observer reads
only the first. The native map is a bijection and has mean one. -/
def intact (u : Fin 2 × Fin 2) : Fin 4 := ⟨2*u.1.val + u.2.val, by omega⟩
def geometry (u : Fin 4) := u.val / 2
def localCases (u : Fin 2 × Fin 2) : Tally := ⟨1+u.2.val, 4, by decide⟩

theorem explicit_mean_one : ∀ y, fiber intact y = 1 := by decide

theorem distinct_geometry :
    geometry (intact (0,0)) ≠ geometry (intact (1,0)) := by decide

theorem observation_loses_rate : Hidden (fun u => geometry (intact u)) localCases := by
  exact ⟨(0,0), (0,1), rfl, by unfold SameRate; decide⟩
end OneCut

section Calibration
variable {A : Type} [Add A] [Zero A] {H Q : Type} {q : H → Q} {c : H → Tally}

/-- The fixed counter works for positive or negative gains. -/
theorem fixed_gain_reads (laws : Gain.Laws A) (g : A) (nz : g ≠ 0)
    (localRead : Retains q (fun h => (c h).L))
    (areaRead : Retains q (fun h => Gain.times (c h).N g)) :
    ReadsRate q c :=
  injective_counter (f := fun i => Gain.times i g) localRead areaRead
    (fun _ _ eq => Gain.repeats_injective laws nz eq)

/-- The exact two-way result at a fixed, nonzero measured change.
    One can use any set of histories with measured, possibly differing
    changes, provided the changes are nonzero on that set. -/
theorem mean_readable_iff_rate (laws : Gain.Laws A) (b : A)
    (d g u : H → A) (positive : ∀ h, 0 < (c h).N)
    (localRead : Retains q (fun h => (c h).L))
    (changeRead : Retains q d) (nonzero : ∀ h, d h ≠ 0)
    (step : ∀ h, g h + u h = b)
    (gain : ∀ h, d h = Gain.times (c h).N (g h)) :
    Retains q u ↔ ReadsRate q c := by
  have test : ∀ h k, q h = q k → ((c h).N = (c k).N ↔ u h = u k) := by
    intro h k e
    exact Gain.count_iff_mean laws (positive h) (nonzero h) (gain h)
      ((changeRead h k e).trans (gain k)) (step h) (step k)
  constructor
  · intro readable
    apply (rate_decoder_iff q c).mpr
    intro hidden
    obtain ⟨h,k,e,ne⟩ := hidden_forces_unequal hidden localRead
    exact ne ((test h k e).mpr (readable h k e))
  · intro rate h k e
    apply (test h k e).mp
    exact Classical.byContradiction (fun ne =>
      (rate_decoder_iff q c).mp rate ((hidden_iff_unequal localRead).mpr ⟨h,k,e,ne⟩))

/-- A hidden rate with the same local tally excludes even a single
    common *nonzero* gain for all histories with the same observation. -/
theorem no_common_mark (laws : Gain.Laws A) (g : A)
    (localRead : Retains q (fun h => (c h).L)) (hidden : Hidden q c)
    (areaRead : Retains q (fun h => Gain.times (c h).N g)) : g = 0 := by
  apply Classical.byContradiction
  intro nz
  exact (rate_decoder_iff q c).mp (fixed_gain_reads laws g nz localRead areaRead) hidden
end Calibration

section WholeCounts
open Exact

/-- Equal products after cross-raising are the exact test for equal geometric
means of positive step multiplicities. The two passages can have different
initial multiplicities and different lengths. -/
def SameMean (n m : Nat) (d e f g : Nat → Nat) : Prop :=
  (product d n)^m * (product g m)^n = (product f m)^n * (product e n)^m

/-- Full record criterion of Theorem 241.4 in integer arithmetic.
A nonunit endpoint ratio rules out a passage of length zero. -/
theorem whole_mean_readable_iff_rate {H Q : Type} {p : Nat} (hp : 0 < p)
    (q : H → Q) (c : H → Tally) (W d e : H → Nat → Nat)
    (positive : ∀ h i, i ≤ (c h).N → 0 < W h i)
    (denom : ∀ h i, i < (c h).N → 0 < e h i)
    (step : ∀ h i, i < (c h).N → d h i * W h (i+1) = e h i * (p * W h i))
    (changed : ∀ h, W h 0 ≠ W h (c h).N)
    (ratio : ∀ h k, q h = q k → W h 0 * W k (c k).N = W k 0 * W h (c h).N)
    (localRead : Retains q (fun h => (c h).L)) :
    (∀ h k, q h = q k →
      SameMean (c h).N (c k).N (d h) (e h) (d k) (e k)) ↔ ReadsRate q c := by
  have test : ∀ h k, q h = q k →
      (SameMean (c h).N (c k).N (d h) (e h) (d k) (e k) ↔ SameRate (c h) (c k)) := by
    intro h k eq
    rw [same_local_iff (localRead h k eq)]
    exact mean_iff_length hp (W h) (d h) (e h) (W k) (d k) (e k)
      (positive h) (positive k) (denom h) (denom k)
      (step h) (step k) (changed h) (ratio h k eq)
  rw [rate_decoder_iff]
  constructor
  · rintro unique ⟨h,k,eq,ne⟩
    exact ne ((test h k eq).mp (unique h k eq))
  · intro reads h k eq
    exact (test h k eq).mpr (Classical.byContradiction fun ne => reads ⟨h,k,eq,ne⟩)
end WholeCounts

section TwoPaths
/-- From a single input one event retains two bits; alternatively two
    successive events each retain one bit. The grouping depends on the
    allowed passage. Each event has eight alternatives per input. -/
def once (u : Fin 1 × Fin 8) : Fin 4 := ⟨u.2.val / 2, by omega⟩
def left (u : Fin 1 × Fin 8) : Fin 2 := ⟨u.2.val / 4, by omega⟩
def right (u : Fin 2 × Fin 8) : Fin 4 :=
  ⟨2*u.1.val + u.2.val / 4, by omega⟩
theorem once_pairs : ∀ y, fiber once y = 2 := by decide
theorem left_fours : ∀ y, fiber left y = 4 := by decide
theorem right_fours : ∀ y, fiber right y = 4 := by decide
theorem two_step_histories : ∀ y : Fin 4,
    tally 8 (fun i => tally 8 (fun j =>
      if right (left (0,i),j) = y then 1 else 0)) = 16 := by decide

/-- Both branches point to the same set of terminal realizations.
    A terminal choice is retained in the record as an extra check. -/
def observed (h : Bool × Fin 4) := (1,4,4,h.2)
def pathCount (h : Bool × Fin 4) : Tally :=
  ⟨if h.1 then 2 else 1,4,by decide⟩
theorem common_output (y : Fin 4) :
    observed (false,y) = observed (true,y) ∧
    ¬SameRate (pathCount (false,y)) (pathCount (true,y)) :=
  ⟨rfl, by change ¬(1*4 = 2*4); decide⟩
theorem witness_hides : Hidden observed pathCount :=
  ⟨(false,0), (true,0), common_output 0⟩
theorem extra_mark_recovers :
    ReadsRate (fun h : Bool × Fin 4 => (observed h, h.1)) pathCount := by
  apply (rate_decoder_iff _ _).mpr
  rintro ⟨⟨b,y⟩,⟨d,z⟩,e,ne⟩
  have bd : b = d := congrArg Prod.snd e
  subst d
  exact ne rfl
end TwoPaths
end R2D.A241
