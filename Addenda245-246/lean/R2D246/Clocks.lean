/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Std

/-!
# Addendum 246 · A complete clock and an incomplete identification

The observed coordinate is a list of remainders. A larger period carries
every old distinction even if the observer never reads the larger period.
Only advances and reads of the stipulated dials are included in a trace.
-/
namespace R2D246.Clocks

/-- Forget the additional phase. -/
def project {m k : Nat} (hm : 0 < m) (t : Fin (m*k)) : Fin m :=
  ⟨t.val % m, Nat.mod_lt _ hm⟩

/-- The j-th lift of an old phase. -/
def lift {m k : Nat} (x : Fin m) (j : Fin k) : Fin (m*k) :=
  ⟨x.val + m * j.val, by
    have h := Nat.mul_le_mul_left m (Nat.succ_le_of_lt j.isLt)
    rw [Nat.mul_succ] at h
    omega⟩

theorem project_lift {m k : Nat} (hm : 0 < m) (x : Fin m) (j : Fin k) :
    project hm (lift x j) = x := by
  apply Fin.ext
  exact (Nat.add_mul_mod_self_left x.val m j.val).trans (Nat.mod_eq_of_lt x.isLt)

theorem lift_unique {m k : Nat} (hm : 0 < m) (x : Fin m) {i j : Fin k}
    (e : lift x i = lift x j) : i = j := by
  apply Fin.ext
  exact Nat.eq_of_mul_eq_mul_left hm (Nat.add_left_cancel (congrArg Fin.val e))

/-- Together with injectivity this gives exactly k lifts of each old phase. -/
theorem all_lifts {m k : Nat} (hm : 0 < m) (t : Fin (m*k)) (x : Fin m)
    (hx : project hm t = x) : ∃ j : Fin k, lift x j = t := by
  subst x
  refine ⟨⟨t.val / m, Nat.div_lt_of_lt_mul t.isLt⟩, ?_⟩
  apply Fin.ext
  exact Nat.mod_add_div t.val m

theorem every_phase_splits {m k : Nat} (hm : 0 < m) (hk : 1 < k) (x : Fin m) :
    ∃ u v : Fin (m*k), u ≠ v ∧ project hm u = x ∧ project hm v = x := by
  let a : Fin k := ⟨0,by omega⟩
  let b : Fin k := ⟨1,hk⟩
  refine ⟨lift x a, lift x b, ?_, project_lift hm x a, project_lift hm x b⟩
  intro e
  have h : (0:Nat) = 1 := congrArg Fin.val (lift_unique hm x e)
  contradiction

def readings (ds : List Nat) (t : Nat) := ds.map (fun d => t % d)

/-- Any list of dials dividing m is read from its phase. -/
theorem factors (ds : List Nat) (m t : Nat) (h : ∀ d ∈ ds, d ∣ m) :
    readings ds (t % m) = readings ds t := by
  exact List.map_inj_left.mpr fun d hd => Nat.mod_mod_of_dvd t (h d hd)

def trace (ds : List Nat) (period initial : Nat) : Nat → List Nat :=
  fun elapsed => readings ds ((initial + elapsed) % period)

/-- Agreement at every elapsed time, with every starting phase matched
by projection. This includes any sequence of nonnegative advances. -/
theorem same_trace (ds : List Nat) (m k t : Nat) (h : ∀ d ∈ ds, d ∣ m) :
    trace ds (m*k) t = trace ds m (t % m) := by
  funext elapsed
  unfold trace
  rw [Nat.mod_add_mod, factors ds (m*k) _ (fun d hd => Nat.dvd_mul_right_of_dvd (h d hd) k),
    factors ds m _ h]

def six : List Nat := [1,2,3,4,5,6]

theorem six_divide : ∀ d ∈ six, d ∣ 60 := by
  intro d hd
  simp [six] at hd
  rcases hd with rfl|rfl|rfl|rfl|rfl|rfl <;> decide

theorem six_iff (t u : Nat) : readings six t = readings six u ↔ t % 60 = u % 60 := by
  constructor
  · intro h
    simp [readings, six] at h
    omega
  · intro h
    rw [← factors six 60 t six_divide, ← factors six 60 u six_divide, h]

theorem seven_iff (t u : Nat) :
    readings (7 :: six) t = readings (7 :: six) u ↔ t % 420 = u % 420 := by
  change (t % 7 :: readings six t) = (u % 7 :: readings six u) ↔ _
  rw [List.cons.injEq, six_iff]
  omega

theorem two_worlds (t : Nat) : trace six 420 t = trace six 60 (t % 60) := by
  exact same_trace six 60 7 t six_divide

/-- No rule of the entire six-dial trace classifies both model periods. -/
theorem no_period_detector :
    ¬ ∃ f : (Nat → List Nat) → Nat,
      (∀ t, f (trace six 60 t) = 60) ∧ (∀ t, f (trace six 420 t) = 420) := by
  rintro ⟨f, h, g⟩
  have e := g 0
  rw [two_worlds, h] at e
  contradiction

/-- A known reset to phase zero and 60 advances suffice with the extra dial. -/
theorem seventh_test :
    trace [7] 60 0 60 = [0] ∧ trace [7] 420 0 60 = [4] := by decide

end R2D246.Clocks
