import R2D210

open R2D210 Real Filter Topology
open scoped ComplexConjugate

-- Radial closure, full closure and the retained direction.
example : Turns.record 4 12 1 4 = (0,1) := by decide
example : Turns.record 4 12 5 4 = (0,5) := by decide
example : Turns.record 4 12 11 4 = (0,11) := by decide
example : IsLeast {t : ℕ | 0 < t ∧ Turns.record 4 12 1 t = Turns.record 4 12 1 0} 48 :=
  Turns.period (by decide : 0 < 4) (by decide : 0 < 12) 1
example : IsLeast {t : ℕ | 0 < t ∧ Turns.record 4 12 5 t = Turns.record 4 12 5 0} 48 :=
  Turns.period (by decide : 0 < 4) (by decide : 0 < 12) 5
example : Fintype.card {k : Fin 12 // Turns.endpoint 12 4 k.val = Turns.endpoint 12 4 1} = 4 :=
  Turns.endpoint_count (by decide : 0 < 12) 4 1
example : Turns.endpoint 12 4 10 = Turns.endpoint 12 4 1 := by decide
example (A B : ℂ) : Labels.marker (-A) (-B) = Labels.marker A B := (Labels.reverse A B 1).1
example (A B t : ℂ) : Labels.marker (t*A) (conj t*B) = t^2*Labels.marker A B :=
  Labels.differential t A B

-- A cut, a support comparison and a pair of shells.
example (S : Catalog.Profile (fun _ : Fin 2 => 4)) (w : Catalog.Record (fun _ : Fin 2 => 4)) :
    Nat.card {z // Catalog.admits S w z} = ∏ i, (S i).card := Catalog.uniform S w
example (N H : ℝ) (hn : 0 < N) (hh : 0 < H) :
    (1/2:ℝ)*(1/(N*H)) = 1/2 ↔ N*H = (1/2)/(1/2) :=
  Static.fraction_iff hn hh (by norm_num) rfl
example : Dyadic.test (fun _ => 1) (1/4) = 0 := by norm_num [Dyadic.test]
example : Dyadic.test (fun t => 1-t) (1/4) = -(4/3) := by norm_num [Dyadic.test]
example (e : ℝ) (he : |e| ≤ 1) :
    Tendsto (fun x => Profile.turn (fun _ => 1) x e / x) (𝓝[>] (0:ℝ)) (𝓝 3) := by
  have ht : Tendsto (Dyadic.test (fun _ => 1)) (𝓝[>] (0:ℝ)) (𝓝 0) := by
    rw [show Dyadic.test (fun _ => 1) = (fun _ => 0) by funext t; simp [Dyadic.test]]
    exact tendsto_const_nhds
  exact (Bridge.three_iff continuous_const rfl he ht).mpr rfl

-- The exact expanded and factored expressions.
example : Radial.gap (3/5) 1 = 9/25 := by norm_num [Radial.gap]
example : Radial.rem (1/10) 1 = 2/5 := by norm_num [Radial.rem]
example : Radial.rem (1/7) (1+1/2) = 0 := by norm_num [Radial.rem]
example : Radial.rem (1/7) (1-1/2) = 2/7 := by norm_num [Radial.rem]
example : Control.coef (1/2) 0 = 1 := by norm_num [Control.coef]
example : Control.rem 0 1 (1/2) 1 = 1 := by norm_num [Control.rem]
example : Mean.correction 0 = 27/2 := by norm_num [Mean.correction]
example : Mean.correction (3/5) = 1377/100 := by norm_num [Mean.correction]
example : Orbit.avg (Orbit.q (3/5)) = 0 := (Orbit.moments _).1
example : Orbit.avg (fun u => (Orbit.q (3/5) u)^2) = 9/50 := by
  rw [(Orbit.moments _).2]
  norm_num
example (a : ℝ) : |Mean.four (1/16) (3/5) a - Orbit.advance (1/16) (3/5)| ≤ 512*(1/16)^3 :=
  Orbit.four_error (by rw [abs_le]; constructor <;> norm_num) (by norm_num) le_rfl a

-- The same integrated advance with a different local calibration.
example : Blind.alt (1/32) 1 0 = 1 := Blind.normalized _ _
example : Blind.alt (1/32) 1 ((1/32)*(1+1/2)) ≠ 1 :=
  Blind.distinct (by norm_num) (by norm_num) (by norm_num)
example : Profile.turn (Blind.alt (1/32) 1) (1/32) (1/2) = Orbit.advance (1/32) (1/2) :=
  Blind.equal_advance (by norm_num) (by norm_num) (by rw [abs_le]; constructor <;> norm_num) _
example : Blind.alt Mercury.x 1 (Mercury.x*(1+1/2)) ≠ 1 :=
  Blind.distinct Mercury.domain.1 Mercury.domain.2 (by norm_num)
example : Profile.turn (Blind.alt Mercury.x 1) Mercury.x Mercury.e = Orbit.advance Mercury.x Mercury.e :=
  Blind.equal_advance Mercury.domain.1 Mercury.domain.2 Certificate.eccentric _
example (C : ℝ → ℝ) (hc : Continuous C) :
    Tendsto (fun e => Profile.turn C (1/10) e) (𝓝[>] (0:ℝ)) (𝓝 (C (1/10)/√(1-6*(1/10))-1)) :=
  Inverse.circular (by norm_num) hc

-- Rational enclosures, with a fixed nominal century conversion.
open R2D210.Mercury
example : 42.98 < century (3*x) := by linarith [leading.1]
example : 28.65 < century (2*x) := by linarith [flat_radial.1]
example : century (3*x/2) < 21.491 := by linarith [support_only.2]
example : 14.32 < century (3*x) - century (2*x) := by linarith [Certificate.radial_part.1]
example : 42.98048 < century (Orbit.advance x e) := by linarith [Certificate.integral.1]
example : century (Orbit.advance x e) < 42.98049 := by linarith [Certificate.integral.2]
example (a : ℝ) : |century (Mean.four x e a) - century (Orbit.advance x e)| < 0.00000000001 :=
  Certificate.difference a
example : Mean.pairCoefficient 0 ≠ Mean.correction e := by
  rw [Ne, Mean.pair_matches]
  norm_num [e]
example : 0 < century (Orbit.advance x e) - century (3*x) := by
  linarith [Certificate.integral.1, leading.2]
