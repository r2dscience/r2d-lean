/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import Calibration
import Decisions

/-!
A single repeatable passage. Coordinates are taken relative to the start,
so that n copies have increment n times the one-passage increment. Compare
with log(bₙ/b₀) and log r. Only finiteness at the initial fiber is needed.
-/
namespace R2D229.Growth
open Calibration

variable {V B : Type} (s : Scale V)

def AtStart (bg : Nat → B) (p : Nat) : Prop :=
  ∃ (K : Nat) (code : Nat → Nat),
    (∀ n, bg n = bg 0 → code n < K) ∧
    ∀ m n, bg m = bg 0 → bg n = bg 0 → code m = code n → m*p = n*p

theorem cannot_be_constant {bg : Nat → B} {p : Nat} (hp : 0 < p)
    (finite : AtStart bg p) : ¬ ∀ n, bg n = bg 0 := by
  intro constant
  obtain ⟨K, code, small, recover⟩ := finite
  have size : K+1 ≤ K := Decisions.range_bound code
    (fun i _ => small i (constant i))
    (fun i j _ _ eq =>
      Nat.eq_of_mul_eq_mul_right hp (recover i j (constant i) (constant j) eq))
  omega

theorem negative_escapes (arch : Archimedean s) {d : V} (neg : s.lt d s.zero)
    (floor : V) : ∃ n : Nat, s.lt (rep s n d) floor := by
  rcases s.tri s.zero floor with above | eq | below
  · exact ⟨0, above⟩
  · exact ⟨1, by rwa [one_rep, ← eq]⟩
  obtain ⟨a, pos, ha⟩ := s.difference _ _ neg
  obtain ⟨gap, _, e⟩ := s.difference _ _ below
  obtain ⟨n, _, high⟩ := arch a gap pos
  have high' := (s.translate floor _ _).mpr high
  rw [← e] at high'
  refine ⟨n, (s.translate (rep s n a) _ _).mp ?_⟩
  rw [s.comm _ (rep s n d), ← rep_sum, ← ha, rep_zero, s.comm _ floor]
  exact high'

theorem positive_increment (arch : Archimedean s)
    {bg : Nat → B} {p : Nat} (hp : 0 < p) (finite : AtStart bg p)
    (coord : B → V) (cancel : ∀ x y, coord x = coord y → x = y)
    {d floor : V} (fixed : ∀ n, coord (bg n) = rep s n d)
    (bounded : ∀ n, ¬ s.lt (coord (bg n)) floor) :
    s.lt s.zero d := by
  rcases s.tri s.zero d with pos | eq | neg
  · exact pos
  · apply False.elim
    apply cannot_be_constant hp finite
    intro n
    apply cancel
    rw [fixed, fixed 0, ← eq, rep_zero, rep_zero]
  · obtain ⟨n, low⟩ := negative_escapes s arch neg floor
    exact False.elim (bounded n (by rwa [fixed]))

theorem strict_and_unbounded (arch : Archimedean s)
    {bg : Nat → B} {p : Nat} (hp : 0 < p) (finite : AtStart bg p)
    (coord : B → V) (cancel : ∀ x y, coord x = coord y → x = y)
    {d floor : V} (fixed : ∀ n, coord (bg n) = rep s n d)
    (bounded : ∀ n, ¬ s.lt (coord (bg n)) floor) :
    (∀ m n : Nat, m < n → s.lt (coord (bg m)) (coord (bg n))) ∧
    ∀ cap, ∃ n : Nat, s.lt cap (coord (bg n)) := by
  have pos := positive_increment s arch hp finite coord cancel fixed bounded
  constructor
  · intro m n less
    rw [fixed, fixed]
    exact ordered_multiples s pos less
  · intro cap
    obtain ⟨n, _, high⟩ := arch d cap pos
    exact ⟨n, by rwa [fixed]⟩

end R2D229.Growth
