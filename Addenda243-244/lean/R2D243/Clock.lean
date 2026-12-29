/- Copyright © 2026 Josh E. Baker. All rights reserved. -/
import R2D243.Readability

/-!
# Addendum 243, §5. Changing the clock of comparison

Reuse the attained-record decoder and ratio equality from Addendum 241.
M is a count of *tracked* periods. A final phase alone need not supply M.
N is allowed to vanish. No orbit of a physical field is postulated here.
-/

namespace R2D243.Clock
open R2D.A241

structure Passage where
  N : Nat
  M : Nat
  L : Nat
  periods_pos : 0 < M
  local_pos : 0 < L

def gravity (p : Passage) : Tally := ⟨p.N, p.L, p.local_pos⟩
def calibration (p : Passage) : Tally := ⟨p.N, p.M, p.periods_pos⟩
def clock (p : Passage) : Tally := ⟨p.M, p.L, p.local_pos⟩

/-- Eq. (243.6) works even if only the ratio M/L, rather than either raw
count, agrees. Positivity of both period and closure counts matters. -/
theorem change_reference {x y : Passage} (agree : SameRate (clock x) (clock y)) :
    SameRate (gravity x) (gravity y) ↔ SameRate (calibration x) (calibration y) := by
  change x.M * y.L = y.M * x.L at agree
  change x.N * y.L = y.N * x.L ↔ x.N * y.M = y.N * x.M
  constructor
  · intro h
    apply Nat.eq_of_mul_eq_mul_right x.local_pos
    calc
      x.N * y.M * x.L = x.N * (y.M * x.L) := by ac_rfl
      _ = x.N * (x.M * y.L) := by rw [agree]
      _ = x.N * y.L * x.M := by ac_rfl
      _ = y.N * x.L * x.M := by rw [h]
      _ = y.N * x.M * x.L := by ac_rfl
  · intro h
    apply Nat.eq_of_mul_eq_mul_right x.periods_pos
    calc
      x.N * y.L * x.M = x.N * (x.M * y.L) := by ac_rfl
      _ = x.N * (y.M * x.L) := by rw [agree]
      _ = x.N * y.M * x.L := by ac_rfl
      _ = y.N * x.M * x.L := by rw [h]
      _ = y.N * x.L * x.M := by ac_rfl

variable {X Q : Type} {q : X → Q} {p : X → Passage}

theorem clock_agrees (periods : Retains q (fun x => (p x).M))
    (closures : Retains q (fun x => (p x).L)) {x y : X} (e : q x = q y) :
    SameRate (clock (p x)) (clock (p y)) := by
  unfold SameRate clock
  simp only [periods x y e, closures x y e]

theorem hidden_iff_calibration_hidden
    (ratio : ∀ x y, q x = q y → SameRate (clock (p x)) (clock (p y))) :
    Hidden q (gravity ∘ p) ↔ Hidden q (calibration ∘ p) := by
  constructor
  · rintro ⟨x,y,e,ne⟩
    exact ⟨x,y,e, fun h => ne ((change_reference (ratio x y e)).mpr h)⟩
  · rintro ⟨x,y,e,ne⟩
    exact ⟨x,y,e, fun h => ne ((change_reference (ratio x y e)).mp h)⟩

/-- Proposition 243.3 in the same language of decoders used in 241 and 242. -/
theorem readable_iff_calibrated (periods : Retains q (fun x => (p x).M))
    (closures : Retains q (fun x => (p x).L)) :
    ReadsRate q (gravity ∘ p) ↔ ReadsRate q (calibration ∘ p) := by
  rw [rate_decoder_iff, rate_decoder_iff]
  exact not_congr (hidden_iff_calibration_hidden
    (p := p) (fun _ _ e => clock_agrees periods closures e))

theorem horizon_excludes_calibration (periods : Retains q (fun x => (p x).M))
    (closures : Retains q (fun x => (p x).L))
    (lost : Hidden q (gravity ∘ p)) : ¬ ReadsRate q (calibration ∘ p) := by
  intro h
  exact (rate_decoder_iff _ _).mp ((readable_iff_calibrated periods closures).mpr h) lost

/-- A known rational number u/v of occurrences per period suffices. -/
theorem fixed_calibration_resolves (periods : Retains q (fun x => (p x).M))
    (closures : Retains q (fun x => (p x).L)) (u v : Nat) (hv : 0 < v)
    (rule : ∀ x, (p x).N * v = u * (p x).M) : ReadsRate q (gravity ∘ p) := by
  apply (readable_iff_calibrated periods closures).mpr
  refine ⟨fun _ => ⟨u,v,hv⟩, ?_⟩
  exact fun x => (rule x).symm

theorem one_per_period (periods : Retains q (fun x => (p x).M))
    (closures : Retains q (fun x => (p x).L)) (rule : ∀ x, (p x).N = (p x).M) :
    ReadsRate q (gravity ∘ p) :=
  fixed_calibration_resolves periods closures 1 1 (by decide) (fun x => by simp [rule x])

/-- The example is a pair of possible assignments to a record. It does not
claim that those records exhaust all exterior readings of a black hole. -/
def examplePassage (b : Bool) : Passage := ⟨if b then 4 else 2, 2, 4, by decide, by decide⟩
def tracked (b : Bool) := ((examplePassage b).M, (examplePassage b).L)

theorem same_periods_two_rates :
    tracked false = tracked true ∧
    SameRate (gravity (examplePassage false)) ⟨1,2,by decide⟩ ∧
    SameRate (gravity (examplePassage true)) ⟨1,1,by decide⟩ ∧
    Hidden tracked (gravity ∘ examplePassage) ∧
    Hidden tracked (calibration ∘ examplePassage) := by
  refine ⟨rfl, ?_, ?_, ⟨false,true,rfl,?_⟩, ⟨false,true,rfl,?_⟩⟩
  all_goals unfold SameRate; decide

theorem additional_reading_suffices :
    ReadsRate (fun b => (tracked b, (examplePassage b).N))
      (gravity ∘ examplePassage) := by
  apply (rate_decoder_iff _ _).mpr
  rintro ⟨x,y,e,ne⟩
  exact ne ((same_local_iff (show (gravity (examplePassage x)).L =
    (gravity (examplePassage y)).L from rfl)).mpr (congrArg Prod.snd e))

/-- Without M/L, even a known calibration of one need not recover N/L. -/
def untracked (b : Bool) : Passage :=
  ⟨if b then 2 else 1, if b then 2 else 1, 4, by split <;> decide, by decide⟩

theorem period_record_matters :
    ReadsRate (fun _ => ()) (calibration ∘ untracked) ∧
    Hidden (fun _ => ()) (gravity ∘ untracked) := by
  refine ⟨⟨fun _ => ⟨1,1,by decide⟩, ?_⟩, false,true,rfl,?_⟩
  · intro b
    cases b <;> unfold SameRate <;> decide
  · unfold SameRate
    decide

end R2D243.Clock
