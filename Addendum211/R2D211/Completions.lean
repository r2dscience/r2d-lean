import R2D211.Common

/-! All binary policy completions for the four fixed calibrated forecasts. -/
namespace R2D211
namespace Completions
open Whole.Crossing Setting
abbrev Family := Setting → Bool → Bool → Bool
abbrev Missing := Fin 4 → Bool

def idx : Setting → Fin 4 | one => 0 | two => 1 | three => 2 | four => 3
def item (i : Fin 4) : Setting := match i.val with
  | 0 => one | 1 => two | 2 => three | _ => four

theorem inverse (i : Setting) : item (idx i) = i := by cases i <;> rfl
theorem back : ∀ j : Fin 4, idx (item j) = j := by decide

def ok (a : Family) :=
  ∀ i h p, a i h (forecast i h) = act .follow i h (forecast i h) ∧
    a i false p = act .follow i false p

def complete (b : Missing) : Family :=
  fun i h p => if h && !p then b (idx i) else act .follow i h p

def erase (a : Family) : Missing := fun j => a (item j) true false

theorem extends_observations (b : Missing) : ok (complete b) := by
  intro i h p
  cases i <;> cases h <;> cases p <;> exact ⟨rfl,rfl⟩

theorem recover_bits (b : Missing) : erase (complete b) = b := by
  funext j
  simp [erase,complete,back]

theorem recover_table (a : Family) (ha : ok a) : complete (erase a) = a := by
  funext i h p
  cases h with
  | false => exact (ha i false p).2.symm
  | true =>
    cases p with
    | false => simp [complete,erase,inverse]
    | true =>
      have ht := (ha i true true).1.symm
      cases i <;> exact ht

def tables := (Common.words 4).map complete

theorem all_tables (a : Family) : a ∈ tables ↔ ok a := by
  rw [tables,List.mem_map]
  constructor
  · rintro ⟨b,_,rfl⟩
    exact extends_observations b
  · intro h
    exact ⟨erase a,Common.word_cover 4 _,recover_table a h⟩

theorem sixteen : tables.Nodup ∧ tables.length = 16 := by
  constructor
  · apply Common.map_once _ _ (Common.word_once 4)
    intro b c h
    exact (recover_bits b).symm.trans ((congrArg erase h).trans (recover_bits c))
  · simp [tables,Common.word_count]

def operative (a : Family) :=
  count (fun i => a i true (forecast i false) != a i true (forecast i true))
def frequency (k : Nat) : Nat := (tables.filter (fun a => operative a == k)).length

set_option maxRecDepth 4096 in
theorem histogram : [frequency 0,frequency 1,frequency 2,frequency 3] = [2,6,6,2] := by
  decide

end Completions
end R2D211
