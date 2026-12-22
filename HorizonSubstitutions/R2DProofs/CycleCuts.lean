import R2DPartI.StableReading

/-!
# How many successive cut readings distinguish the twenty positions?

The four ordered cycles are the supplied table of Addendum 171 §171.7.
We test the distinctions required by that table, with one continuation
per position. We do not assume that any sequence of matching bare cuts
is an admissible cycle. This verification does not derive the table or
minimize over alternative choices of cycles.
-/
set_option autoImplicit false
namespace R2D.Proofs.CycleCuts
open R2D.PartI.StableReading

/-- Positions 0–4 belong to I, 5–9 to II, 10–14 to III, 15–19 to IV. -/
abbrev Position := Fin 20

def cut : Position → Fin 15
  | 0 => 0
  | 1 => 1
  | 2 => 2
  | 3 => 13
  | 4 => 14
  | 5 => 0
  | 6 => 3
  | 7 => 6
  | 8 => 9
  | 9 => 12
  | 10 => 1
  | 11 => 2
  | 12 => 3
  | 13 => 4
  | 14 => 5
  | 15 => 7
  | 16 => 8
  | 17 => 9
  | 18 => 10
  | _ => 11

def step (x : Position) : Position :=
  if h : x.val % 5 = 4 then ⟨x.val-4, by omega⟩ else ⟨x.val+1, by omega⟩

def ways (_ : Unit) (x y : Position) : ℕ := if step x = y then 1 else 0

/-- The table admits every named cut and each position returns in five steps. -/
theorem coverage :
    (∀ i : Fin 15, ∃ x : Position, cut x = i) ∧
    (∀ x, step (step (step (step (step x)))) = x) := by decide

def window : ℕ → Position → List (Fin 15)
  | 0, x => [cut x]
  | n+1, x => cut x :: window n (step x)

def readings (n : ℕ) := (List.ofFn (window n)).dedup

theorem member (n : ℕ) (r : List (Fin 15)) :
    r ∈ readings n ↔ ∃ x : Position, window n x = r := by
  simp only [readings,List.mem_dedup,List.mem_ofFn]

theorem distinct_counts :
    (readings 0).length = 15 ∧ (readings 1).length = 19 ∧ (readings 2).length = 20 := by
  decide

theorem last_pair :
    ∀ x y : Position, window 1 x = window 1 y ↔
      x = y ∨ (x = 1 ∧ y = 10) ∨ (x = 10 ∧ y = 1) := by decide

theorem diverging_cuts :
    window 2 1 = [1,2,13] ∧ window 2 10 = [1,2,3] := by decide

theorem separates : Function.Injective (window 2) := by
  intro x y h
  have k : ∀ i j, window 2 i = window 2 j → i = j := by decide
  exact k x y h

theorem one_way (f : Position → ℕ) (x : Position) :
    extend ways () f x = f (step x) := by
  simp [extend,ways]

theorem refinement (n : ℕ) (x y : Position) :
    same cut ways (n+1) x y ↔ same cut ways n x y ∧ same cut ways n (step x) (step y) := by
  classical
  constructor
  · intro h
    refine ⟨h.1,?_⟩
    have e := equiv cut ways n
    let f (z : Position) : ℕ := if same cut ways n (step x) z then 1 else 0
    have r : Respects (same cut ways n) f := by
      intro u v uv
      have iffuv : same cut ways n (step x) u ↔ same cut ways n (step x) v :=
        ⟨fun a => e.trans a uv,fun a => e.trans a (e.symm uv)⟩
      simp only [f,iffuv]
    have a := h.2 () f r
    rw [one_way,one_way] at a
    by_contra d
    simp [f,e.refl,d] at a
  · rintro ⟨a,b⟩
    refine ⟨a,?_⟩
    rintro ⟨⟩ f r
    rw [one_way,one_way]
    exact r _ _ b

private theorem shorter (n : ℕ) (x y : Position)
    (h : window (n+1) x = window (n+1) y) : window n x = window n y := by
  induction n generalizing x y with
  | zero => simpa [window] using (List.cons.inj h).1
  | succ n ih =>
    obtain ⟨a,b⟩ := List.cons.inj h
    rw [window,window,a,ih _ _ b]

/-- Agreement after n rounds of counted refinement is exactly agreement
on the current cut and the next n cuts in the specified cycle. -/
theorem window_iff (n : ℕ) (x y : Position) :
    same cut ways n x y ↔ window n x = window n y := by
  induction n generalizing x y with
  | zero => simp [same,window]
  | succ n ih =>
    rw [refinement,ih (step x) (step y)]
    exact ⟨fun h => congrArg₂ List.cons (refines_original cut ways n x y h.1) h.2,
      fun h => ⟨(ih x y).mpr (shorter n x y h),(List.cons.inj h).2⟩⟩

theorem complete (n : ℕ) (h : 2 ≤ n) (x y : Position) :
    same cut ways n x y ↔ x = y := by
  induction n, h using Nat.le_induction with
  | base => exact (window_iff _ _ _).trans separates.eq_iff
  | succ k hk ih =>
    exact ⟨fun a => ih.mp a.1,fun e => e ▸ (equiv cut ways _).refl x⟩

theorem first_stable (n : ℕ) :
    same cut ways (n+1) = same cut ways n ↔ 2 ≤ n := by
  constructor
  · intro h
    by_contra b
    have a : same cut ways n 1 10 := by
      rw [window_iff]
      rcases (show n = 0 ∨ n = 1 by omega) with rfl|rfl <;> decide
    have p := permanent cut ways h (2-n)
    rw [show n + (2-n) = 2 by omega] at p
    have x : same cut ways 2 1 10 := p.symm ▸ a
    exact (by decide : (1 : Position) ≠ 10) ((complete 2 le_rfl _ _).mp x)
  · intro h
    funext x y
    exact propext ((complete _ (by omega) x y).trans (complete _ h x y).symm)

theorem required_positions {Y : Type} (p : Position → Y)
    (h : Stable cut ways (fun x y => p x = p y)) : Function.Injective p :=
  fun x y e => (complete 2 le_rfl _ _).mp (required cut ways h 2 x y e)

end R2D.Proofs.CycleCuts
