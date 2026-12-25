import Std

namespace R2D211

/-!
h ranges over prior encounters, q over possible present probes.
allowed determines which pairs occur in the enclosing comparison.
incoming names ALL external history allowed to reach this response.
The output can itself be a complete policy on a fixed continuation set.
-/
namespace Boundary
variable {H Q C M Y : Type}

def Implements (allowed : H → Q → Prop) (incoming : H → Q → C)
    (out : H → Q → Y) (memory : H → M) : Prop :=
  ∃ d : Q → C → M → Y, ∀ h q, allowed h q →
    d q (incoming h q) (memory h) = out h q

def Conflict (allowed : H → Q → Prop) (incoming : H → Q → C)
    (out : H → Q → Y) (h g : H) : Prop :=
  ∃ q, allowed h q ∧ allowed g q ∧ incoming h q = incoming g q ∧ out h q ≠ out g q

/-- Exact for unrestricted readers of the declared data. -/
theorem implements_iff [Nonempty Y] (allowed : H → Q → Prop) (incoming : H → Q → C)
    (out : H → Q → Y) (memory : H → M) :
    Implements allowed incoming out memory ↔
    ∀ h g, Conflict allowed incoming out h g → memory h ≠ memory g := by
  constructor
  · rintro ⟨d, hd⟩ h g ⟨q,ah,ag,same,diff⟩ eq
    apply diff
    rw [← hd h q ah, ← hd g q ag, same, eq]
  · intro separates
    classical
    let ans := fun (q : Q) (c : C) (m : M) (y : Y) =>
      ∀ h, allowed h q → incoming h q = c → memory h = m → y = out h q
    have ex : ∀ q c m, ∃ y, ans q c m y := by
      intro q c m
      by_cases some : ∃ h, allowed h q ∧ incoming h q = c ∧ memory h = m
      · obtain ⟨h, ah, ic, mc⟩ := some
        refine ⟨out h q, ?_⟩
        intro g ag ig mg
        exact Classical.byContradiction fun diff =>
          separates h g ⟨q,ah,ag,ic.trans ig.symm,diff⟩ (mc.trans mg.symm)
      · obtain ⟨y⟩ := (inferInstance : Nonempty Y)
        exact ⟨y, fun h ah ic mc => False.elim (some ⟨h, ah, ic, mc⟩)⟩
    exact ⟨fun q c m => Classical.choose (ex q c m),
      fun h q ah => Classical.choose_spec (ex q (incoming h q) (memory h)) h ah rfl rfl⟩

theorem no_internal_memory_iff [Nonempty Y] (allowed : H → Q → Prop)
    (incoming : H → Q → C) (out : H → Q → Y) :
    Implements allowed incoming out (fun _ => ()) ↔
    ∀ h g, ¬ Conflict allowed incoming out h g := by
  rw [implements_iff]
  simp

theorem can_supply_from_outside [Nonempty Y] (allowed : H → Q → Prop)
    (out : H → Q → Y) : Implements allowed out out (fun _ => ()) :=
  ⟨fun _ c _ => c, fun _ _ _ => rfl⟩

theorem usable_separation (allowed : H → Q → Prop)
    (incoming : H → Q → C) (out : H → Q → Y) (memory : H → M)
    (works : Implements allowed incoming out memory)
    {J : Type} (choose : J → H)
    (hard : ∀ j k, j ≠ k → Conflict allowed incoming out (choose j) (choose k)) :
    ∀ j k, memory (choose j) = memory (choose k) → j = k := by
  obtain ⟨d, hd⟩ := works
  intro j k eq
  apply Classical.byContradiction
  intro ne
  obtain ⟨q, aj, ak, same, diff⟩ := hard j k ne
  apply diff
  rw [← hd _ q aj, ← hd _ q ak, same, eq]

/- Placing a predictive calculation on the craft or in the station.
Both closed loops retain the same state. Their exported samples coincide.
The station-only option sends a complete current instruction. -/
namespace Aircraft

structure Loop (S X P A : Type) where
  predict : S → X → P
  command : P → X → A
  update : S → X → A → S

variable {S X P A : Type}
def onboard (g : Loop S X P A) (s : S) (x : X) := g.command (g.predict s x) x
def relay (a : A) : A := a
def offboard (g : Loop S X P A) (s : S) (x : X) := relay (g.command (g.predict s x) x)

/-- The first coordinate belongs to the aircraft. The second belongs to the
station. An ignorant relay has the single possible local state (). -/
def flightHere (g : Loop S X P A) (env : List (X × A) → X) :
    Nat → S × Unit → List (X × A) → List (X × A)
  | 0, _, log => log
  | n+1, pair, log =>
    let x := env log
    let a := onboard g pair.1 x
    flightHere g env n (g.update pair.1 x a, ()) ((x,a) :: log)

def flightThere (g : Loop S X P A) (env : List (X × A) → X) :
    Nat → Unit × S → List (X × A) → List (X × A)
  | 0, _, log => log
  | n+1, pair, log =>
    let x := env log
    let a := offboard g pair.2 x
    flightThere g env n ((), g.update pair.2 x a) ((x,a) :: log)

theorem all_flights (g : Loop S X P A) (env : List (X × A) → X)
    (n : Nat) (s : S) (log : List (X × A)) :
    flightHere g env n (s, ()) log = flightThere g env n ((), s) log := by
  induction n generalizing s log with
  | zero => rfl
  | succ n ih =>
    simp only [flightHere, flightThere]
    exact ih _ _

/-- These two roles can be separately tested if the imported command is held fixed. -/
def probe (g : Loop S X P A) (onCraft : Bool) (s : S) (x : X) (external : A) :=
  if onCraft then onboard g s x else relay external

theorem local_attribution (g : Loop S X P A) (s t : S) (x : X)
    (diff : onboard g s x ≠ onboard g t x) (external : A) (onCraft : Bool) :
    probe g onCraft s x external ≠ probe g onCraft t x external ↔ onCraft = true := by
  cases onCraft <;> simp [probe, diff]

end Aircraft
end Boundary

end R2D211
