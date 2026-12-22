import R2DProofs.Recovery185

/-!
# Two compatible enclosures with the same one- and two-reading multiplicities

A and B are the local marks. The occurrence records whether they differ.
The enclosure relates the surviving reference to B or to a separately
permitted mark C. K is an unreported local route in both enclosures.
No probabilities or transition law are used.
-/
set_option autoImplicit false
namespace R2D.Proofs.PairedCarry
open R2D.PartI R2D.PartI.Carry R2D.Proofs.Horizons
abbrev X := Bool × Bool × Bool × Bool
def a (x : X) := x.1
def b (x : X) := x.2.1
def c (x : X) := x.2.2.1
def route (x : X) := x.2.2.2
def occ (x : X) := a x != b x
def ref (linked : Bool) (x : X) := if linked then b x else c x
def axes (x : X) : Record := (a x, occ x)
def grav (linked : Bool) (x : X) := (ref linked x, a x)
def quant (linked : Bool) (x : X) := (ref linked x, occ x)
def whole (linked : Bool) (x : X) := (ref linked x, axes x)

/-- The reference is the same coordinate of the right peer in both
families. Compatibility fixes which local mark it agrees with. -/
abbrev Entry := fun _ : Bool => Bool × Bool × Bool
def family (linked : Bool) : Family Bool Bool Entry := fun e w =>
  ((w false).1 != (w true).1) = e ∧
  (w true).2.2 = (if linked then (w true).1 else (w true).2.1) ∧
  (w false).2.2 = false

def tuple (l : Bool) (x : X) : (i : Bool) → Entry i
  | false => (a x, route x, false)
  | true => (b x, c x, ref l x)

theorem compatible (l : Bool) (x : X) : family l (occ x) (tuple l x) :=
  ⟨rfl,rfl,rfl⟩

theorem exhaustive {l e : Bool} {w : (i : Bool) → Entry i} (h : family l e w) :
    ∃ x : X, occ x = e ∧ tuple l x = w := by
  refine ⟨((w false).1,(w true).1,(w true).2.1,(w false).2.1),h.1,?_⟩
  funext i
  cases i
  · exact Prod.ext rfl (Prod.ext rfl h.2.2.symm)
  · exact Prod.ext rfl (Prod.ext rfl h.2.1.symm)

theorem distinct (l : Bool) : Function.Injective (tuple l) := by
  intro x y h
  have s := congrFun h false
  have t := congrFun h true
  exact Prod.ext ((Prod.mk.inj s).1) (Prod.ext ((Prod.mk.inj t).1)
    (Prod.ext ((Prod.mk.inj (Prod.mk.inj t).2).1) ((Prod.mk.inj (Prod.mk.inj s).2).1)))

def carried (l : Bool) (x : X) (i : Bool) : Reading (family l) :=
  ⟨occ x, ⟨i,tuple l x i⟩, representative (compatible l x) i⟩

theorem peer (l : Bool) (x : X) (i : Bool) :
    kappa (carried l x i) = occ x := rfl

theorem route_lost (l : Bool) : ¬ Determines (whole l) route := by
  intro f
  exact Bool.false_ne_true ((determines_iff _ _).mp f
    (false,false,false,false) (false,false,false,true) rfl)

theorem proper (l : Bool) :
    ¬ Determines (kappa (D := family l)) Reading.peerEntry := by
  apply no_path_on_attained
    (representative (compatible l (false,false,false,false)) false)
    (representative (compatible l (false,false,false,true)) false)
  intro h
  exact Bool.false_ne_true (congrArg (fun z : Sigma Entry => z.2.2.1) h)

def ways {Y : Type} [DecidableEq Y] (q : X → Y) (y : Y) :=
  (Finset.univ.filter fun x => q x = y).card

set_option maxRecDepth 4000 in
set_option maxHeartbeats 1500000 in
theorem marginals : ∀ l i j : Bool,
    ways a i = 8 ∧ ways occ i = 8 ∧ ways (ref l) i = 8 ∧
    ways axes (i,j) = 4 ∧ ways (grav l) (i,j) = 4 ∧ ways (quant l) (i,j) = 4 := by
  decide

set_option maxRecDepth 4000 in
set_option maxHeartbeats 2000000 in
theorem triples : ∀ g i j : Bool,
    ways (whole true) (g,i,j) = (if (i != j) = g then 4 else 0) ∧
    ways (whole false) (g,i,j) = 2 := by
  decide

theorem gravity (l : Bool) : Determines (grav l) occ ↔ l = true := by
  rw [determines_iff]
  cases l
  · exact ⟨fun f => (Bool.false_ne_true (f (false,false,false,false) (false,true,false,false) rfl)).elim,
      fun h => (Bool.false_ne_true h).elim⟩
  · refine ⟨fun _ => rfl, fun _ x y h => ?_⟩
    have k : b x = b y ∧ a x = a y := Prod.mk.inj h
    rw [occ,occ,k.1,k.2]

theorem quantum (l : Bool) : Determines (quant l) a ↔ l = true := by
  rw [determines_iff]
  cases l
  · exact ⟨fun f => (Bool.false_ne_true (f (false,false,false,false) (true,true,false,false) rfl)).elim,
      fun h => (Bool.false_ne_true h).elim⟩
  · refine ⟨fun _ => rfl, fun _ x y h => ?_⟩
    have k : b x = b y ∧ occ x = occ y := Prod.mk.inj h
    have eq := k.2
    rw [occ,occ,k.1] at eq
    have cancel : ∀ u v w : Bool, (u != w) = (v != w) → u = v := by decide
    exact cancel _ _ _ eq

theorem bare :
    ¬ Determines a occ ∧ ¬ Determines occ a := by
  constructor
  · intro h
    exact Bool.false_ne_true ((determines_iff _ _).mp h (false,false,false,false)
      (false,true,false,false) rfl)
  · intro h
    exact Bool.false_ne_true ((determines_iff _ _).mp h (false,false,false,false)
      (true,true,false,false) rfl)

end R2D.Proofs.PairedCarry
