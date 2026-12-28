/-
R²D • Matching several projected records
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
A view records the unordered list of all projected triples with repetitions.
The permutation can differ between views. Registration instead requires
joint answers for the same occurrence. The last examples fit the even-sum
geometry of the four-cell completion catalogue.
-/
namespace R2D.Matching

abbrev Point := Int × Int × Int
abbrev View := Point → Int × Int
abbrev Scene := List Point
local instance : BEq Point := instBEqOfDecidableEq

def xy (p : Point) := (p.1,p.2.1)
def xz (p : Point) := (p.1,p.2.2)
def yz (p : Point) := p.2
def agrees (f : View) (a b : Scene) := (a.map f).Perm (b.map f)
def three (a b : Scene) := agrees xy a b ∧ agrees xz a b ∧ agrees yz a b

/-- Registration of two projections determines one triple. -/
theorem registered (p q : Point) : xy p = xy q ∧ xz p = xz q ↔ p = q := by
  rcases p with ⟨x,y,z⟩
  rcases q with ⟨u,v,w⟩
  simp only [xy,xz,Prod.mk.injEq]
  exact ⟨fun h => ⟨h.1.1,h.1.2,h.2.2⟩, fun h => ⟨⟨h.1,h.2.1⟩,h.1,h.2.2⟩⟩

theorem match_one {a b : Scene} {p : Point} {f : View}
    (h : agrees f a b) (hp : p ∈ a) : ∃ q ∈ b, f q = f p :=
  List.mem_map.mp (List.Perm.mem_iff h |>.mp (List.mem_map_of_mem hp))

/-- A unique shared first coordinate suffices to match the two readings. -/
theorem unique_key {a b : Scene} {p : Point}
    (h : agrees xy a b) (k : agrees xz a b) (hp : p ∈ a)
    (key : ∀ q ∈ b, ∀ r ∈ b, q.1 = r.1 → q = r) : p ∈ b := by
  obtain ⟨q,hq,eq⟩ := match_one h hp
  obtain ⟨r,hr,er⟩ := match_one k hp
  have same := key q hq r hr ((congrArg Prod.fst eq).trans (congrArg Prod.fst er).symm)
  subst r
  exact (registered q p).mp ⟨eq,er⟩ ▸ hq

theorem distinct_length {α : Type} [DecidableEq α] {l s : List α}
    (h : l.Nodup) (sub : l ⊆ s) : l.length ≤ s.length := by
  induction l generalizing s with
  | nil => exact Nat.zero_le _
  | cons a t ih =>
    obtain ⟨n,nd⟩ := List.nodup_cons.mp h
    have mem : a ∈ s := sub (List.mem_cons_self ..)
    have rest : t ⊆ s.erase a := by
      intro p hp
      have ne : p ≠ a := by rintro rfl; exact n hp
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hp))
    have b := ih nd rest
    rw [List.length_erase_of_mem mem] at b
    have pos := List.length_pos_of_mem mem
    rw [List.length_cons]
    omega

/-- No common triples remain. Any one triple requires three others,
    distinguished by which one of the three coordinates they keep. -/
theorem residual_four {a b : Scene} {p : Point} (hp : p ∈ a)
    (h : three a b) (dis : ∀ q ∈ a, q ∉ b) : 4 ≤ a.length := by
  obtain ⟨hxy,hxz,hyz⟩ := h
  obtain ⟨s,hs,es⟩ := match_one hyz hp
  obtain ⟨t,ht,et⟩ := match_one hxz hp
  obtain ⟨r,hr,er⟩ := match_one (List.Perm.symm (show List.Perm _ _ from hxy) :
    agrees xy b a) hs
  obtain ⟨q,hq,eq⟩ := match_one (List.Perm.symm (show List.Perm _ _ from hxz) :
    agrees xz b a) hs
  obtain ⟨u,hu,eu⟩ := match_one (List.Perm.symm (show List.Perm _ _ from hxy) :
    agrees xy b a) ht
  have sp : s ≠ p := fun e => dis p hp (e ▸ hs)
  have tp : t ≠ p := fun e => dis p hp (e ▸ ht)
  have rs : r ≠ s := fun e => dis r hr (e.symm ▸ hs)
  have qs : q ≠ s := fun e => dis q hq (e.symm ▸ hs)
  have ut : u ≠ t := fun e => dis u hu (e.symm ▸ ht)
  have nd : [p,r,q,u].Nodup := by
    rcases p with ⟨x,y,z⟩
    rcases r with ⟨a₁,a₂,a₃⟩
    rcases q with ⟨b₁,b₂,b₃⟩
    rcases u with ⟨c₁,c₂,c₃⟩
    rcases s with ⟨d₁,d₂,d₃⟩
    rcases t with ⟨e₁,e₂,e₃⟩
    simp only [xy,xz,yz,Ne,Prod.mk.injEq] at es et er eq eu sp tp rs qs ut
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,List.nodup_nil,
      Prod.mk.injEq]
    simp
    omega
  exact distinct_length nd (s := a) (by simp [List.subset_def,hp,hr,hq,hu])

theorem erase_match {a b : Scene} {p : Point} {f : View}
    (ha : p ∈ a) (hb : p ∈ b) (h : agrees f a b) : agrees f (a.erase p) (b.erase p) := by
  have e := ((List.perm_cons_erase ha).map f).symm.trans
    (List.Perm.trans h ((List.perm_cons_erase hb).map f))
  simp only [List.map_cons] at e
  exact List.Perm.cons_inv e

/-- All three unregistered pair lists determine a scene of at most
    three occurrences, including possible repeated triples. -/
theorem small_unique {a b : Scene} (h : three a b) (n : a.length ≤ 3) :
    a.Perm b := by
  by_cases overlap : ∃ p ∈ a, p ∈ b
  · obtain ⟨p,ha,hb⟩ := overlap
    have lower := List.length_pos_of_mem ha
    have step := List.length_erase_of_mem ha
    have reduced : three (a.erase p) (b.erase p) :=
      ⟨erase_match ha hb h.1,erase_match ha hb h.2.1,erase_match ha hb h.2.2⟩
    have ih := small_unique reduced (by omega)
    exact (List.perm_cons_erase ha).trans ((ih.cons p).trans (List.perm_cons_erase hb).symm)
  · have len := List.Perm.length_eq h.1
    simp only [List.length_map] at len
    have zero : a.length = 0 := by
      apply Classical.byContradiction
      intro hn
      obtain ⟨p,hp⟩ := List.exists_mem_of_length_pos (Nat.pos_of_ne_zero hn)
      have := residual_four hp h (fun q hq hq' => overlap ⟨q,hq,hq'⟩)
      omega
    rw [List.length_eq_zero_iff.mp zero,List.length_eq_zero_iff.mp (len.symm.trans zero)]
termination_by a.length
decreasing_by omega

def legal (m : Nat) (p : Point) : Prop :=
  (p.1+p.2.1+p.2.2) % 2 = 0 ∧
    p.1.natAbs + p.2.1.natAbs + p.2.2.natAbs ≤ 2*m

/-- This includes all products of the form Π f(|h_i|), in particular the
    central-binomial comparison using f(j) = choose(2m,m+j). -/
def weight (f : Nat → Nat) (p : Point) :=
  let u := (p.1+p.2.1+p.2.2)/2
  f u.natAbs * f (p.1-u).natAbs * f (p.2.1-u).natAbs * f (p.2.2-u).natAbs

def tagged (f : Nat → Nat) (v : View) (p : Point) := (v p,weight f p)

theorem same_tag {f : Nat → Nat} {w : Nat} {v : View} {a b : Scene}
    (h : agrees v a b) (hw : ∀ p ∈ a ++ b, weight f p = w) :
    (a.map (tagged f v)).Perm (b.map (tagged f v)) := by
  have remap (c : Scene) (hc : c ⊆ a ++ b) :
      c.map (tagged f v) = (c.map v).map (fun j => (j,w)) := by
    rw [List.map_map]
    apply List.map_congr_left
    intro p hp
    simp [tagged,hw p (hc hp)]
  rw [remap a (fun _ hp => List.mem_append.mpr (.inl hp)),
    remap b (fun _ hp => List.mem_append.mpr (.inr hp))]
  exact List.Perm.map _ h

def pairA : Scene := [(0,1,1),(0,-1,-1)]
def pairB : Scene := [(0,1,-1),(0,-1,1)]

theorem two_same :
    agrees xy pairA pairB ∧ agrees xz pairA pairB ∧ ¬agrees yz pairA pairB := by
  unfold agrees
  decide

theorem pair_legal (m : Nat) (hm : 1 ≤ m) :
    ∀ p ∈ pairA ++ pairB, legal m p := by
  simp [pairA,pairB,legal]
  omega

theorem pair_weights (f : Nat → Nat) :
    ∀ p ∈ pairA ++ pairB, weight f p = f 0 * f 0 * f 1 * f 1 := by
  simp [pairA,pairB,weight,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem pairs_tagged (f : Nat → Nat) :
    (pairA.map (tagged f xy)).Perm (pairB.map (tagged f xy)) ∧
    (pairA.map (tagged f xz)).Perm (pairB.map (tagged f xz)) :=
  ⟨same_tag two_same.1 (pair_weights f),same_tag two_same.2.1 (pair_weights f)⟩

def pos : Scene := [(2,2,2),(2,-2,-2),(-2,2,-2),(-2,-2,2)]
def neg : Scene := [(2,2,-2),(2,-2,2),(-2,2,2),(-2,-2,-2)]

theorem three_same : three pos neg := by
  unfold three agrees
  decide

theorem different : (2,2,2) ∈ pos ∧ (2,2,2) ∉ neg ∧ ¬pos.Perm neg := by
  decide

theorem cube_legal (m : Nat) (hm : 3 ≤ m) :
    ∀ p ∈ pos ++ neg, legal m p := by
  simp [pos,neg,legal]
  omega

theorem cube_weights (f : Nat → Nat) :
    ∀ p ∈ pos ++ neg, weight f p = f 1 * f 1 * f 1 * f 3 := by
  simp [pos,neg,weight,Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem cube_tagged (f : Nat → Nat) :
    (pos.map (tagged f xy)).Perm (neg.map (tagged f xy)) ∧
    (pos.map (tagged f xz)).Perm (neg.map (tagged f xz)) ∧
    (pos.map (tagged f yz)).Perm (neg.map (tagged f yz)) :=
  ⟨same_tag three_same.1 (cube_weights f),same_tag three_same.2.1 (cube_weights f),
    same_tag three_same.2.2 (cube_weights f)⟩

def joint (a : Scene) := (a.map fun p => p.1*p.2.1*p.2.2).sum

theorem joint_separates : joint pos = 32 ∧ joint neg = -32 := by decide

end R2D.Matching
