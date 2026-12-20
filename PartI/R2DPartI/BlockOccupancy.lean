import R2DPartI.CarriedIdentity
import R2DPartI.SharedEnclosure
import R2DPartI.WholeCounts

/-!
# An exact test for additive local slots on the worked passage

The native alternatives are the distinct local words. The possible
structural slots of a mark sum over all sixteen division contexts.
In an actual division, a block w is credited a positive number s w
of slots. This is a candidate reading of occupancy, not its definition
in Part I. There is no retention correction in this comparison.

Each division includes exactly one block of each net mark. The proposed
occupancy law must work for every allowed division, with the same
possibility counts and the same rule s. The overlap of the actual
divisions forces a contribution depending only on the net mark.
-/

set_option autoImplicit false
namespace R2D.PartI.BlockOccupancy
open CarriedIdentity NetMarks Divisions Realization

def native (m : ℕ) := (vocabulary.map net).count m

theorem five_words {m : ℕ} (hm : m ∈ marks) : native m = 5 := by
  have a : marks.all (fun t => native t == 5) = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp a m hm)

/-- Exact P1 for an arbitrary nonempty list of whole choices. -/
theorem occurrence {ds : List (List ℕ)} (ok : ∀ d ∈ ds, d ∈ divisions) (ne : ds ≠ [])
    {i k : ℕ} (hi : i ∈ marks) (hk : k ∈ marks) :
    Proportional (Real.log (((ds.flatMap word).count k : ℝ) / (ds.flatMap word).count i))
      (Real.log ((native k : ℝ) / native i)) 0 := by
  have once (m : ℕ) (hm : m ∈ marks) : (ds.flatMap word).count m = ds.length := by
    have a := aggregate ds ok (fun t => t == m)
    simp only [← List.count_eq_countP, List.count_eq_one_of_mem
      (show marks.Nodup by decide) hm, Nat.mul_one] at a
    exact a
  rw [Proportional, once i hi, once k hk, five_words hi, five_words hk,
    div_self (Nat.cast_pos.mpr (List.length_pos_iff.mpr ne) : (0 : ℝ) < ds.length).ne',
    div_self (by norm_num : ((5 : ℕ) : ℝ) ≠ 0), sub_self, abs_zero]

/-- Counting every compatible division and every place once. -/
def catalogue := divisions.flatMap blocks

def mass (s : Word → ℕ) (m : ℕ) (ws : List Word) :=
  ((ws.filter fun w => net w == m).map s).sum

def theta (s : Word → ℕ) (m : ℕ) := mass s m catalogue

def Positive (s : Word → ℕ) : Prop := ∀ x ∈ vocabulary, 0 < s x

theorem in_catalogue {x : Word} : x ∈ catalogue ↔ x ∈ vocabulary := by
  simp [vocabulary, catalogue]

theorem sixteen_places {m : ℕ} (hm : m ∈ marks) :
    (catalogue.filter fun x => net x == m).length = 16 := by
  have h : marks.all (fun a => (catalogue.filter fun x => net x == a).length == 16)
      = true := by decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h m hm)

theorem positive {s : Word → ℕ} (pos : Positive s) {m : ℕ} (hm : m ∈ marks) :
    0 < theta s m := by
  generalize he : catalogue.filter (fun x => net x == m) = xs
  have len := sixteen_places hm
  rw [he] at len
  unfold theta mass
  rw [he]
  cases xs with
  | nil => contradiction
  | cons w ws =>
    have mem : w ∈ catalogue.filter (fun x => net x == m) := he.symm ▸ List.mem_cons_self
    exact Nat.add_pos_left (pos w (in_catalogue.mp (List.mem_filter.mp mem).1)) _

theorem member {x y : Word} (joint : together x y = true) :
    x ∈ vocabulary ∧ y ∈ vocabulary := by
  obtain ⟨d,hd,h⟩ := List.any_eq_true.mp joint
  simp only [Bool.and_eq_true, List.contains_iff] at h
  exact ⟨appears.mpr ⟨_,hd,h.1⟩, appears.mpr ⟨_,hd,h.2⟩⟩

/-- Each word and the singleton with the same net effect have a common
comparison partner. They need not occur in the same division. -/
theorem bridge {x : Word} (hx : x ∈ vocabulary) :
    ∃ z, together x z = true ∧ together [net x] z = true := by
  have a : vocabulary.all (fun w => vocabulary.any (fun u =>
      together w u && together [net w] u)) = true := by decide +kernel
  obtain ⟨z,_,hz⟩ := List.any_eq_true.mp (List.all_eq_true.mp a x hx)
  exact ⟨z, by simpa only [Bool.and_eq_true] using hz⟩

/-- The single-division P2 prediction for a jointly admitted pair.
There is one occurrence of each mark, so the directed occurrence
log difference is zero. -/
def Predicted (s : Word → ℕ) (x y : Word) : Prop :=
  BiasedOccupancy (Real.log ((s y : ℝ) / s x)) 0
    (asymmetry (Readings.deltaP (Readings.K (native (net x)) (theta s (net x)))
      (Readings.K (native (net y)) (theta s (net y)))) 0)

def Every (s : Word → ℕ) : Prop :=
  ∀ x y, together x y = true → Predicted s x y

def Stable (s : Word → ℕ) : Prop :=
  ∀ x ∈ vocabulary, s x = s [net x]

theorem cross {s : Word → ℕ} (pos : Positive s) {x y : Word}
    (h : together x y = true) :
    Predicted s x y ↔ s y * theta s (net x) = s x * theta s (net y) := by
  obtain ⟨hx,hy⟩ := member h
  have sx : (0 : ℝ) < s x := Nat.cast_pos.mpr (pos _ hx)
  have sy : (0 : ℝ) < s y := Nat.cast_pos.mpr (pos _ hy)
  have tx : (0 : ℝ) < theta s (net x) := Nat.cast_pos.mpr (positive pos (belongs hx))
  have ty : (0 : ℝ) < theta s (net y) := Nat.cast_pos.mpr (positive pos (belongs hy))
  have same := Readings.directional_identity
    (show (0 : ℝ) < native (net x) by rw [five_words (belongs hx)]; norm_num)
    (show (0 : ℝ) < native (net y) by rw [five_words (belongs hy)]; norm_num) tx ty
  rw [five_words (belongs hx), five_words (belongs hy), sub_self, zero_add] at same
  rw [Predicted, BiasedOccupancy, asymmetry, sub_zero, zero_add, five_words (belongs hx),
    five_words (belongs hy), same, Real.log_injOn_pos.eq_iff (div_pos sy sx) (div_pos ty tx),
    div_eq_div_iff sx.ne' tx.ne', mul_comm (theta s (net y) : ℝ)]
  norm_cast

/-- A comparison through a common third word pins the two slot counts
to one another, with no transitivity hypothesis on realized words. -/
theorem necessity {s : Word → ℕ} (pos : Positive s) (h : Every s) : Stable s := by
  intro x hx
  obtain ⟨z,h1,h2⟩ := bridge hx
  have a := (cross pos h1).mp (h _ _ h1)
  have b := (cross pos h2).mp (h _ _ h2)
  have nz := positive pos (belongs (member h1).2)
  rw [show net [net x] = net x by exact Nat.zero_xor (net x)] at b
  exact Nat.eq_of_mul_eq_mul_right nz (a.symm.trans b)

theorem total {s : Word → ℕ} (st : Stable s) {m : ℕ} (hm : m ∈ marks) :
    theta s m = 16 * s [m] := by
  let xs := catalogue.filter (fun x => net x == m)
  have equal : xs.map s = xs.map (fun _ => s [m]) := by
    apply List.map_congr_left
    intro x h
    obtain ⟨hc,e⟩ := List.mem_filter.mp h
    exact (st x (in_catalogue.mp hc)).trans (by rw [beq_iff_eq.mp e])
  change (xs.map s).sum = _
  rw [equal, List.map_const', List.sum_replicate, show xs.length = 16 from sixteen_places hm]
  simp

theorem iff_stable {s : Word → ℕ} (pos : Positive s) : Every s ↔ Stable s := by
  refine ⟨necessity pos, ?_⟩
  intro st x y joint
  obtain ⟨hx,hy⟩ := member joint
  rw [cross pos joint, total st (belongs hx), total st (belongs hy), st _ hx, st _ hy]
  ring

/-- A nonuniform count per net mark can satisfy P2, even though
the completed blocks have different elementary lengths. -/
def weighted (x : Word) := if net x = 8 then 2 else 1

theorem nonzero_bias : Every weighted ∧ theta weighted 8 = 32 ∧ theta weighted 1 = 16 := by
  have st : Stable weighted := by
    intro x _
    unfold weighted
    rw [show net [net x] = net x from Nat.zero_xor (net x)]
  have pos : Positive weighted := by intro x _; unfold weighted; split <;> decide
  exact ⟨(iff_stable pos).mpr st, by rw [total st (by decide : 8 ∈ marks)]; rfl,
    by rw [total st (by decide : 1 ∈ marks)]; rfl⟩

/-- Explicitly compare two admissible divisions with equal occurrence
counts. The elementary-slot projection distinguishes them. -/
theorem lengths :
    let a := blocks [0,3,6,9,12]
    let b := blocks [0,1,2,13,14]
    mass List.length 1 a = 3 ∧ mass List.length 8 a = 3 ∧
    mass List.length 1 b = 1 ∧ mass List.length 8 b = 11 ∧
    theta List.length 1 = 48 ∧ theta List.length 8 = 48 := by decide +kernel

theorem length_fails : ¬ Every List.length := by
  have pos : Positive List.length := by
    have h : vocabulary.all (fun w => 0 < w.length) = true := by decide +kernel
    simpa only [List.all_eq_true, decide_eq_true_eq, Positive] using h
  have test : together [1] (block 2 13) = true := by decide +kernel
  intro h
  have e := (cross pos test).mp (h _ _ test)
  revert e
  decide +kernel

end R2D.PartI.BlockOccupancy
