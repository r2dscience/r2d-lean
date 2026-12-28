/-
R²D • Recovering persistent records from unregistered views
Copyright © 2026 Josh E. Baker. All rights reserved.
-/
import Std

/-!
Each observation retains an unordered list with its multiplicities.
An individual record is assumed to be determined by two distinct readings.
Neither the order of the lists across views nor any preferred matching is
assumed. The final specialization gives integer affine readings L - t*d.
-/
namespace R2D.Recovery

variable {T A Y : Type} [DecidableEq A]

/-- If each candidate can explain at most one observation and every
    observation has a candidate, there must be at least as many candidates. -/
theorem cover_bound (fits : T → A → Prop) {ts : List T} {bs : List A}
    (nd : ts.Nodup)
    (cover : ∀ t ∈ ts, ∃ b ∈ bs, fits t b)
    (once : ∀ b ∈ bs, ∀ t ∈ ts, ∀ u ∈ ts, fits t b → fits u b → t = u) :
    ts.length ≤ bs.length := by
  induction ts generalizing bs with
  | nil => exact Nat.zero_le _
  | cons t rest ih =>
    obtain ⟨b,hb,hfit⟩ := cover t (List.mem_cons_self ..)
    obtain ⟨fresh,nodup⟩ := List.nodup_cons.mp nd
    have reduced : ∀ u ∈ rest, ∃ c ∈ bs.erase b, fits u c := by
      intro u hu
      obtain ⟨c,hc,huc⟩ := cover u (List.mem_cons_of_mem _ hu)
      have ne : c ≠ b := by
        rintro rfl
        have e := once c hc t (List.mem_cons_self ..) u (List.mem_cons_of_mem _ hu) hfit huc
        exact fresh (e.symm ▸ hu)
      exact ⟨c,(List.mem_erase_of_ne ne).mpr hc,huc⟩
    have bound := ih nodup reduced (by
      intro c hc u hu v hv
      exact once c (List.mem_of_mem_erase hc) u (List.mem_cons_of_mem _ hu)
        v (List.mem_cons_of_mem _ hv))
    rw [List.length_erase_of_mem hb] at bound
    have positive := List.length_pos_of_mem hb
    rw [List.length_cons]
    omega

/-- An individual answer can be reconstructed from two registered
    observations in this family. Only times actually used need this property. -/
def Separates (read : T → A → Y) (ts : List T) : Prop :=
  ∀ t ∈ ts, ∀ u ∈ ts, t ≠ u → ∀ a b, read t a = read t b → read u a = read u b → a = b

/-- An answer that survives every projected test belongs to the scene
    once the number of distinct views exceeds the size of that scene. -/
theorem membership {read : T → A → Y} {ts : List T} {bs : List A} {a : A}
    (sep : Separates read ts) (nd : ts.Nodup) (many : bs.length < ts.length)
    (seen : ∀ t ∈ ts, read t a ∈ bs.map (read t)) : a ∈ bs := by
  apply Classical.byContradiction
  intro absent
  have bound := cover_bound (fun t b => read t b = read t a) (bs := bs) nd
    (fun t ht => List.mem_map.mp (seen t ht)) (by
      intro b hb t ht u hu et eu
      apply Classical.byContradiction
      intro ne
      have eq := sep t ht u hu ne b a et eu
      exact absent (eq ▸ hb))
  omega

/-- No matching data are needed for this conclusion. Repeated records
    survive the argument since one matching occurrence is erased at a time. -/
theorem recover {read : T → A → Y} {ts : List T} {as bs : List A}
    (sep : Separates read ts) (nd : ts.Nodup) (many : as.length < ts.length)
    (same : ∀ t ∈ ts, (as.map (read t)).Perm (bs.map (read t))) : as.Perm bs := by
  induction as generalizing bs with
  | nil =>
    obtain ⟨t,ht⟩ := List.exists_mem_of_length_pos many
    have len := (same t ht).length_eq
    simp only [List.length_map,List.length_nil] at len
    exact List.nil_perm.mpr (List.length_eq_zero_iff.mp len.symm)
  | cons a rest ih =>
    obtain ⟨u,hu⟩ := List.exists_mem_of_length_pos (Nat.lt_of_le_of_lt (Nat.zero_le _) many)
    have len := (same u hu).length_eq
    simp only [List.length_map] at len
    have mem : a ∈ bs := membership sep nd (by omega) (by
      intro t ht
      exact (same t ht).mem_iff.mp (List.mem_map_of_mem (List.mem_cons_self ..)))
    have remove := List.perm_cons_erase mem
    have remaining : ∀ t ∈ ts,
        (rest.map (read t)).Perm ((bs.erase a).map (read t)) := by
      intro t ht
      have e := (same t ht).trans (remove.map (read t))
      simp only [List.map_cons] at e
      exact e.cons_inv
    rw [List.length_cons] at many
    exact ((ih (by omega) remaining).cons a).trans remove.symm

abbrev Line := Int × Int

def affine (t : Int) (p : Line) := p.1 - t*p.2

theorem registered {t u : Int} (ne : t ≠ u) {a b : Line}
    (h : affine t a = affine t b) (k : affine u a = affine u b) : a = b := by
  unfold affine at h k
  have slope : a.2 = b.2 := by
    apply Int.eq_of_mul_eq_mul_left (a := t - u) (by omega)
    rw [Int.sub_mul,Int.sub_mul]
    omega
  rw [slope] at h
  exact Prod.ext (by omega) slope

theorem affine_separates (ts : List Int) : Separates affine ts := by
  intro t _ u _ ne a b
  exact registered ne

/-- N+1 distinct integer views suffice for a scene of N affine records. -/
theorem affine_recovery {ts : List Int} {as bs : List Line}
    (nd : ts.Nodup) (many : as.length < ts.length)
    (same : ∀ t ∈ ts, (as.map (affine t)).Perm (bs.map (affine t))) : as.Perm bs :=
  recover (affine_separates ts) nd many same

def sameAt (a b : List Line) (t : Int) := (a.map (affine t)).Perm (b.map (affine t))

def pairA : List Line := [(6,2),(7,2)]
def pairB : List Line := [(6,1),(7,3)]

theorem pair_ambiguity :
    sameAt pairA pairB 0 ∧ sameAt pairA pairB 1 ∧ ¬sameAt pairA pairB 2 ∧
    ¬pairA.Perm pairB := by
  unfold sameAt
  decide

def tripleA : List Line := [(10,6),(14,9),(12,6)]
def tripleB : List Line := [(10,5),(14,8),(12,8)]

theorem triple_ambiguity :
    sameAt tripleA tripleB 0 ∧ sameAt tripleA tripleB 1 ∧ sameAt tripleA tripleB 2 ∧
    ¬sameAt tripleA tripleB 3 ∧ ¬tripleA.Perm tripleB := by
  unfold sameAt
  decide

theorem positive_disparities :
    ∀ p ∈ pairA ++ pairB ++ tripleA ++ tripleB, 0 < p.2 := by
  simp [pairA,pairB,tripleA,tripleB]

end R2D.Recovery
