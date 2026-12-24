import R2D195.Multiplicity

/-!
# Admissible counts with distinct marks

The model permits unordered collections with repetitions. The same sizes
remain possible if all entries of each collection must be different.
-/

namespace R2D195

/-- In addition to the overlap identity, require distinct entries at every record. -/
def CarriesDistinct (k l : ℤ) (r : ℕ) : Prop :=
  ∃ A B : Chart r, (∀ p, (A.marks p).Nodup) ∧ (∀ p, (B.marks p).Nodup) ∧
    ∀ d x : ℝ, B.marks (1,d,x+(k:ℝ)*d) =
      (A.marks (1,d,x)).map (fun a => a + (((l:ℝ)*d : ℝ) : Phase))

/-- The r roots admit representatives in one half-open interval of length one. -/
theorem regular_injective (r : ℕ) (hr : 0 < r) (x : ℝ) :
    Function.Injective (rootMark (r:ℤ) r x) := by
  have hr' : 0 < (r : ℝ) := by exact_mod_cast hr
  have inside (i : Fin r) : (x + (i.val : ℝ)) / r ∈ Set.Ico (x/r) (x/r + 1) := by
    rw [Set.mem_Ico, add_div]
    have h : (i.val : ℝ) < r := by exact_mod_cast i.isLt
    exact ⟨le_add_of_nonneg_right (div_nonneg (Nat.cast_nonneg _) hr'.le),
      add_lt_add_left ((div_lt_one hr').mpr h) _⟩
  intro i j h
  unfold rootMark at h
  rw [Int.cast_natCast, AddCircle.coe_eq_coe_iff_of_mem_Ico (inside i) (inside j),
    div_left_inj' hr'.ne', add_right_inj] at h
  exact Fin.ext (by exact_mod_cast h)

/-- Every permitted positive size is realizable without any coincident marks. -/
theorem distinct_iff (k l : ℤ) (r : ℕ) (hr : 0 < r) :
    CarriesDistinct k l r ↔ Carries k l r := by
  constructor
  · rintro ⟨A, B, _, _, h⟩
    exact ⟨A, B, h⟩
  intro h
  obtain ⟨m, eq⟩ := degree_from_collection h
  have hr' : (r : ℤ) ≠ 0 := by exact_mod_cast hr.ne'
  let f : ℝ → Fin r → Phase := fun x => rootMark (r:ℤ) r ((m:ℝ)*x)
  have cf : Continuous f := by
    have cont : Continuous (rootMark (r:ℤ) r) := by
      apply continuous_pi
      intro i
      exact QuotientAddGroup.continuous_mk.comp
        ((continuous_id'.add (continuous_const (y := (i.val : ℝ)))).div_const ((r:ℤ):ℝ))
    exact cont.comp (continuous_const.mul continuous_id')
  have pf : ∀ x, unordered r (f (x+1)) = unordered r (f x) := by
    have p : Function.Periodic (fun y => unordered r (rootMark (r:ℤ) r y)) 1 := by
      intro y
      have step : rootMark (r:ℤ) r (y+1) = rootMark (r:ℤ) r y ∘ (finRotate r) :=
        funext (rootMark_turn (r:ℤ) r hr' (dvd_refl _) y)
      dsimp only [unordered]
      rw [step, ← Multiset.map_map, Multiset.map_univ_val_equiv]
    intro x
    simpa only [f, mul_add, zsmul_eq_mul, mul_one] using p.zsmul m ((m:ℝ)*x)
  have nd : ∀ p, ((fromTuple f cf pf).marks p).Nodup := fun p =>
    Fintype.nodup_map_univ_iff_injective.mpr (regular_injective r hr ((m:ℝ)*p.2.2))
  refine ⟨fromTuple f cf pf, fromTuple f cf pf, nd, nd, ?_⟩
  intro d x
  have eq' : (k : ℝ) * m = ((r : ℤ) : ℝ) * l := by exact_mod_cast eq
  have changeInput : (m : ℝ) * (x + (k:ℝ)*d) =
      (m : ℝ) * x + ((r : ℤ) : ℝ) * ((l : ℝ) * d) := by
    rw [← mul_assoc ((r : ℤ) : ℝ), ← eq']
    ring
  change unordered r (f (x+(k:ℝ)*d)) = (unordered r (f x)).map _
  unfold unordered f
  rw [changeInput, Multiset.map_map]
  exact congrArg (fun g => Finset.univ.val.map g)
    (funext (rootMark_translate (r:ℤ) r hr' ((l:ℝ)*d) ((m:ℝ)*x)))

end R2D195
