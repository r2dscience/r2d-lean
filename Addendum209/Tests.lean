import R2D209
open R2D209 R2D209.Marks
open Finset

-- Two signs per contribution and two continuations of the receiving count.
example : Kepler.samples 10 (3/5) 0 = (4,10) := Kepler.opening.1
example : Kepler.samples 10 (3/5) half = (16,10) := Kepler.opening.2
example (m : T) : Kepler.gap 10 (3/5) m quarter = 144 := by
  rw [Kepler.quarter_gap]; norm_num
example (m : T) : Kepler.gap 10 0 m quarter = 0 := by rw [Kepler.quarter_gap]; ring
example (m : T) : Kepler.samples 10 (3/5) (m + half) ≠ Kepler.samples 10 (3/5) m :=
  Kepler.separate (by norm_num) (by norm_num) m

-- Full product versus a prescribed grid of ordinary marks.
example : (univ.image (Grid.reports (n:=2*2))).card = 4 := Grid.separate 2
example : (univ.image (Grid.marked (n:=2*2))).card = 8 := Grid.ordinary 2
example : (univ : Finset (Grid.Pair (2*2))).card = 16 := Grid.inputs 2
example : Function.Bijective (Grid.marked (n:=5)) := Lift.odd_bijective (by decide)
example (x : Grid.Pair (2*3)) : Grid.shift x ≠ x := Grid.shift_free x
example (x : Grid.Pair (2*3)) : Grid.shift (Grid.shift x) = x := Grid.shift_twice x

-- Which changes of one mark pass through joint replacement?
example : Descends (fun x => x + quarter) := shift_descends quarter
example : ¬ Descends (fun _ => 0) := reset_fails 0
example (p : Pair) : read (rev p) = read p := read_rev p
example (p : Pair) : rev p ≠ p := rev_ne p

-- Continuations around the completed family.
example : Winding.residue 1 0 = 1 := by decide
example : Winding.residue 0 (-1) = 1 := by decide
example : Winding.Collapsed 1 1 := Winding.endpoint_relations.2.1
example : Charts.Compatible 1 2 := (Charts.degree_iff 1 2).mpr (by decide)
example : Charts.Compatible 2 1 := (Charts.degree_iff 2 1).mpr (by decide)
example : ¬ Charts.Compatible 3 1 := by rw [Charts.degree_iff]; decide
example {l : ℤ} (h : Charts.Compatible 2 l) : l = 1 :=
  (Charts.select_hopf 2 l (by decide) h).2
example : ¬ ∃ f : T → T, Continuous f ∧ ∀ x, (2:ℕ) • f x = x := Winding.no_section

-- Algebra of a whole orbit and a crossed comparison.
example : Hopf.UnitPair (1:ℂ) 0 := by simp [Hopf.UnitPair]
example (A B q : ℂ) : Focus.pos (-A) (-B) q = Focus.pos A B q :=
  Focus.indistinguishable A B q
example (w : ℂ) : Hopf.direction w 0 = w := Hopf.direction_equator w
example (A : ℂ) : Complex.normSq (Exchange.mix A A) = 49/25*Complex.normSq A :=
  (Exchange.aligned A).1
example (a b c : Bool) : ((a ^^ b) ^^ (b ^^ c)) = (a ^^ c) :=
  Alignment.triangle a b c
example : IsLeast {t : ℕ | 0 < t ∧ Exchange.clock 4 false t = Exchange.clock 4 false 0} 4 :=
  Exchange.period 4 (by decide) false
example : IsLeast {t : ℕ | 0 < t ∧ Exchange.clock 4 true t = Exchange.clock 4 true 0} 8 :=
  Exchange.period 4 (by decide) true

-- Arbitrary partner reuse and the exact crossed count.
example : (∃ G : T → T → ℝ, ∀ u v, Kepler.weight 10 (3/5) (u+v) = G u v) :=
  (Kepler.separate_iff (a:=10) (e:=3/5) (by norm_num) (by norm_num)
    (fun u => u) (fun v => v)).mpr ⟨Function.injective_id,Function.injective_id⟩
example (u v : T) :
    ({Kepler.samples 10 (3/5) (u+v), Kepler.samples 10 (3/5) ((u+half)+v),
      Kepler.samples 10 (3/5) (u+(v+half)),
      Kepler.samples 10 (3/5) ((u+half)+(v+half))} : Finset (ℝ × ℝ)).card = 2 :=
  Kepler.crossed_count (by norm_num) (by norm_num) u v
