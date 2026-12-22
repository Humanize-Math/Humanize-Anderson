import Critical.AlarmEndDiagonal

/-! Positive endpoint costs and the geometry of the free and pinned tests. -/
noncomputable section
namespace Critical.Shield.Alarm.Mass.Force
open Function MeasureTheory PAM4D FixedMass ShortTest
open scoped FixedMass ComplexConjugate InnerProductSpace Classical
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
set_option maxHeartbeats 550000

variable {I : Type} [Fintype I] {κ w W x : ℝ} {k : I → Node}

def extent (z : Ends I) := ∑ i, ∑ j, dist (z i) (z j)

def drift (i : Foot) (u : UnitTorus) := i.elim 0 (fun p => dist p u)

def offset (k : I → Node) (z : Ends I) := ∑ i, drift (endpoint k i) (z i)

def pins (k : I → Node) : ℕ := ∑ i, (endpoint k i).elim 0 (fun _ => 1)

def weighed (κ w : ℝ) (C : Ends I → ℂ) (z : Ends I) :=
  Real.exp (4*κ*(extent z/w))*‖C z‖

structure Price (κ w W : ℝ) (C : Ends I → ℂ) : Prop where
  cont : Continuous C
  stationary : ∀ a z, C (fun i => z i+a) = C z
  pay : (∫ z, weighed κ w C z) ≤ W

theorem extent_nonneg (z : Ends I) : 0 ≤ extent z :=
  Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg

theorem extent_dist (z : Ends I) (i j : I × Bool) : dist (z i) (z j) ≤ extent z :=
  (Finset.single_le_sum (f := fun l => dist (z i) (z l))
    (fun _ _ => dist_nonneg) (Finset.mem_univ j)).trans
    (Finset.single_le_sum (f := fun l => ∑ m, dist (z l) (z m))
      (fun _ _ => Finset.sum_nonneg fun _ _ => dist_nonneg) (Finset.mem_univ i))

theorem drift_nonneg (i : Foot) (u : UnitTorus) : 0 ≤ drift i u := by
  cases i
  · exact le_rfl
  · exact dist_nonneg

theorem offset_nonneg (k : I → Node) (z : Ends I) : 0 ≤ offset k z :=
  Finset.sum_nonneg fun _ _ => drift_nonneg _ _

theorem offset_pin {i : I × Bool} {p : UnitTorus}
    (hi : endpoint k i = some p) (z : Ends I) : dist p (z i) ≤ offset k z := by
  have he := Finset.single_le_sum (f := fun l => drift (endpoint k l) (z l))
    (fun _ _ => drift_nonneg _ _) (Finset.mem_univ i)
  change drift (endpoint k i) (z i) ≤ offset k z at he
  rw [hi] at he
  exact he

theorem offset_pair {i j : I × Bool} {p q : UnitTorus}
    (hi : endpoint k i = some p) (hj : endpoint k j = some q) (z : Ends I) :
    dist p q ≤ extent z + 2*offset k z := by
  have he := offset_pin hj z
  rw [dist_comm] at he
  linarith only [offset_pin hi z,he,dist_triangle p (z i) q,
    dist_triangle (z i) (z j) q,extent_dist z i j]

def Pins (k : I → Node) (α : ℝ) : Prop :=
  (∃ i p, endpoint k i = some p) ∧ (∀ z, α ≤ 2*extent z + 4*offset k z)

theorem Pins.one {i : I × Bool} {p : UnitTorus} (hi : endpoint k i = some p) :
    Pins k 0 :=
  ⟨⟨i,p,hi⟩,fun z => by linarith only [extent_nonneg z,offset_nonneg k z]⟩

theorem Pins.two {i j : I × Bool} {p q : UnitTorus}
    (hi : endpoint k i = some p) (hj : endpoint k j = some q) : Pins k (dist p q) :=
  ⟨⟨i,p,hi⟩,fun z => by linarith only [offset_pair hi hj z,extent_nonneg z,offset_nonneg k z]⟩

theorem Pins.three {i j l : I × Bool} {p q r : UnitTorus}
    (hi : endpoint k i = some p) (hj : endpoint k j = some q)
    (hl : endpoint k l = some r) : Pins k (dist p r + dist p q) :=
  ⟨⟨i,p,hi⟩,fun z => by linarith only [offset_pair hi hl z,offset_pair hi hj z]⟩

theorem weighed_cont {C : Ends I → ℂ} (h : Continuous C) : Continuous (weighed κ w C) := by
  unfold weighed extent
  fun_prop

theorem weighed_shift {C : Ends I → ℂ} (h : Price κ w W C) (a : UnitTorus) (z : Ends I) :
    weighed κ w C (fun i => z i+a) = weighed κ w C z := by
  simp only [weighed,extent,h.stationary,dist_add_right]

end Critical.Shield.Alarm.Mass.Force
