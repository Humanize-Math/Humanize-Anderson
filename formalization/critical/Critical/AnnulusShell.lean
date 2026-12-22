import Critical.AnnulusSpatial

/-! A sequence of disjoint spatial probes inside every nonempty ball. -/
noncomputable section
namespace Critical.Tangent.Cylindrical.Local
open PAM4D FixedMass TopologicalSpace Set Filter Topology MeasureTheory ProbabilityTheory
open scoped ScoreNoise NNReal FixedMass InnerProductSpace ContinuousMap
local instance annularShellFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
set_option maxHeartbeats 235000


open Metric
local notation "μ" => (volume : Measure UnitTorus)


theorem supported_sequence (x : UnitTorus) {r : ℝ} (hr : 0 < r) :
    ∃ v : ℕ → RealTorusL2, Orthonormal ℝ v ∧ ∀ i, Supported (v i) (ball x r) := by
  let c := min r (1/2)
  have hc : 0 < c := lt_min hr (by norm_num)
  let t (j : ℕ) := c / ((j:ℝ)+1)
  have ht (i) : 0 < t i := div_pos hc (by positivity)
  have hu (i) : t i ≤ c := div_le_self hc.le (by simp)
  have ha : StrictAnti t := fun i j h => div_lt_div_of_pos_left hc
    (by positivity) (add_lt_add_right (Nat.cast_lt.mpr h) _)
  let S (i) := ball x (t i) \ ball x (t (i+1))
  have hm (i) : MeasurableSet (S i) := measurableSet_ball.diff measurableSet_ball
  have hp (i) : 0 < (μ).real (S i) := by
    have hh := ha (Nat.lt_succ_self i)
    unfold S
    rw [measureReal_diff (ball_subset_ball hh.le) measurableSet_ball,
      Seed.ball_small x (ht i) ((hu i).trans (min_le_right _ _)),
      Seed.ball_small x (ht (i+1)) ((hu _).trans (min_le_right _ _))]
    exact sub_pos.mpr (pow_lt_pow_left₀ (by linarith only [hh])
      (mul_nonneg (by norm_num) (ht _).le) (by decide))
  have hd {i j : ℕ} (h : i < j) : Disjoint (S i) (S j) := by
    exact disjoint_left.mpr fun _ hi hj =>
      hi.2 (ball_subset_ball (ha.antitone (show i+1 ≤ j from h)) hj.1)
  let v (i) := normalizedCell (S i) (hm i)
  have hv (i) : Supported (v i) (S i) := cell_support (S i) (hm i) (Subset.refl _)
  refine ⟨v,⟨fun i => cell_one (S i) (hm i) (hp i),fun i j h => ?_⟩,fun i => ?_⟩
  · exact separate (hv i) (hv j) ((lt_or_gt_of_ne h).elim hd (fun h => (hd h).symm))
  · exact cell_support (S i) (hm i)
      (fun z hz => ball_subset_ball ((hu i).trans (min_le_left _ _)) hz.1)

theorem real_basis : Nonempty (HilbertBasis ℕ ℝ RealTorusL2) := by
  obtain ⟨_,h,_⟩ := supported_sequence 0 zero_lt_one
  exact basis_nat h

end Critical.Tangent.Cylindrical.Local

