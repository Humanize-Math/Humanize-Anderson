import FixedMass.Model
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Constructions.Pi

/-! Exact volumes in the maximum metric on the unit four-torus. -/
noncomputable section
namespace Critical.Seed
open FixedMass MeasureTheory Metric Filter Topology
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

/-- Approach the radius from below by closed arcs. This also handles the
half-period endpoint, where the open arc omits the antipodal point. -/
private theorem circle_ball (x : AddCircle (1:ℝ)) (r : ℝ) :
    volume (ball x r) = ENNReal.ofReal (min 1 (2*r)) := by
  apply le_antisymm
  · exact (measure_mono ball_subset_closedBall).trans_eq (AddCircle.volume_closedBall 1 r)
  · have hc : Continuous (fun s : ℝ => ENNReal.ofReal (min 1 (2*s))) :=
      ENNReal.continuous_ofReal.comp (continuous_const.min (continuous_const.mul continuous_id))
    have ht : Tendsto (fun s : ℝ => ENNReal.ofReal (min 1 (2*s))) (𝓝[<] r)
        (𝓝 (ENNReal.ofReal (min 1 (2*r)))) := hc.continuousWithinAt
    refine le_of_tendsto ht ?_
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [← AddCircle.volume_closedBall (x := x)]
    exact measure_mono (closedBall_subset_ball hs)

theorem ball_volume (z : UnitTorus) {r : ℝ} (hr : 0 < r) :
    (volume : Measure UnitTorus).real (ball z r) = (min 1 (2*r))^4 := by
  rw [Measure.real,volume_pi_ball z hr]
  simp only [circle_ball,Finset.prod_const,Finset.card_univ,Fintype.card_fin,
    ENNReal.toReal_pow,ENNReal.toReal_ofReal (show 0 ≤ min 1 (2*r) by positivity)]

theorem ball_small (z : UnitTorus) {r : ℝ} (hr : 0 < r) (hu : r ≤ 1/2) :
    (volume : Measure UnitTorus).real (ball z r) = (2*r)^4 := by
  rw [ball_volume z hr,min_eq_right (by linarith only [hu] : 2*r ≤ 1)]

theorem ball_upper (z : UnitTorus) {r : ℝ} (hr : 0 < r) :
    (volume : Measure UnitTorus).real (ball z r) ≤ (2*r)^4 := by
  rw [ball_volume z hr]
  exact pow_le_pow_left₀ (by positivity) (min_le_right _ _) 4

end Critical.Seed

