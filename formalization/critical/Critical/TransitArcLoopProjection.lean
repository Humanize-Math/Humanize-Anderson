import Critical.TransitArcGainProject
import Critical.TangentFlowWarmDuoForce

noncomputable section
namespace Critical.Tangent.Cubic.Feed
open PAM4D FixedMass MeasureTheory Modes Filter Topology
open scoped FixedMass InnerProductSpace ComplexConjugate
set_option maxHeartbeats 320000
local notation "I" => PAM4D.Grid 4
variable {Ω : Type} [MeasurableSpace Ω] {μ : Measure Ω}
variable {t : ℝ} {a : RealAxis.HeatSymbol} {V : Channels Ω}

open Shield.Alarm.Mass (radiusTime multiplier multiplier_pos pos)


open LinearFlow.Meter (cosine project_cosine)
open TwoLoop.Return.Difference TwoLoop.Return.Difference.Fourth
open Warm
local notation "dir" => TwoLoop.Return.Difference.direction

theorem finite_difference (f : I → ℝ) (i j : Fin 4) :
    |2*f 0 - f (dir i j) - f (-dir i j)| ≤ 512*‖Match.project f‖ := by
  have he : 2*f 0 - f (dir i j) - f (-dir i j) = 2*unit*cosine f i j := by
    have hu := zero_lt_one.trans_le unit_range.1
    rw [cosine,mul_assoc,mul_div_cancel₀ _ hu.ne']
    ring
  rw [he,abs_mul,abs_mul,abs_of_pos zero_lt_two,abs_of_pos (zero_lt_one.trans_le unit_range.1)]
  exact (mul_le_mul (mul_le_mul_of_nonneg_left unit_range.2 zero_le_two)
    (project_cosine f i j) (abs_nonneg _) (by norm_num)).trans_eq (by ring)

theorem project_unsmooth {s D : ℝ} {f : I → ℝ} (hs : 0 ≤ s) (hu : s ≤ 1/16)
    (h : Variation (smooth s f) s s D) :
    ‖Match.project f‖ ≤ 2048*D := by
  apply finite_project
  intro i j
  let k := dir i j
  let p := Real.exp (-(s/16)*frequency k)
  have hk : frequency k ≤ 128 := direction_bound i j
  have ha : 1 - 8*s ≤ p := by
    unfold p
    linarith only [Real.add_one_le_exp (-(s/16)*frequency k),
      mul_le_mul_of_nonneg_left hk hs]
  have hb : p ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg
    (by linarith only [hs]) (squareSum_nonneg _))
  have he : p * (2*f 0 - f k - f (-k)) =
      (2*smooth s f 0 - smooth s f k - smooth s f (-k)) + 2*(p-1)*f 0 := by
    rw [at_origin,smooth,smooth,opposite_frequency]
    unfold p
    ring
  have hc := h.scalar
  rw [at_origin] at hc
  have hp : |2*(p-1)*f 0| ≤ 16*D := by
    rw [abs_mul,abs_mul,abs_of_pos zero_lt_two,abs_of_nonpos (sub_nonpos.mpr hb)]
    linarith only [hc,mul_le_mul_of_nonneg_right ha (abs_nonneg (f 0))]
  have hh : |p * (2*f 0 - f k - f (-k))| ≤ 528*D := by
    rw [he]
    exact (abs_add_le _ _).trans ((add_le_add
      ((finite_difference _ i j).trans (mul_le_mul_of_nonneg_left h.matrix (by norm_num))) hp).trans_eq
      (by ring))
  rw [abs_mul,abs_of_pos (show 0 < p from Real.exp_pos _)] at hh
  change |2*f 0 - f k - f (-k)| ≤ _
  linarith only [hh,h.positive,mul_le_mul_of_nonneg_right
    (by linarith only [ha,hu] : 1/2 ≤ p) (abs_nonneg (2*f 0-f k-f (-k)))]

end Critical.Tangent.Cubic.Feed
