import PaperAlignment.CommonPhiConeSlope

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiConeYoungFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)
local notation "mode" => torusOperatorMode 1
variable {κ C r t δ η : ℝ} {U : UnitTorusOperator}


def slopePrice (A η : ℝ) := A^2/(4*η)

theorem slopePrice_le {A y : ℝ} (hη : 0 < η) :
    A*y ≤ η + slopePrice A η * y^2 := by
  unfold slopePrice
  rw [div_mul_eq_mul_div,←sub_le_iff_le_add',le_div_iff₀ (by positivity)]
  linarith only [sq_nonneg (A*y-2*η)]

theorem StationaryMean.cone_slope {c s : ℝ}
    (h : StationaryMean U) (hκ : 0 < κ) (hr : 0 < r) (hu : r ≤ 1) (hs : 0 ≤ s)
    (hw : Weighted U κ r (c*s)) (hc : Mass.SpatialCost (κ/3) C)
    (hη : 0 < η) {D : ℝ} (hd : slopePrice ((c+c)*coneRatio κ C) η ≤ D) :
    ModeSlope U (r^2) s η D := by
  intro k
  refine (h.mode_diff hκ hr hu hw k hc).trans ?_
  rw [show (c*s+c*s)*(coneRatio κ C*(r*Real.sqrt (massiveFrequency 1 k))) =
      s*(((c+c)*coneRatio κ C)*(r*Real.sqrt (massiveFrequency 1 k))) by ring]
  refine mul_le_mul_of_nonneg_left ((slopePrice_le hη).trans ?_) hs
  rw [mul_pow r,Real.sq_sqrt (massiveFrequency_pos zero_lt_one _).le,mul_assoc D]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_right hd
    (mul_nonneg (sq_nonneg _) (massiveFrequency_pos zero_lt_one _).le))

end PhiPlane
end Critical.Shield.Prescribed
