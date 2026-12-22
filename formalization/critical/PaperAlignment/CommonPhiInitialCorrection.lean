import PaperAlignment.CommonPhiLowArc

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiInitialCorrectionFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


theorem price_estimate (ht : 0 < t) (hd : 0 < δ) (e x : UnitTorusL2)
    (h : δ*‖x‖^2 ≤ t*(⟪e,x⟫_ℂ).re) :
    |(⟪e,x⟫_ℂ).re| ≤ t/δ*‖e‖^2 := by
  have he : 0 ≤ (⟪e,x⟫_ℂ).re := nonneg_of_mul_nonneg_right
    ((mul_nonneg hd.le (sq_nonneg _)).trans h) ht
  rw [abs_of_nonneg he]
  have hb := (Complex.re_le_norm ⟪e,x⟫_ℂ).trans (norm_inner_le_norm e x)
  have hc : ‖x‖ ≤ t/δ*‖e‖ := by
    rcases (norm_nonneg x).eq_or_lt with hh | hh
    · rw [←hh]; positivity
    apply le_of_mul_le_mul_right _ hh
    rw [←sq,div_mul_eq_mul_div,div_mul_eq_mul_div,le_div_iff₀' hd,mul_assoc]
    exact h.trans (mul_le_mul_of_nonneg_left hb ht.le)
  exact (hb.trans (mul_le_mul_of_nonneg_left hc (norm_nonneg _))).trans_eq (by ring)

variable {G H : KineticMatrix} {hH : matrixCube H (1/8)} {s : ℝ} {Z : Type}
  [MeasurableSpace Z] (p : Exposure Z hH s δ) (z : Z)
local notation "f₀" => Mass.unitVector

theorem drift_estimate (hG : matrixCube G (1/8))
    (hD : p.bare.ref.D = (matrixKinetic G hG).D) :
    |driftRate (time s) (p.resolved z) + readMode (p.bare.V z)| ≤
      time s/δ * ‖p.bare.V z f₀‖^2 := by
  have hl := (screen_gap p z).lower (centeredRay p z)
  rw [diag,centeredRay_solution p z hG hD] at hl
  have he := price_estimate (time_pos _) p.pos _ _ hl
  rw [centeredRay_drift p z hG hD,norm_neg,unit_price] at he
  exact he

end Micro
end PhiPlane
end Critical.Shield.Prescribed
