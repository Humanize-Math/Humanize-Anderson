import PaperAlignment.CommonPhiLowArc

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLowSecondFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 850000

open Tangent Alarm
open Gauge.Shot (channel channel_norm channel_apply)
namespace PhiPlane
local notation "unitμ" => (volume : Measure UnitTorus)

namespace Micro
variable {U V P : UnitTorusOperator} {A : Hamiltonian}
  {δ c t M : ℝ} {e : UnitTorusL2} {x u v : UnitTorusDomain}


variable {s : ℝ} {a : RealAxis.HeatSymbol}

local notation "f₀" => Mass.unitVector
local notation "c₀" => cutoffGreenSymbol t 1

/-- The nonnegative part left after subtracting the anisotropic heat energy. -/
def highDefect (a : RealAxis.HeatSymbol) (t : ℝ) (R : UnitTorusOperator) :=
  ‖fluctuation t R‖^2 - smoothed a t R

theorem highDefect_nonneg (a : RealAxis.HeatSymbol) (t : ℝ) (R : UnitTorusOperator) :
    0 ≤ highDefect a t R := by
  apply sub_nonneg.mpr
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ((Mass.heat a t).le_of_opNorm_le (Mass.norm_heat a t) _).trans_eq (one_mul _)

theorem fluctuation_price (ht : 0 < t) (R : UnitTorusOperator)
    (hR : readMode (R*R) = ‖R f₀‖^2) :
    readMode (R*R)/(c₀)^2 =
      1 + (2*(c₀))*driftRate t R + ‖fluctuation t R‖^2 := by
  have hc := cutoffGreenSymbol_pos ht zero_lt_one
  have he : (⟪R f₀,f₀⟫_ℂ).re = readMode R := by
    rw [←inner_conj_symm,Complex.conj_re]
    rfl
  rw [hR,fluctuation,norm_sub_sq (𝕜 := ℂ),inner_smul_left,Complex.conj_ofReal,RCLike.re_eq_complex_re,
    Complex.re_ofReal_mul,he,norm_smul,Complex.norm_real,Real.norm_of_nonneg
      (inv_nonneg.mpr hc.le),unit_norm,driftRate]
  field_simp
  <;> ring

theorem highDefect_price (a : RealAxis.HeatSymbol) (ht : 0 < t) (R : UnitTorusOperator)
    (hR : readMode (R*R) = ‖R f₀‖^2) :
    readMode (R*R)/t^2 ≤
      1 + (2*(c₀))*driftRate t R + smoothed a t R + highDefect a t R := by
  unfold highDefect
  rw [add_assoc,show smoothed a t R + (‖fluctuation t R‖^2 - smoothed a t R) = ‖fluctuation t R‖^2 by ring,←fluctuation_price ht R hR,hR]
  exact div_le_div_of_nonneg_left (sq_nonneg _)
    (sq_pos_of_pos (cutoffGreenSymbol_pos ht zero_lt_one))
    (pow_le_pow_left₀ (cutoffGreenSymbol_pos ht zero_lt_one).le
      (cutoffGreenSymbol_le_time zero_lt_one) _)

end Micro
end PhiPlane
end Critical.Shield.Prescribed
