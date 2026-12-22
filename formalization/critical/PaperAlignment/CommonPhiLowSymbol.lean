import PaperAlignment.CommonPhiMicroForm

import Critical.AlarmMassGreen

noncomputable section
namespace Critical.Shield.Prescribed
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter Set Topology
open RealAxis.HeatSymbol Method.Vary Method.Vary.Lens
open Trajectory.FirstContact
open scoped FixedMass NNReal InnerProductSpace
local instance commonPhiLowSymbolFact : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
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

theorem spectral_inverse {x : ℝ} (ht : 0 < t) (hx : 0 < x) :
    correctionSymbol t x = (cutoffGreenSymbol t x)⁻¹ - x := by
  apply mul_left_cancel₀ (cutoffGreenSymbol_pos ht hx).ne'
  rw [cutoffGreenSymbol_mul_correctionSymbol ht hx,mul_sub,mul_inv_cancel₀
    (cutoffGreenSymbol_pos ht hx).ne',cutoffGreenSymbol,div_mul_cancel₀ _ hx.ne']
  simp [freeHeatSymbol]

theorem green_interval {x : ℝ} (hx : 0 < x) :
    (t-s) * freeHeatSymbol t x ≤ cutoffGreenSymbol t x - cutoffGreenSymbol s x := by
  unfold cutoffGreenSymbol freeHeatSymbol
  rw [←sub_div,le_div_iff₀ hx]
  have hh := mul_le_mul_of_nonneg_left (Real.add_one_le_exp ((t-s)*x))
    (Real.exp_pos (-t*x)).le
  rw [←Real.exp_add,show -t*x+(t-s)*x = -s*x by ring] at hh
  linarith only [hh]

theorem corr_step {x : ℝ} (hs : 0 < s) (hst : s ≤ t) (hx : 0 < x) :
    (t-s) * freeHeatSymbol t x ^ 2 ≤ s*t*(correctionSymbol s x - correctionSymbol t x) := by
  have ht := hs.trans_le hst
  have hp := sub_nonneg.mpr hst
  have hs' := cutoffGreenSymbol_pos hs hx
  have ht' := cutoffGreenSymbol_pos ht hx
  have he := (mul_le_mul_of_nonneg_left
    (show freeHeatSymbol t x ^ 2 ≤ freeHeatSymbol t x from by
      rw [sq]
      exact mul_le_of_le_one_right (freeHeatSymbol_pos t x).le
        (Real.exp_le_one_iff.mpr (by nlinarith))) hp).trans
    (green_interval hx)
  have hc : 0 ≤ correctionSymbol s x - correctionSymbol t x := by
    rw [spectral_inverse hs hx,spectral_inverse ht hx,sub_sub_sub_cancel_right]
    rw [←one_div,←one_div]
    exact sub_nonneg.mpr (one_div_le_one_div_of_le hs' (sub_nonneg.mp
      ((mul_nonneg hp (sq_nonneg _)).trans he)))
  refine he.trans (le_trans ?_ (mul_le_mul_of_nonneg_right
    (mul_le_mul (cutoffGreenSymbol_le_time hx) (cutoffGreenSymbol_le_time hx) ht'.le hs.le) hc))
  rw [spectral_inverse hs hx,spectral_inverse ht hx,sub_sub_sub_cancel_right]
  apply le_of_eq
  field_simp
  <;> ring

end Micro
end PhiPlane
end Critical.Shield.Prescribed
