import Critical.TransitTangentResolve
import Critical.MeterFactor

noncomputable section
namespace Critical.Shield.Method.Vary.Lens
open PAM4D FixedMass MeasureTheory Modes Readout Seed Filter ProbabilityTheory
open Trajectory.FirstContact RealAxis.HeatSymbol
open scoped FixedMass NNReal InnerProductSpace
local instance transitTangentBridgeInst : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 820000


open Gauge.Shot

variable (a : RealAxis.HeatSymbol) (s : ℝ)

private theorem bridge_bound (k : Grid 4) :
    ‖((Real.exp (time s/16*frequency k)*a.bridge s k : ℝ) : ℂ)‖ ≤ 4/time s := by
  let t := time s
  let x := a.ω k
  have ht : 0 < t := time_pos s
  have hx : 0 < x := a.pos k
  have hp := cutoffGreenSymbol_pos ht hx
  have hq := cutoffGreenSymbol_pos (show 0 < t/4 by positivity) hx
  have hh : cutoffGreenSymbol (t/4) x ≤ cutoffGreenSymbol t x := by
    unfold cutoffGreenSymbol
    apply div_le_div_of_nonneg_right _ hx.le
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (mul_le_mul_of_nonneg_right (by linarith) hx.le)
  have he : Real.exp (t/16*frequency k)*freeHeatSymbol (t/2) x ≤ freeHeatSymbol (t/4) x := by
    rw [freeHeatSymbol,freeHeatSymbol,← Real.exp_add,Real.exp_le_exp]
    have h₀ : 1 + frequency k ≤ 2*x := a.lower k
    linarith only [mul_le_mul_of_nonneg_left h₀ ht.le,mul_pos ht hx,ht]
  rw [Complex.norm_real,bridge,Real.norm_of_nonneg (mul_nonneg (Real.exp_pos _).le
    (div_nonneg (freeHeatSymbol_pos _ _).le hp.le)),← mul_div_assoc]
  refine (div_le_div_of_nonneg_right he hp.le).trans
    ((div_le_div_of_nonneg_left (freeHeatSymbol_pos _ _).le hq hh).trans ?_)
  rw [show freeHeatSymbol (t/4) x / cutoffGreenSymbol (t/4) x = correctionSymbol (t/4) x by
    rw [div_eq_iff hq.ne',mul_comm,cutoffGreenSymbol_mul_correctionSymbol (by positivity) hx]]
  exact (correctionSymbol_le_inv_time (show 0 < t/4 by positivity) hx).trans_eq (by rw [inv_div])

def exterior : Operator :=
  torusFourierMultiplier _ (div_nonneg (by norm_num) (time_pos _).le) (bridge_bound a s)

theorem exterior_norm : ‖exterior a s‖ ≤ 4/time s := torusFourierMultiplier_norm_le _ _ _


private theorem remove (k : Grid 4) :
    torusHeatSymbol 1 (time s/16) k *
    ((Real.exp (time s/16*frequency k)*a.bridge s k : ℝ) : ℂ) = (a.bridge s k : ℂ) := by
  rw [Complex.ofReal_mul,← mul_assoc,torusHeatSymbol,Complex.ofReal_exp]
  change Complex.exp (-((↑(time s/16*frequency k) : ℂ))) *
    Complex.exp (↑(time s/16*frequency k) : ℂ) * _ = _
  rw [← Complex.exp_add,neg_add_cancel,Complex.exp_zero,one_mul]

theorem exterior_pair : (torusFourierHeat (L := 1) _ (warm_pos (time_pos s)).le) * exterior a s = a.F s ∧ exterior a s * (torusFourierHeat (L := 1) _ (warm_pos (time_pos s)).le) = a.F s := by
  constructor
  · ext f : 1
    apply (torusOperatorFourierBasis 1).repr.injective
    ext k
    rw [ContinuousLinearMap.mul_apply,torusFourierHeat_repr,exterior,torusFourierMultiplier_repr,
      F,torusFourierMultiplier_repr,← mul_assoc,remove]
  ext f : 1
  apply (torusOperatorFourierBasis 1).repr.injective
  ext k
  rw [ContinuousLinearMap.mul_apply,exterior,torusFourierMultiplier_repr,torusFourierHeat_repr,
    F,torusFourierMultiplier_repr,← mul_assoc,mul_comm _ (torusHeatSymbol _ _ _),remove]

end Critical.Shield.Method.Vary.Lens
