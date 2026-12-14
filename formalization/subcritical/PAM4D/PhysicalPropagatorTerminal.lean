import PAM4D.PhysicalPropagatorPath
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

/-!
# Operator-norm continuity of the heat path at the terminal endpoint

Absolute integrability of the actual connector over positive heat time
gives convergence to convolution with the actual resolvent heat kernel.
-/

open Filter MeasureTheory Set
open scoped ContinuousMap Interval Topology

noncomputable section

namespace PAM4D

variable (L : ℝ) [Fact (0 < L)] {u : ℂ} (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ)

/-- Bounded convolution by the terminal angled resolvent kernel. -/
def angledConvolutionResolvent4 (hm : 0 < (m * u).re) : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ) :=
  uvBoundedConvolution volume (angledResolventHeat4 L u m) (angledResolventHeat4_integrable L hu huRe m hm)

theorem angledConvolutionConnector4_integrable_Ioi (hm : 0 < (m * u).re) :
    IntegrableOn (angledConvolutionConnector4 L hu huRe m) (Ioi 0) := by
  have hi : IntegrableOn (fun v : ℝ ↦ ∫ x : PAMTorus L, ‖angledHeatPathIntegrand4 L u m v x‖)
      (Ioi 0) := (angledIntegrand_integrable_Ioi L hu huRe m hm).norm.integral_prod_left
  refine Integrable.mono' (f := angledConvolutionConnector4 L hu huRe m) hi
    (angledConvolutionConnector4_stronglyMeasurable L hu huRe m).aestronglyMeasurable ?_
  exact .of_forall fun v ↦ uvBoundedConvolution_norm_le (volume : Measure (PAMTorus L))
    (angledHeatPathIntegrand4 L u m v) (angledHeatPathIntegrand4_integrable L hu huRe m v)

theorem angledConvolutionResolvent4_eq_integral (hm : 0 < (m * u).re) :
    angledConvolutionResolvent4 L hu huRe m hm = ∫ t in Ioi 0, angledConvolutionConnector4 L hu huRe m t := by
  ext f x
  have hi := angledConvolutionConnector4_integrable_Ioi L hu huRe m hm
  rw [ContinuousLinearMap.integral_apply hi]
  change (∫ y, angledResolventHeat4 L u m y * f (x - y)) =
    ContinuousMap.evalCLM ℂ x (∫ t in Ioi 0, (angledConvolutionConnector4 L hu huRe m t) f)
  have hif : IntegrableOn (fun t ↦ (angledConvolutionConnector4 L hu huRe m t) f) (Ioi 0) :=
    (ContinuousLinearMap.apply ℂ C(PAMTorus L, ℂ) f).integrable_comp hi
  rw [← (ContinuousMap.evalCLM ℂ x).integral_comp_comm hif]
  exact angledResolventHeat4_tested_fubini L hu huRe m hm (fun y ↦ f (x - y))
    (f.continuous.comp (continuous_const.sub continuous_id)).measurable ‖f‖
    (fun y ↦ f.norm_coe_le_norm (x - y))

/-- At the terminal heat time the propagator coefficients converge in
operator norm, with the same resolvent for every approaching clock. -/
theorem angledConvolutionPath4_tendsto_resolvent (hm : 0 < (m * u).re) :
    Tendsto (angledConvolutionPath4 L hu huRe m) atTop (𝓝 (angledConvolutionResolvent4 L hu huRe m hm)) := by
  rw [angledConvolutionResolvent4_eq_integral]
  have hEnd : Tendsto (fun v : ℝ ↦ v) atTop atTop := tendsto_id
  have h := intervalIntegral_tendsto_integral_Ioi (f := angledConvolutionConnector4 L hu huRe m) 0
    (angledConvolutionConnector4_integrable_Ioi L hu huRe m hm) hEnd
  refine h.congr' ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with v hv
  rw [intervalIntegral.integral_of_le hv, angledConvolutionPath4_eq_integral]

end PAM4D
