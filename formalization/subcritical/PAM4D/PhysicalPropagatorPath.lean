import PAM4D.HeatPathRegularity
import PAM4D.Ultraviolet

/-!
# Differentiability of the physical propagator in operator norm

The propagator is convolution on the continuous functions on the compact
Haar torus. Its derivative is convolution by the physical heat connector.
-/

open Filter MeasureTheory Set
open scoped ContinuousMap Interval Topology

noncomputable section

namespace PAM4D

section Convolution

variable {X : Type*} [TopologicalSpace X] [FirstCountableTopology X] [CompactSpace X]
  [AddCommGroup X] [IsTopologicalAddGroup X] [MeasurableSpace X] [BorelSpace X]
  (μ : Measure X)

/-- The bounded realization of the convolution acting in the physical
vertex coefficients. -/
def uvBoundedConvolution (K : X → ℂ) (hK : Integrable K μ) : C(X, ℂ) →L[ℂ] C(X, ℂ) :=
  (uvConvolution μ K hK).mkContinuous (∫ x, ‖K x‖ ∂μ) (uvConvolution_norm_le μ K hK)

@[simp] theorem uvBoundedConvolution_toLinearMap (K : X → ℂ) (hK : Integrable K μ) :
    (uvBoundedConvolution μ K hK).toLinearMap = uvConvolution μ K hK := rfl

theorem uvBoundedConvolution_norm_le (K : X → ℂ) (hK : Integrable K μ) :
    ‖uvBoundedConvolution μ K hK‖ ≤ ∫ x, ‖K x‖ ∂μ :=
  ContinuousLinearMap.opNorm_le_bound _ (integral_nonneg (fun _ ↦ norm_nonneg _))
    (uvConvolution_norm_le μ K hK)

theorem uvBoundedConvolution_sub {K H : X → ℂ} (hK : Integrable K μ) (hH : Integrable H μ) :
    uvBoundedConvolution μ K hK - uvBoundedConvolution μ H hH =
      uvBoundedConvolution μ (K - H) (hK.sub hH) := by
  ext f x
  change (∫ y, K y * f (x - y) ∂μ) - (∫ y, H y * f (x - y) ∂μ) =
    ∫ y, (K y - H y) * f (x - y) ∂μ
  simp_rw [sub_mul, integral_sub (uvConvolution_slice_integrable μ hK f x)
    (uvConvolution_slice_integrable μ hH f x)]

end Convolution

variable (L : ℝ) [Fact (0 < L)] {u : ℂ}
  (hu : ‖u‖ = 1) (huRe : 0 < u.re) (m : ℂ)

/-- Bounded convolution by the actual propagator at heat time `s`. -/
def angledConvolutionPath4 (s : ℝ) : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ) :=
  uvBoundedConvolution volume (angledHeatPath4 L u m s) (angledHeatPath4_integrable L hu huRe m s)

/-- Bounded convolution by the actual connector at heat time `s`. -/
def angledConvolutionConnector4 (s : ℝ) : C(PAMTorus L, ℂ) →L[ℂ] C(PAMTorus L, ℂ) :=
  uvBoundedConvolution volume (angledHeatPathIntegrand4 L u m s)
    (angledHeatPathIntegrand4_integrable L hu huRe m s)

theorem angledConvolutionConnector4_continuousAt {s : ℝ} (hs : 0 < s) :
    ContinuousAt (angledConvolutionConnector4 L hu huRe m) s := by
  rw [ContinuousAt, tendsto_iff_norm_sub_tendsto_zero]
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (angledHeatPathIntegrand4_norm_sub_tendsto_zero L hu huRe m hs) (fun _ ↦ norm_nonneg _) ?_
  intro v
  dsimp only [angledConvolutionConnector4]
  rw [uvBoundedConvolution_sub]
  exact uvBoundedConvolution_norm_le _ _ _

theorem angledConvolutionConnector4_stronglyMeasurable :
    StronglyMeasurable (angledConvolutionConnector4 L hu huRe m) := by
  let F := angledConvolutionConnector4 L hu huRe m
  refine stronglyMeasurable_of_restrict_of_restrict_compl (s := Ioi (0 : ℝ)) measurableSet_Ioi ?_ ?_
  · have hc : ContinuousOn F (Ioi 0) :=
      fun s hs ↦ (angledConvolutionConnector4_continuousAt L hu huRe m hs).continuousWithinAt
    exact (continuousOn_iff_continuous_restrict.1 hc).stronglyMeasurable
  · have hz : ((Ioi (0 : ℝ))ᶜ.restrict F) = fun _ ↦ 0 := by
      funext s
      have hs : ¬ 0 < (s : ℝ) := s.property
      ext f x
      change (∫ y, angledHeatPathIntegrand4 L u m (s : ℝ) y * f (x - y)) = 0
      simp [angledHeatPathIntegrand4, angledTorusHeat4, hs]
    rw [hz]
    exact stronglyMeasurable_const

theorem angledConvolutionConnector4_integrableOn (s : ℝ) :
    IntegrableOn (angledConvolutionConnector4 L hu huRe m) (Ioc 0 s) := by
  have hi : IntegrableOn (fun v : ℝ ↦ ∫ x : PAMTorus L, ‖angledHeatPathIntegrand4 L u m v x‖)
      (Ioc 0 s) := (angledIntegrand_integrable_Ioc L hu huRe m s).norm.integral_prod_left
  refine Integrable.mono' (f := angledConvolutionConnector4 L hu huRe m) hi
    (angledConvolutionConnector4_stronglyMeasurable L hu huRe m).aestronglyMeasurable ?_
  exact .of_forall fun v ↦ uvBoundedConvolution_norm_le (volume : Measure (PAMTorus L))
    (angledHeatPathIntegrand4 L u m v) (angledHeatPathIntegrand4_integrable L hu huRe m v)

theorem angledConvolutionPath4_eq_integral (s : ℝ) :
    angledConvolutionPath4 L hu huRe m s = ∫ t in Ioc 0 s, angledConvolutionConnector4 L hu huRe m t := by
  ext f x
  have hi := angledConvolutionConnector4_integrableOn L hu huRe m s
  rw [ContinuousLinearMap.integral_apply hi]
  change (∫ y, angledHeatPath4 L u m s y * f (x - y)) =
    ContinuousMap.evalCLM ℂ x (∫ t in Ioc 0 s, (angledConvolutionConnector4 L hu huRe m t) f)
  have hif : IntegrableOn (fun t ↦ (angledConvolutionConnector4 L hu huRe m t) f) (Ioc 0 s) :=
    (ContinuousLinearMap.apply ℂ C(PAMTorus L, ℂ) f).integrable_comp hi
  rw [← (ContinuousMap.evalCLM ℂ x).integral_comp_comm hif]
  exact angledHeatPath4_tested_fubini L hu huRe m s (fun y ↦ f (x - y))
    (f.continuous.comp (continuous_const.sub continuous_id)).measurable ‖f‖
    (fun y ↦ f.norm_coe_le_norm (x - y))

/-- The physical Green path is differentiable at every strictly positive
heat time in the operator norm. -/
theorem angledConvolutionPath4_hasDerivAt {s : ℝ} (hs : 0 < s) :
    HasDerivAt (angledConvolutionPath4 L hu huRe m) (angledConvolutionConnector4 L hu huRe m s) s := by
  have hi : IntervalIntegrable (angledConvolutionConnector4 L hu huRe m) volume 0 s :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le hs.le).2
      (angledConvolutionConnector4_integrableOn L hu huRe m s)
  have hd := intervalIntegral.integral_hasDerivAt_right hi
    (angledConvolutionConnector4_stronglyMeasurable L hu huRe m).stronglyMeasurableAtFilter
    (angledConvolutionConnector4_continuousAt L hu huRe m hs)
  apply hd.congr_of_eventuallyEq
  filter_upwards [Ioi_mem_nhds hs] with v hv
  rw [intervalIntegral.integral_of_le hv.le, angledConvolutionPath4_eq_integral]

end PAM4D
