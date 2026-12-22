import Critical.ContactStationaryAnchor
import Critical.ContactMeanPrice

/-! The three spatial integrals on relative variables corresponding
to the mean, the covariance and the connected fourth moment. -/
noncomputable section
namespace Critical.Trajectory.FirstContact.Contact
open PAM4D FixedMass MeasureTheory Modes Readout Stay Stay.Source.EndpointKernel
open scoped FixedMass InnerProductSpace
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 370000

variable {Ω : Type*} [MeasurableSpace Ω] {δ : ℝ} (y : Contact Ω δ)
  (Q : ProbabilityMeasure Ω) (b : Source Q y.d y.S)
  {c : ℝ} (hc : c ≤ 1/4) (h : Covariant Q y.unsmoothed)

theorem density_regular : Regular endpointVolume Q (y.density Q b hc) := by
  let F := y.density Q b hc
  obtain ⟨U,hu,hb⟩ := y.density_bound Q b hc
  have hm := y.measured_density Q b hc
  have hi (ω : Ω) : Integrable (F ω) endpointVolume :=
    (integrable_const U).mono' (hm.comp (measurable_const.prodMk measurable_id)).aestronglyMeasurable
      (.of_forall (hb ω))
  apply Regular.of_fourth hm hi
  have hf : Measurable (mass endpointVolume F) :=
    hm.norm.stronglyMeasurable.integral_prod_right'.measurable
  refine (integrable_const (U^4)).mono' (hf.pow_const 4).aestronglyMeasurable
    (.of_forall fun ω => ?_)
  rw [Real.norm_of_nonneg (by positivity : 0 ≤ (mass endpointVolume F ω)^4)]
  apply pow_le_pow_left₀ (integral_nonneg (fun _ => norm_nonneg _))
  exact (integral_mono (hi ω).norm (integrable_const U) (hb ω)).trans_eq (by simp [endpointVolume])

def originMean :=
  ∫ x : UnitTorus, Source.meanWeight y.S x *
    ‖y.kernelAverage Q (by norm_num : (0:ℝ) ≤ 1/4) (0,x)‖

def originDensity (ω : Ω) (p : Edge) := y.rawKernel hc ω p - y.kernelAverage Q hc p

theorem origin_eq : y.density Q b hc = y.originDensity Q hc :=
  funext fun ω => funext (y.density_eq Q b hc ω)

include h

theorem origin_mean_eq : Source.meanPrice (y.expected Q b) y.S = y.originMean Q := by
  let V := y.expected Q b
  let f (p : Edge) := Source.meanWeight y.S (p.2-p.1)*‖V p‖
  have hf : Continuous f :=
    ((Source.continuous_meanWeight _).comp (continuous_snd.sub continuous_fst)).mul
      (y.expected_continuous Q b).norm
  have hi : Integrable f endpointVolume :=
    hf.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  let hc : (0:ℝ) ≤ 1/4 := by norm_num
  have he (z : UnitTorus) (p : Edge) : V (move z p) = V p := by
    unfold V
    rw [y.expected_is_average Q b]
    exact (y.raw_stationary Q hc h).mean z p
  have ht (z : UnitTorus) (p : Edge) : f (move z p) = f p := by
    unfold f
    rw [he]
    simp only [move,add_sub_add_left_eq_sub]
  exact (anchor_one hi ht).trans (by simp only [f,V,sub_zero,y.expected_is_average Q b,originMean])

theorem origin_pair_eq :
    (∫ p, ‖cov Q (y.density Q b hc) p‖ ∂endpointVolume.prod endpointVolume) =
      pairPrice Q (y.originDensity Q hc) := by
  rw [(y.density_stationary Q b hc h).pair (y.density_regular Q b hc),y.origin_eq Q b hc]

theorem origin_fourth_eq :
    (∫ p, ‖truncated Q (y.density Q b hc) p‖
      ∂(endpointVolume.prod endpointVolume).prod (endpointVolume.prod endpointVolume)) =
      connectedPrice Q (y.originDensity Q hc) := by
  rw [(y.density_stationary Q b hc h).fourth (y.density_regular Q b hc),y.origin_eq Q b hc]

end Critical.Trajectory.FirstContact.Contact
