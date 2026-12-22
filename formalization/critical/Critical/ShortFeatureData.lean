import Critical.ShortFeatureDensity
import Critical.ShortFeatureProfile
import Critical.ContactReality

/-! A literal realization of the linear and quadratic observations on
the product of the two physical endpoints. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
local instance : TopologicalSpace.SeparableSpace UnitTorusL2 := separableSpace_unitTorusL2
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)

variable {Ω : Type*} [MeasurableSpace Ω] (μ : Measure Ω) [IsProbabilityMeasure μ]
    (d : Random Ω) (hd : ∃ C : ℝ, 0 ≤ C ∧ ∀ ω, ‖d.V ω‖ ≤ C)


theorem edgeTest_bounded (f : UnitTorusL2) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ p, ‖edgeTest hw z f p‖ ≤ B := by
  obtain ⟨C,h⟩ := isCompact_univ.exists_bound_of_continuousOn
    (edgeTest_continuous hw z f).continuousOn
  exact ⟨max C 0,le_max_right _ _,fun p => (h p (Set.mem_univ _)).trans (le_max_left _ _)⟩

include hd in
private theorem field_product (f : UnitTorusL2) :
    Integrable (Function.uncurry (fun ω p => field hw (d.V ω) p • edgeTest hw z f p))
      (μ.prod endpointLaw) := by
  obtain ⟨B,hB,hb⟩ := edgeTest_bounded hw z f
  obtain ⟨C,hC,hc⟩ := field_bound hw d hd
  refine (integrable_const (C*B)).mono' ((field_meas hw d).smul
    ((edgeTest_continuous hw z f).measurable.comp measurable_snd)).aestronglyMeasurable ?_
  exact .of_forall fun p => (norm_smul_le _ _).trans
    (mul_le_mul (hc p.1 p.2) (hb p.2) (norm_nonneg _) hC)

include hd in
theorem field_mean_action (f : UnitTorusL2) (hr : ∀ ω, Seed.PreservesReal (d.V ω)) :
    (∫ ω, quarter w z (d.V ω (quarter w z f)) ∂μ) =
      ∫ p, averageField hw μ d p • edgeTest hw z f p ∂endpointLaw := by
  have he (ω) := field_action hw z (d.V ω) f
    (fun p => physicalHeatSmoothedKernel_real_of_conjugation (smoothing_pos hw) _ (hr ω) p.1 p.2)
  simp_rw [← he]
  rw [integral_integral_swap (field_product hw z μ d hd f)]
  simp only [averageField,integral_smul_const]

def actualFeatures (hr : ∀ ω, Seed.PreservesReal (d.V ω)) (H : UnitTorusOperator)
    (f : UnitTorusL2) :
    Features (d.smoothed (quarter w z) H f) (physicalDensity hw μ d hd) where
  T := edgeTest hw z f
  measurable := (edgeTest_continuous hw z f).measurable
  M := (edgeTest_bounded hw z f).choose
  nonneg := (edgeTest_bounded hw z f).choose_spec.1
  bound := (edgeTest_bounded hw z f).choose_spec.2
  fluct ω := by
    have hi : Integrable (fun p => field hw (d.V ω) p • edgeTest hw z f p) endpointLaw :=
      ((field_continuous hw _).smul (edgeTest_continuous hw z f)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    have hj : Integrable (fun p => averageField hw μ d p • edgeTest hw z f p) endpointLaw := by
      have hh := (field_product hw z μ d hd f).integral_prod_right
      simpa only [Function.uncurry_apply_pair,integral_smul_const,averageField] using hh
    simp only [Random.fluct,Random.mean,Random.smoothed_V,ContinuousLinearMap.mul_apply]
    change quarter w z (d.V ω (quarter w z f)) - (∫ x, quarter w z (d.V x (quarter w z f)) ∂μ) =
      ∫ p, centeredField hw μ d ω p • edgeTest hw z f p ∂endpointLaw
    rw [field_mean_action hw z μ d hd f hr,← field_action hw z (d.V ω) f
      (fun p => physicalHeatSmoothedKernel_real_of_conjugation (smoothing_pos hw) _ (hr ω) p.1 p.2),
      ← integral_sub hi hj]
    simp only [centeredField,sub_smul]

end Critical.ShortTest.HeatVectors
