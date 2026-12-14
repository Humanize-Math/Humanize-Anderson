import FixedMass.PhysicalKernelSmoothing
import FixedMass.NonlinearUnboundedSpatialMoments
import FixedMass.TorusSpatialReflection
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Positive heat resmoothing preserves uniform pointwise moments.
This avoids singular residual test amplitudes at the last scales. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

theorem physicalHeatSmoothedKernel_congr_time {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (h : s = t) (V : UnitTorusOperator) (x y : UnitTorus) :
    physicalHeatSmoothedKernel hs V (x,y) = physicalHeatSmoothedKernel ht V (x,y) := by
  subst t
  rfl

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalHeatProbeMeasure (s : ℝ) (x : UnitTorus) : Measure UnitTorus :=
  volume.withDensity fun y ↦ ENNReal.ofReal (compactTorusHeat4 1 s (x-y))

private theorem measurable_physicalHeatProbeDensity (s : ℝ) (x : UnitTorus) :
    Measurable (fun y ↦ ENNReal.ofReal (compactTorusHeat4 1 s (x-y))) :=
  ((compactTorusHeat4_measurable 1 s).comp (measurable_const.sub measurable_id)).ennreal_ofReal

theorem physicalHeatProbeMeasure_isProbability {s : ℝ} (hs : 0 < s) (x : UnitTorus) :
    IsProbabilityMeasure (physicalHeatProbeMeasure s x) := by
  let ν : Measure UnitTorus := volume
  haveI : ν.IsNegInvariant := ⟨measurePreserving_unitTorus_neg.map_eq⟩
  let H (y : UnitTorus) := compactTorusHeat4 1 s (x-y)
  have hc : Continuous H := (uvCompactTorusHeat4_continuous hs).comp (continuous_const.sub continuous_id)
  have hI : Integrable H ν := hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have h₀ (y : UnitTorus) : 0 ≤ H y := periodHeat4Real_nonneg _ _ _
  refine ⟨?_⟩
  change (ν.withDensity (fun y ↦ ENNReal.ofReal (H y))) univ = 1
  rw [withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal hI (ae_of_all _ h₀)]
  change ENNReal.ofReal (∫ y : UnitTorus, compactTorusHeat4 1 s (x-y) ∂ν) = 1
  rw [integral_sub_left_eq_self (compactTorusHeat4 1 s) ν x,compactTorusHeat4_mass 1 hs,ENNReal.ofReal_one]

set_option maxHeartbeats 1300000 in
theorem physicalHeatSmoothedKernel_integral_probeMeasure {s t : ℝ} (hs : 0 < s) (ht : 0 < t)
    (V : UnitTorusOperator) (x y : UnitTorus) :
    physicalHeatSmoothedKernel (add_pos hs ht) V (x,y) =
      ∫ p, physicalHeatSmoothedKernel ht V p ∂(physicalHeatProbeMeasure s x).prod (physicalHeatProbeMeasure s y) := by
  let H (p : UnitTorus × UnitTorus) := physicalHeatSmoothedKernel ht V p
  let μx := physicalHeatProbeMeasure s x
  let μy := physicalHeatProbeMeasure s y
  letI : IsProbabilityMeasure μx := physicalHeatProbeMeasure_isProbability hs x
  letI : IsProbabilityMeasure μy := physicalHeatProbeMeasure_isProbability hs y
  have hI : Integrable H (μx.prod μy) :=
    (continuous_physicalHeatSmoothedKernel ht V).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hReal (a b : UnitTorus) : 0 ≤ compactTorusHeat4 1 s (a-b) := periodHeat4Real_nonneg _ _ _
  have hMeasure (z : UnitTorus) (F : UnitTorus → ℂ) :
      (∫ a, F a ∂physicalHeatProbeMeasure s z) = ∫ a, (compactTorusHeat4 1 s (z-a) : ℂ)*F a := by
    unfold physicalHeatProbeMeasure
    rw [integral_withDensity_eq_integral_toReal_smul (measurable_physicalHeatProbeDensity s z)
      (ae_of_all _ fun _ ↦ ENNReal.ofReal_lt_top) F]
    simp only [ENNReal.toReal_ofReal (hReal z _),Complex.real_smul]
  change physicalHeatSmoothedKernel (add_pos hs ht) V (x,y) = ∫ p, H p ∂μx.prod μy
  rw [physicalHeatSmoothedKernel_integral_endpoints hs ht,integral_prod H hI]
  change _ = ∫ a, (∫ b, H (a,b) ∂physicalHeatProbeMeasure s y) ∂physicalHeatProbeMeasure s x
  rw [hMeasure]
  apply integral_congr_ae
  refine ae_of_all _ fun a ↦ ?_
  change (∫ b, torusHeatKernel 1 s (x,a)*torusHeatKernel 1 s (y,b)*H (a,b)) =
    (compactTorusHeat4 1 s (x-a) : ℂ) • (∫ b, H (a,b) ∂physicalHeatProbeMeasure s y)
  rw [hMeasure y (fun b ↦ H (a,b)),← integral_smul]
  apply integral_congr_ae
  exact ae_of_all _ fun b ↦ by
    simp only [H,torusHeatKernel,smul_eq_mul,mul_assoc]

set_option maxHeartbeats 1300000 in
theorem integral_abs_physicalHeatSmoothedKernel_re_resmooth_pow_le
    {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {s t : ℝ} (hs : 0 ≤ s) (ht : 0 < t) (V : Ω → UnitTorusOperator)
    (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (c : ℝ) (x y : UnitTorus)
    {B : ℝ} (hB : 0 ≤ B) {p : ℕ} (hp : 0 < p)
    (hMom : ∀ x y, Integrable (fun ω ↦ |c*(physicalHeatSmoothedKernel ht (V ω) (x,y)).re|^p) μ ∧
      (∫ ω, |c*(physicalHeatSmoothedKernel ht (V ω) (x,y)).re|^p ∂μ) ≤ B^p) :
    Integrable (fun ω ↦ |c*(physicalHeatSmoothedKernel (add_pos_of_nonneg_of_pos hs ht) (V ω) (x,y)).re|^p) μ ∧
      (∫ ω, |c*(physicalHeatSmoothedKernel (add_pos_of_nonneg_of_pos hs ht) (V ω) (x,y)).re|^p ∂μ) ≤ B^p := by
  by_cases h : s = 0
  · subst s
    simpa only [zero_add] using hMom x y
  have hS : 0 < s := lt_of_le_of_ne hs (Ne.symm h)
  let μx := physicalHeatProbeMeasure s x
  let μy := physicalHeatProbeMeasure s y
  letI : IsProbabilityMeasure μx := physicalHeatProbeMeasure_isProbability hS x
  letI : IsProbabilityMeasure μy := physicalHeatProbeMeasure_isProbability hS y
  let ν := μx.prod μy
  let A (ω : Ω) (q : UnitTorus × UnitTorus) : ℝ := c*(physicalHeatSmoothedKernel ht (V ω) q).re
  have hA : Measurable (uncurry A) := by
    have hK := measurable_physicalHeatKernelField ht V hV
    exact (Complex.continuous_re.measurable.comp
      (hK.comp (show Measurable (Prod.swap : Ω × (UnitTorus × UnitTorus) → _ ) from measurable_swap))).const_mul _
  have hMom' (q : UnitTorus × UnitTorus) : Integrable (fun ω ↦ |A ω q|^p) μ ∧
      (∫ ω, |A ω q|^p ∂μ) ≤ B^p := hMom q.1 q.2
  obtain ⟨hI,hLe⟩ := integral_abs_nonlinearWeightedSpatialAverage_pow_le_of_uniform_moments μ ν A hA hB hp hMom'
  have hEq (ω : Ω) : c*(physicalHeatSmoothedKernel (add_pos_of_nonneg_of_pos hs ht) (V ω) (x,y)).re =
      ∫ q, A ω q ∂ν := by
    rw [physicalHeatSmoothedKernel_integral_probeMeasure hS ht (V ω) x y]
    have hC : Integrable (physicalHeatSmoothedKernel ht (V ω)) ν :=
      (continuous_physicalHeatSmoothedKernel ht (V ω)).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
    change c*Complex.reCLM (∫ q, physicalHeatSmoothedKernel ht (V ω) q ∂ν) = _
    rw [← Complex.reCLM.integral_comp_comm hC,← integral_const_mul]
    rfl
  simp_rw [hEq]
  exact ⟨hI,by simpa only [measureReal_univ_eq_one,one_mul] using hLe⟩

end FixedMass
