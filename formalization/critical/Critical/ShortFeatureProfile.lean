import Critical.ShortFeatureLegs
import Critical.ShortFeatureVector

/-! Each external leg of the leading cubic kernel now evaluates to
an actual heat profile. The two endpoints may coincide. -/
noncomputable section
namespace Critical.ShortTest.HeatVectors
open PAM4D FixedMass MeasureTheory Modes Readout RealAxis Filter
open scoped FixedMass InnerProductSpace ComplexConjugate
local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩
local instance : IsProbabilityMeasure (volume : Measure UnitTorus) :=
  ⟨by rw [torusVolume4]; norm_num⟩
attribute [local instance] Critical.fourier_separable
set_option maxHeartbeats 410000

variable {w : ℝ} (hw : 0 < w) (h₁ : w ≤ 1) (z : Record.Box)


theorem edge_profile (p : Ends) :
    (∫ e, (⟪preProfile hw h₁ z,edgeTest hw z (preProfile hw h₁ z) e⟫_ℂ).re
      ∂(heatPair hw).atPair p) = profile w z p.1 * profile w z p.2 := by
  let f := preProfile hw h₁ z
  let g (x : UnitTorus) := ⟪probe hw z x,f⟫_ℂ
  let ν := physicalHeatProbeMeasure (smoothingTime w)
  letI : IsProbabilityMeasure (ν p.1) := physicalHeatProbeMeasure_isProbability (smoothing_pos hw) _
  letI : IsProbabilityMeasure (ν p.2) := physicalHeatProbeMeasure_isProbability (smoothing_pos hw) _
  have he (e : Ends) : ⟪f,edgeTest hw z f e⟫_ℂ = conj (g e.1)*g e.2 := by
    rw [edgeTest,inner_smul_right]
    unfold g
    rw [inner_conj_symm,mul_comm]
  have hi : Integrable (fun e => ⟪f,edgeTest hw z f e⟫_ℂ) ((ν p.1).prod (ν p.2)) :=
    (continuous_const.inner (edgeTest_continuous hw z f)).integrable_of_hasCompactSupport
      (HasCompactSupport.of_compactSpace _)
  have h : (∫ e, ⟪f,edgeTest hw z f e⟫_ℂ ∂(ν p.1).prod (ν p.2)) =
      (profile w z p.1:ℂ)*(profile w z p.2:ℂ) := by
    simp_rw [he]
    rw [integral_prod_mul (fun x => conj (g x)) g,integral_conj]
    unfold g f ν
    rw [leg_profile,leg_profile,Complex.conj_ofReal]
  exact (integral_re hi).trans ((congrArg Complex.re h).trans (by simp))

end Critical.ShortTest.HeatVectors
