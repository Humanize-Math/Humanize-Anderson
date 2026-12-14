import FixedMass.PhysicalMarkedMixedValidSource

/-! Combining the physical arity bounds with the normalized ordinary
and marked shape bounds in the mixed defect source. -/

open Function MeasureTheory PAM4D
open scoped FixedMass ENNReal

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem physicalMarkedMixedRemainderBudget_le_of_profiles
    {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) {t r : ℝ}
    (ht : 0 < t) (hr : 0 < r) (V J : Ω → UnitTorusOperator)
    {M₂ M₃ Q₁ Q₂ Y Z J₀ : ℝ}
    (hM₂ : 0 ≤ M₂) (hM₃ : 0 ≤ M₃) (hQ₁ : 0 ≤ Q₁) (hQ₂ : 0 ≤ Q₂)
    (hY : 0 ≤ Y) (hZ : 0 ≤ Z) (hJ₀ : 0 ≤ J₀)
    (hM₂' : physicalMarkedArityProfile P ht V J r 8 2 ≤ ENNReal.ofReal M₂)
    (hM₃' : physicalMarkedArityProfile P ht V J r 8 3 ≤ ENNReal.ofReal M₃)
    (hQ₁' : physicalArityProfile P ht V r 8 1 ≤ ENNReal.ofReal Q₁)
    (hQ₂' : physicalArityProfile P ht V r 8 2 ≤ ENNReal.ofReal Q₂)
    (hY' : scaledCumulantNorm 0 r (removeCumulantDiagonal t
      (physicalRelativeCumulant P ht (fun _ : Fin 1 => J) physicalMeanEndpointOrder)) ≤ Y)
    (hZ' : ordinaryCumulantNorm 2 r (removeCumulantDiagonal t
      (physicalRelativeCumulant P ht (fun _ : Fin 2 => V) coarseCovarianceOrder)) ≤ Z)
    (hJ' : ‖∫ ω,kernelPair (J ω) (torusOperatorMode 1 (0:Grid 4)) (torusOperatorMode 1 (0:Grid 4)) ∂P‖ ≤ J₀) :
    physicalMarkedMixedRemainderBudget P ht (r := r) V J ≤
      ENNReal.ofReal (M₃+Q₁*M₂+Q₂*Y+J₀*Z) := by
  have h₀ : 0 ≤ M₃+Q₁*M₂ := by positivity
  have h₁ : 0 ≤ M₃+Q₁*M₂+Q₂*Y := by positivity
  rw [ENNReal.ofReal_add h₁ (mul_nonneg hJ₀ hZ),ENNReal.ofReal_add h₀ (mul_nonneg hQ₂ hY),
    ENNReal.ofReal_add hM₃ (mul_nonneg hQ₁ hM₂),ENNReal.ofReal_mul hJ₀,ENNReal.ofReal_mul hQ₂,
    ENNReal.ofReal_mul hQ₁]
  exact add_le_add (add_le_add (add_le_add hM₃' (mul_le_mul' hQ₁' hM₂'))
    (mul_le_mul' hQ₂' (ENNReal.ofReal_le_ofReal hY')))
    (mul_le_mul' (ENNReal.ofReal_le_ofReal hJ') (ENNReal.ofReal_le_ofReal hZ'))

end FixedMass
