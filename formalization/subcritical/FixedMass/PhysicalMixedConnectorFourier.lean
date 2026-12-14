import FixedMass.PhysicalMixedConnectorMean
import FixedMass.PhysicalMeanCovariance

/-! Identification of the mixed Fourier covariance in the marked mean
equation with its spatial contraction on anchored endpoints. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem heatConnectorWeight_zero (m τ : ℝ) :
    heatConnectorWeight m τ 0 = 2*τ*Real.exp (-(τ*m)) := by
  simp only [heatConnectorWeight,massiveFrequency,freeHeatSymbol,periodicFrequency,squareSum,
    gridPoint,Pi.zero_apply,Int.cast_zero,mul_zero,zero_mul,zero_div,zero_pow (by decide : (2 : ℕ) ≠ 0),
    Finset.sum_const_zero,add_zero,neg_mul]

set_option maxHeartbeats 850000 in
theorem physicalMixedConnector_fourier_eq_anchored {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {m r₀ α M : ℝ}
    (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2) (s : ℝ) (hM : 1 ≤ M)
    (A B : Ω → UnitTorusOperator)
    (hA : ∀ f, Measurable (fun ω ↦ A ω f)) (hB : ∀ f, Measurable (fun ω ↦ B ω f))
    (hAb : ∀ ω, ‖A ω‖ ≤ M) (hBb : ∀ ω, ‖B ω‖ ≤ M) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let K := physicalResidualConnector m α τ
    let Z : Fin 2 → Ω → UnitTorusOperator := ![A,B]
    let e := torusOperatorFourierBasis 1
    let X (k : Grid 4) (ω : Ω) := kernelPair (A ω) (e 0) (e k)
    let Y (k : Grid 4) (ω : Ω) := kernelPair (B ω) (e k) (e 0)
    let C (k : Grid 4) := (∫ ω,X k ω*Y k ω ∂P)-(∫ ω,X k ω ∂P)*(∫ ω,Y k ω ∂P)
    (∀ k ≠ 0, (∫ ω,X k ω ∂P) = 0 ∨ (∫ ω,Y k ω ∂P) = 0) →
    (∀ a x, physicalHeatCumulant P ht Z ((a+·) ∘ x) = physicalHeatCumulant P ht Z x) →
    (∀ a (z : UnitTorus × UnitTorus),
      (∫ ω,physicalHeatSmoothedKernel ht (A ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (A ω) z ∂P) →
    (∀ a (z : UnitTorus × UnitTorus),
      (∫ ω,physicalHeatSmoothedKernel ht (B ω) (a+z.1,a+z.2) ∂P) =
        ∫ ω,physicalHeatSmoothedKernel ht (B ω) z ∂P) →
    (∫ k,C k ∂heatConnectorMeasure m τ) =
      ∫ z,K (z 0-z 1)*physicalRelativeCumulant P ht Z coarseCovarianceOrder z := by
  intro τ ht K Z e X Y C hOff hSta hAS hBS
  have hFourier := mean_cutoffHeat_eq_product_add_covariance (m := m) (s := s)
    P hr hM A B hA hB hAb hBb hOff
  have hSpatial := physicalJoinedOperator_expected_constantMode_eq_mixedCovariance (m := m)
    P hr hα hα' s (zero_le_one.trans hM) A B hA hB hAb hBb hSta hAS hBS
  let a := ∫ ω,X 0 ω ∂P
  let b := ∫ ω,Y 0 ω ∂P
  have hh : (heatConnectorWeight m τ 0 : ℂ)*(a*b)+(∫ k,C k ∂heatConnectorMeasure m τ) =
      ((2*τ*Real.exp (-(τ*m)) : ℝ) : ℂ)*(a*b) +
        ∫ z,K (z 0-z 1)*physicalRelativeCumulant P ht Z coarseCovarianceOrder z :=
    hFourier.symm.trans hSpatial
  rw [heatConnectorWeight_zero] at hh
  exact add_left_cancel hh

end FixedMass
