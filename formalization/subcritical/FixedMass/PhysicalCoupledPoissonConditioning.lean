import FixedMass.PhysicalPairedGaussianMarksLaw
import FixedMass.PhysicalCoupledRawPoissonMarks
import FixedMass.PoissonPairConditioning

/-! Average a comparison on fixed centres and residual fields in the
literal paired Gaussian and Poisson resampling experiment. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap ENNReal FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonConditioning_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1700000 in
theorem norm_integral_paired_raw_schedule_le_of_conditional
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hVol : 0 < (volume : Measure UnitTorus).real B)
    {N : ℕ} (rate : Fin N → ℝ≥0)
    (F : ((C(UnitTorus, ℂ) × C(UnitTorus, ℂ)) × ℝ) ×
      ((Fin N → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin N → UnitTorusCandidate)) → ℂ)
    (G : ((C(UnitTorus, ℂ) × C(UnitTorus, ℂ)) × ℝ) ×
      ((Fin N → CandidateConfiguration (UnitTorus × (ℝ × ℝ))) × (Fin N → UnitTorusCandidate)) → ℝ) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB
    let t := pairedLocalCubeCoordinate W V r A B hA hB
    let d := pairedLocalCubeGaussianDirection r A B hA hB
    let P₀ := (P.prod Q).map U
    let P₁ := gaussianReal 0 ((‖d‖^2)⁻¹).toNNReal
    let ν₀ := ActivationDecisionTree.uniformMark.prod ActivationDecisionTree.uniformMark
    let ν₁ := ActivationDecisionTree.uniformMark
    let M₀ := Measure.pi fun i ↦ poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
    let M₁ := Measure.pi fun i ↦ poissonCandidates unitTorusMarkedCentreLaw (rate i)
    let M := M₀.prod M₁
    Integrable F ((P₀.prod P₁).prod M) →
    Integrable G ((P₀.prod P₁).prod M) →
    (∀ (k₀ k₁ : Fin N → ℕ),
      (∏ i, poissonPMF (rate i) (k₀ i)) * (∏ i, poissonPMF (rate i) (k₁ i)) ≠ 0 →
      ∀ᵐ p ∂P₀.prod ((centreArrayLaw k₀).prod (centreArrayLaw k₁)),
        ‖∫ u, F (joinCountedSchedules k₀ k₁ (p,u))
          ∂P₁.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))‖ ≤
        ∫ u, G (joinCountedSchedules k₀ k₁ (p,u))
          ∂P₁.prod ((markArrayLaw ν₀ k₀).prod (markArrayLaw ν₁ k₁))) →
    ‖∫ p, F ((U p.1,t p.1),p.2) ∂(P.prod Q).prod M‖ ≤
      ∫ p, G ((U p.1,t p.1),p.2) ∂(P.prod Q).prod M := by
  intro U t d P₀ P₁ ν₀ ν₁ M₀ M₁ M hF hG hC
  let R₀ (i : Fin N) := poissonCandidates unitTorusDoubleMarkedCentreLaw (rate i)
  let R₁ (i : Fin N) := poissonCandidates unitTorusMarkedCentreLaw (rate i)
  letI : ∀ i, IsProbabilityMeasure (R₀ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : ∀ i, IsProbabilityMeasure (R₁ i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  letI : IsProbabilityMeasure M₀ := Measure.pi.instIsProbabilityMeasure R₀
  letI : IsProbabilityMeasure M₁ := Measure.pi.instIsProbabilityMeasure R₁
  letI : IsProbabilityMeasure M := inferInstanceAs (IsProbabilityMeasure (M₀.prod M₁))
  letI : IsProbabilityMeasure P₀ := isProbabilityMeasure_map
    (measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB).aemeasurable
  letI : IsProbabilityMeasure P₁ := inferInstanceAs
    (IsProbabilityMeasure (gaussianReal 0 ((‖d‖^2)⁻¹).toNNReal))
  letI : IsProbabilityMeasure ν₀ := inferInstanceAs (IsProbabilityMeasure
    (ActivationDecisionTree.uniformMark.prod ActivationDecisionTree.uniformMark))
  letI : IsProbabilityMeasure ν₁ := inferInstanceAs (IsProbabilityMeasure ActivationDecisionTree.uniformMark)
  have hD := measurePreserving_pairedLocalCubeMollifiedRemainder_coordinate_independent_data
    M φ W V hε hr A B hA hB hVol
  have hQ := norm_integral_le_of_two_poissonSchedules_fixed_centres P₀ P₁ ν₀ ν₁ rate rate F G hF hG hC
  have hEqF := integral_map hD.measurable.aemeasurable (hD.map_eq.symm ▸ hF).aestronglyMeasurable
  have hEqG := integral_map hD.measurable.aemeasurable (hD.map_eq.symm ▸ hG).aestronglyMeasurable
  rw [hD.map_eq] at hEqF hEqG
  exact hEqF ▸ hEqG ▸ hQ

end
end FixedMass
