import FixedMass.PhysicalPairedGaussianContourLaw
import FixedMass.PhysicalLocalizedActivationScore

/-! The two residual fields match outside the resampling region after
passing to their joint law, and the same holds for every Gaussian coordinate
in the actual clipped screening sections. -/

open Filter Function MeasureTheory PAM4D Set
open scoped BigOperators ContinuousMap FixedMass NNReal

namespace FixedMass
noncomputable section

local instance physicalCoupledResidualExterior_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem measurableSet_mollifiedFields_agree_on (S : Set UnitTorus) :
    MeasurableSet {p : C(UnitTorus, ℂ) × C(UnitTorus, ℂ) | ∀ x ∈ S, p.1 x = p.2 x} := by
  have hClosed : IsClosed (⋂ x : S, {p : C(UnitTorus, ℂ) × C(UnitTorus, ℂ) | p.1 x = p.2 x}) :=
    isClosed_iInter fun x ↦ isClosed_eq ((ContinuousMap.evalCLM ℂ x.1).continuous.comp continuous_fst)
      ((ContinuousMap.evalCLM ℂ x.1).continuous.comp continuous_snd)
  convert hClosed.measurableSet using 1
  ext p
  simp

theorem ae_pairedLocalCubeMollifiedRemainderLaw_eq_exterior
    {Ω Ξ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) (r : ℝ) (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (z : UnitTorus) (R : ℝ) (hAin : A ⊆ Metric.closedBall z R) :
    ∀ᵐ p ∂(P.prod Q).map (pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB),
      ∀ x : UnitTorus, R+ε*φ.radius < dist x z → p.1 x = p.2 x := by
  apply (ae_map_iff (measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB).aemeasurable
    (measurableSet_mollifiedFields_agree_on {x | R+ε*φ.radius < dist x z})).mpr
  exact ae_pairedLocalCubeMollifiedRemainder_eq_exterior φ W V hε r A B hA hB z R hAin

theorem localizedGaussianScreeningInitial_value_eq_of_noise_eq
    {B : ℝ} (hB : 0 ≤ B) (strength ε counterterm : ℝ)
    (ξ η d : C(UnitTorus, ℂ)) (t : ℝ) (x : UnitTorus) (h : ξ x = η x) :
    (localizedGaussianScreeningInitial hB strength ε counterterm ξ d).value (t,x) =
      (localizedGaussianScreeningInitial hB strength ε counterterm η d).value (t,x) := by
  simp [localizedGaussianScreeningInitial,clampedScreeningInitial,ScreeningPotentialSection.initial,clampedPotential,h]

end
end FixedMass
