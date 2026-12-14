import FixedMass.PhysicalRareScreenedTestSum
import FixedMass.PhysicalNonlinearPrefixTails

/-! A mixed tensor applied to the retained stage has the same mean
on the full candidate product and its physical prefix marginal. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2700000 in
theorem integral_physicalMixedHeatTensor_of_screening_prefix
    {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω} [IsProbabilityMeasure P]
    {n ℓ : ℕ} (h : ℓ ≤ n) {m ρ δ : ℝ} (hm : 0 < m) (hρ : 0 < ρ) (hδ : 0 < δ)
    (U : ScreeningPotentialSection Ω) (q : Fin n → ScreeningRadius) (L : ℝ)
    (a : I → ℝ) (f k : I → C(UnitTorus, ℝ)) (s t : I → ℝ)
    (hs : ∀ i, 0 ≤ s i) (ht : ∀ i, 0 ≤ t i) :
    let V := physicalScreeningOnSchedulePrefix m hm U q h
    let V' := physicalScreeningOnProduct m hm U (q ∘ Fin.castLE h)
    let μ := physicalScreeningProductLaw P L q
    let ν := physicalScreeningProductLaw P L (q ∘ Fin.castLE h)
    let K := cutoffGreen m (ρ^2) hm (pow_pos hρ 2)
    let T := physicalMixedHeatTensorFunctional a f k s t hs ht
    (∀ᵐ p ∂ν, physicalScreeningGapAt m hm hρ δ (V'.operator p)) →
    (∫ p,T (effectivePotential K (V.operator p)) ∂μ) =
      ∫ p,T (effectivePotential K (V'.operator p)) ∂ν := by
  intro V V' μ ν K T hGap
  letI : IsProbabilityMeasure ν := physicalScreeningProductLaw_isProbabilityMeasure P L (q ∘ Fin.castLE h)
  let X p := T (effectivePotential K (V'.operator p))
  have hI : Integrable X ν := integrable_physicalMixedHeatTensorFunctional_effectivePotential_of_gap
    hm hρ hδ V' hGap a f k s t hs ht
  have hView := measurePreserving_screeningPrefixView P L h q
  have hEq (p : Ω × (Fin n → UnitTorusCandidate)) :
      T (effectivePotential K (V.operator p)) = X (screeningPrefixView h p) :=
    congrArg (T ∘ effectivePotential K) (physicalScreeningOnSchedulePrefix_operator m hm U q h p)
  calc
    _ = ∫ p,X (screeningPrefixView h p) ∂μ := integral_congr_ae (.of_forall hEq)
    _ = _ := by
      have hXmap : AEStronglyMeasurable X (Measure.map (screeningPrefixView h) μ) := by
        rw [hView.map_eq]
        exact hI.aestronglyMeasurable
      have hmapped := integral_map (μ := μ) hView.measurable.aemeasurable hXmap
      rw [hView.map_eq] at hmapped
      exact hmapped.symm

end FixedMass

