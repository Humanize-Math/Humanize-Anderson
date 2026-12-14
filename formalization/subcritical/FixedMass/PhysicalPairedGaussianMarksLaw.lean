import FixedMass.PhysicalPairedGaussianContourLaw
import Mathlib.MeasureTheory.Measure.Prod

/-! The shared Gaussian coordinate remains independent of the two
residual fields together with all independently drawn Poisson data. -/

open Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap ENNReal FixedMass InnerProductSpace NNReal

noncomputable section
namespace FixedMass

local instance physicalPairedGaussianMarksLaw_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measurePreserving_pairedLocalCubeMollifiedRemainder_coordinate_independent_data
    {Ω Ξ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M : Measure Λ) [IsProbabilityMeasure M]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hVol : 0 < (volume : Measure UnitTorus).real B) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB
    let t := pairedLocalCubeCoordinate W V r A B hA hB
    let c := pairedLocalCubeGaussianDirection r A B hA hB
    MeasurePreserving (Prod.map (fun p ↦ (U p,t p)) (id : Λ → Λ)) ((P.prod Q).prod M)
      ((((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal)).prod M) := by
  intro U t c
  have hU : Measurable U := measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB
  have ht : Measurable t := measurable_pairedWhiteNoiseEvaluate W V _
  have hLaw := pairedLocalCubeMollifiedRemainder_coordinate_prod φ W V hε hr A B hA hB hVol
  exact (⟨hU.prodMk ht,hLaw⟩ : MeasurePreserving (fun p ↦ (U p,t p)) (P.prod Q)
    (((P.prod Q).map U).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal))).prod (MeasurePreserving.id M)

theorem pairedLocalCubeMollifiedRemainder_coordinate_prod_independent_data
    {Ω Ξ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M : Measure Λ) [IsProbabilityMeasure M]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε : ℝ} (hε : 0 < ε) {r : ℝ} (hr : 0 < r)
    (A B : Set UnitTorus) (hA : MeasurableSet A) (hB : MeasurableSet B)
    (hVol : 0 < (volume : Measure UnitTorus).real B) :
    let U := pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB
    let t := pairedLocalCubeCoordinate W V r A B hA hB
    let c := pairedLocalCubeGaussianDirection r A B hA hB
    ((P.prod Q).prod M).map (fun p : (Ω × Ξ) × Λ ↦ ((U p.1,p.2),t p.1)) =
      (((P.prod Q).map U).prod M).prod (gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal) := by
  intro U t c
  let Ψ (p : Ω × Ξ) := (U p,t p)
  let N := (P.prod Q).map U
  let G := gaussianReal 0 ((‖c‖^2)⁻¹).toNNReal
  have hU : Measurable U := measurable_pairedLocalCubeMollifiedRemainder φ W V hε r A B hA hB
  have ht : Measurable t := measurable_pairedWhiteNoiseEvaluate W V _
  have hΨ : Measurable Ψ := hU.prodMk ht
  have hLaw : (P.prod Q).map Ψ = N.prod G :=
    pairedLocalCubeMollifiedRemainder_coordinate_prod φ W V hε hr A B hA hB hVol
  letI : IsProbabilityMeasure N := isProbabilityMeasure_map hU.aemeasurable
  have h₀ := measurePreserving_prodAssoc N G M
  have h₁ := (MeasurePreserving.id N).prod (Measure.measurePreserving_swap (μ := G) (ν := M))
  have h₂ := (measurePreserving_prodAssoc N M G).symm _
  have h₃ := h₂.comp (h₁.comp h₀)
  let F (p : (Ω × Ξ) × Λ) := Prod.map Ψ id p
  have hF : Measurable F := hΨ.prodMap measurable_id
  have hFM : ((P.prod Q).prod M).map F = (N.prod G).prod M := by
    change ((P.prod Q).prod M).map (Prod.map Ψ id) = _
    rw [← Measure.map_prod_map _ _ hΨ measurable_id,hLaw,Measure.map_id]
  change ((P.prod Q).prod M).map (fun p ↦ ((U p.1,p.2),t p.1)) = (N.prod M).prod G
  have hEq : (fun p : (Ω × Ξ) × Λ ↦ ((U p.1,p.2),t p.1)) =
      (((MeasurableEquiv.prodAssoc : ((C(UnitTorus, ℂ) × C(UnitTorus, ℂ)) × Λ) × ℝ ≃ᵐ
        (C(UnitTorus, ℂ) × C(UnitTorus, ℂ)) × Λ × ℝ).symm) ∘
        Prod.map id Prod.swap ∘
        (MeasurableEquiv.prodAssoc : ((C(UnitTorus, ℂ) × C(UnitTorus, ℂ)) × ℝ) × Λ ≃ᵐ
          (C(UnitTorus, ℂ) × C(UnitTorus, ℂ)) × ℝ × Λ)) ∘ F := rfl
  rw [hEq,← Measure.map_map h₃.measurable hF,hFM,h₃.map_eq]

end FixedMass
