import FixedMass.PhysicalThirdTreeAtRadii
import FixedMass.PhysicalCumulantAnchoredNorm

/-! The leading free tree and the true third arity control the crude
third-defect norm, before its refined clock estimate is used. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalThirdDefectCrudeNormUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalThirdDefect_crudeNorm_le {α : ℝ} (hα : 0 < α) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
      (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hVb : ∀ ω, ‖V ω‖ ≤ M),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let F := physicalRelativeCumulant P ht (fun _ : Fin 3 ↦ V) taggedThirdCompleteEndpointOrder4.symm
      let b := physicalArityFullMass P ht V 2
      let T := physicalThirdTreeAtHeat (α*r^2) (r^2)
      (∀ a x, physicalHeatCumulant P ht (fun _ : Fin 3 ↦ V) ((a+·) ∘ x) =
        physicalHeatCumulant P ht (fun _ : Fin 3 ↦ V) x) →
      ∀ K : ℝ, 0 ≤ K → physicalArityProfile P ht V r 8 3 ≤ ENNReal.ofReal K →
      ordinaryCumulantNorm 3 r (fun z ↦ F z-(b^2)*T z) ≤ K+C*‖b‖^2 := by
  obtain ⟨C,hC,hTree⟩ := exists_physicalThirdTree_atRadii_norm_le hα
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ r M hr hM V hV hVb ht F b T hSta K hK₀ hK
  let e := taggedThirdCompleteEndpointOrder4.symm
  have hW := integrable_weighted_physicalRelativeCumulant_of_operator_bound P ht hr hM
    (fun _ : Fin 3 ↦ V) (fun _ ↦ hV) (fun _ ↦ hVb) e
  have hF : Integrable F := by
    obtain ⟨hF,A,hA⟩ := physicalRelativeCumulant_measurable_bounded P ht hM
      (fun _ : Fin 3 ↦ V) e (fun _ ↦ hV) (fun _ ↦ hVb)
    exact (integrable_const A).mono' hF.aestronglyMeasurable (.of_forall hA)
  have hN : ENNReal.ofReal (ordinaryCumulantNorm 3 r F) ≤ ENNReal.ofReal K := by
    dsimp only [physicalArityProfile] at hK
    rwa [physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq P ht hr 3
      (fun _ : Fin 3 ↦ V) e (fun _ ↦ hV) hSta hW] at hK
  have hNF : ordinaryCumulantNorm 3 r F ≤ K :=
    (ENNReal.ofReal_le_ofReal_iff hK₀).mp hN
  have hT : Integrable T := integrable_physicalThirdTree_atRadii hα hr hr
  have hTri := scaledCumulantNorm_add_le hr (4-2*(3:ℤ)) hF (hT.const_mul (-(b^2)))
  change ordinaryCumulantNorm 3 r (fun z ↦ F z+ (-(b^2))*T z) ≤
    ordinaryCumulantNorm 3 r F+ordinaryCumulantNorm 3 r (fun z ↦ (-(b^2))*T z) at hTri
  have hMul : ordinaryCumulantNorm 3 r (fun z ↦ (-(b^2))*T z) =
      ‖b‖^2*ordinaryCumulantNorm 3 r T := by
    rw [ordinaryCumulantNorm,scaledCumulantNorm_const_mul,norm_neg,norm_pow]
    rfl
  rw [hMul] at hTri
  simp only [neg_mul,← sub_eq_add_neg] at hTri
  calc
    _ ≤ ordinaryCumulantNorm 3 r F+‖b‖^2*ordinaryCumulantNorm 3 r T := hTri
    _ ≤ K+‖b‖^2*C := add_le_add hNF (mul_le_mul_of_nonneg_left (hTree hr le_rfl) (sq_nonneg ‖b‖))
    _ = _ := by ring

end FixedMass
