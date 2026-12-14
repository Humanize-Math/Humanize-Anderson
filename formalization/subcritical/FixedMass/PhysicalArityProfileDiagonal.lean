import FixedMass.CumulantDiagonalDecomposition
import FixedMass.PhysicalAnchoredTransport
import FixedMass.PhysicalArityMassModels
import PAM4D.WilsonDuhamelReindex
import PAM4D.WilsonLocalMeanDecomposition

/-! Full arity profiles bounded by their physical diagonal masses
and their weighted projected remainders. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical ENNReal

noncomputable section
namespace FixedMass

local instance physicalArityProfileDiagonalUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalArityProfile_le_diagonal_add_projected {α : ℝ} (hα : 0 < α)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
      (hV : ∀ f, Measurable (fun ω ↦ V ω f)) (hB : ∀ ω, ‖V ω‖ ≤ M),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let F := physicalHeatCumulant P ht (fun _ : Fin k ↦ V)
      let G := physicalRelativeCumulant P ht (fun _ : Fin k ↦ V) e
      (∀ a x, F ((a+·) ∘ x) = F x) →
      physicalArityProfile P ht V r 8 k ≤ ENNReal.ofReal
        (C*(r^(4-2*(k : ℤ))*‖physicalArityFullMass P ht V k‖)+
          ordinaryCumulantNorm k r (removeCumulantDiagonal (α*r^2) G)) := by
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_le_diagonal_add_remainder (L := 1) (n := 2*k-1) hα
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ r M hr hM V hV hB ht F G hS
  have hF : Continuous F := continuous_physicalHeatCumulant_of_operator_bound P ht hM _
    (fun _ ↦ hV) (fun _ ↦ hB)
  have hG : Continuous G := wilsonEndpointRelativeProfile_continuous e.symm hF
  have hGI : Integrable G := hG.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hMass : (∫ z,G z) = physicalArityFullMass P ht V k := by
    have hh := wilsonEndpointRelativeMass_eq_global e.symm F hF hS
    simpa only [one_pow,one_smul,F,G,physicalArityFullMass] using hh
  have hI := integrable_weighted_physicalRelativeCumulant_of_operator_bound P ht hr hM
    (fun _ : Fin k ↦ V) (fun _ ↦ hV) (fun _ ↦ hB) e
  rw [physicalArityProfile, physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq P ht hr k
    (fun _ : Fin k ↦ V) e (fun _ ↦ hV) hS hI]
  apply ENNReal.ofReal_le_ofReal
  have hh := h hr (4-2*(k : ℤ)) G hGI
  rwa [hMass] at hh

set_option maxHeartbeats 1300000 in
theorem exists_physicalArityProfile_projected_le {α : ℝ} (hα : 0 < α)
    (k : ℕ) (e : Fin k × Bool ≃ Fin ((2*k-1)+1)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r M : ℝ} (hr : 0 < r) (hM : 0 ≤ M) (V : Ω → UnitTorusOperator)
      (_hV : ∀ f, Measurable (fun ω ↦ V ω f)) (_hB : ∀ ω, ‖V ω‖ ≤ M),
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let F := physicalHeatCumulant P ht (fun _ : Fin k ↦ V)
      let G := physicalRelativeCumulant P ht (fun _ : Fin k ↦ V) e
      (∀ a x, F ((a+·) ∘ x) = F x) →
      ENNReal.ofReal (ordinaryCumulantNorm k r (removeCumulantDiagonal (α*r^2) G)) ≤
        ENNReal.ofReal C*physicalArityProfile P ht V r 8 k := by
  obtain ⟨C,hC,h⟩ := scaledCumulantNorm_removeDiagonal_le (L := 1) (n := 2*k-1) hα
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ r M hr hM V hV hB ht F G hS
  obtain ⟨hG,B,hGB⟩ := physicalRelativeCumulant_measurable_bounded P ht hM
    (fun _ : Fin k ↦ V) e (fun _ ↦ hV) (fun _ ↦ hB)
  have hi : Integrable G := (integrable_const B).mono' hG.aestronglyMeasurable (.of_forall hGB)
  have hI := integrable_weighted_physicalRelativeCumulant_of_operator_bound P ht hr hM
    (fun _ : Fin k ↦ V) (fun _ ↦ hV) (fun _ ↦ hB) e
  rw [physicalArityProfile, physicalHeatCumulant_aritySpatialScale_mul_anchoredNorm_eq P ht hr k
    (fun _ : Fin k ↦ V) e (fun _ ↦ hV) hS hI,← ENNReal.ofReal_mul hC]
  exact ENNReal.ofReal_le_ofReal (h hr (4-2*(k : ℤ)) G hi)

end FixedMass
