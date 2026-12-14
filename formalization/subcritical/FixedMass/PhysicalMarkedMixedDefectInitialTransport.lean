import FixedMass.PhysicalCumulantTransport
import FixedMass.PhysicalMarkedTreeClockBounds
import FixedMass.CumulantNormAlgebra

/-! Transporting the initial marked mixed defect from its current
radius to the fixed radius at which the clock estimate is observed. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedMixedDefect_atObservation_le {α : ℝ} (hα : 0 < α) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsFiniteMeasure P]
      {r R M : ℝ} (hr : 0 < r) (hrR : r ≤ R), 0 ≤ M →
      ∀ (V : Fin 2 → Ω → UnitTorusOperator),
      (∀ i f, Measurable (fun ω => V i ω f)) → (∀ i ω, ‖V i ω‖ ≤ M) →
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let hT := mul_pos hα (sq_pos_of_pos (hr.trans_le hrR))
      (∀ a x, physicalHeatCumulant P ht V ((a+·) ∘ x) = physicalHeatCumulant P ht V x) →
      ∀ b j : ℂ,
      let F := physicalRelativeCumulant P ht V coarseCovarianceOrder
      let G := physicalRelativeCumulant P hT V coarseCovarianceOrder
      let W := physicalMarkedMixedTreeFixedHeat true (α*R^2) (r^2)
      scaledCumulantNorm (-2) R (fun z => G z-b*j*W z) ≤
        B*(r/R)^2*(scaledCumulantNorm (-2) r F+‖b‖*‖j‖) := by
  obtain ⟨A,hA,hHeat⟩ := physicalRelativeCumulant_scaleTransport_uniform hα 3
  obtain ⟨C,hC,hTree⟩ := exists_physicalMarkedTree_clockBounds hα
  let B := max (max 1 A) C
  have hB : 0 ≤ B := hC.trans (le_max_right _ _)
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ r R M hr hrR hM V hV hVb ht hT hS b j F G W
  have hR := hr.trans_le hrR
  have hF : 0 ≤ scaledCumulantNorm (-2) r F := scaledCumulantNorm_nonneg hr _ _
  have hG : scaledCumulantNorm (-2) R G ≤ B*(r/R)^2*scaledCumulantNorm (-2) r F := by
    rcases hrR.lt_or_eq with hLt | hEq
    · have h := hHeat P hr hLt hM V hV hVb coarseCovarianceOrder (-2) hS
      rw [zpow_neg,zpow_ofNat,← inv_pow,inv_div] at h
      exact h.trans (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right ((le_max_right 1 A).trans (le_max_left _ _)) (sq_nonneg _)) hF)
    · subst R
      rw [div_self hr.ne',one_pow,mul_one]
      exact le_mul_of_one_le_left hF ((le_max_left 1 A).trans (le_max_left _ _))
  have hWI : Integrable W := by
    letI (flip : Bool) : IsFiniteMeasure (physicalMarkedMixedRaw (r^2) true flip) :=
      physicalMarkedMixedRaw_isFiniteMeasure (r^2) true flip
    have hW := (compactRelativeMeasureSmoothing4_continuous_constant hT
      (physicalMarkedMixedRaw (r^2) true false)).add
        (compactRelativeMeasureSmoothing4_continuous_constant hT (physicalMarkedMixedRaw (r^2) true true))
    exact hW.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  obtain ⟨hGm,D,hD⟩ := physicalRelativeCumulant_measurable_bounded P hT hM V coarseCovarianceOrder hV hVb
  have hGI : Integrable G := (integrable_const D).mono' hGm.aestronglyMeasurable (.of_forall hD)
  have hW : scaledCumulantNorm (-2) R W ≤ B*(r/R)^2 := by
    have h := (le_add_of_nonneg_right (scaledCumulantNorm_nonneg hR (-2)
      (physicalMarkedMixedTreeFixedHeatDerivative true (α*R^2) (r^2)))).trans (hTree hr hrR true)
    exact h.trans (mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _))
  have hSub : (fun z => G z-b*j*W z) = fun z => G z+ (-(b*j))*W z := by
    funext z
    ring
  rw [hSub]
  refine (scaledCumulantNorm_add_le hR (-2) hGI (hWI.const_mul (-(b*j)))).trans ?_
  rw [scaledCumulantNorm_const_mul,norm_neg,norm_mul,mul_add]
  exact add_le_add hG ((mul_le_mul_of_nonneg_left hW (mul_nonneg (norm_nonneg _) (norm_nonneg _))).trans_eq
    (mul_comm _ _))

end FixedMass
