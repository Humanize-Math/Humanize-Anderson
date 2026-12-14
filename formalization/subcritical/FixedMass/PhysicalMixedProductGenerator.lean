import FixedMass.PhysicalCumulantSplitFlow

/-! Spatial connected and binary splitting with heterogeneous
ordinary and marked operator observations. -/

open Function MeasureTheory PAM4D
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance physicalMixedProductGeneratorUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem physicalCumulant_updated_cutoffHeatLog_split {Ω I : Type*}
    [MeasurableSpace Ω] [Fintype I] (P : Measure Ω) [IsProbabilityMeasure P]
    {m r₀ α D : ℝ} (hr : 0 < r₀) (hα : 0 < α) (hα' : α < 1 / 2) (s : ℝ) (hD : 0 ≤ D)
    (X : I → Ω → ℂ) (i : I) (A B : Ω → UnitTorusOperator) (x y : UnitTorus)
    (hX : ∀ j, Measurable (X j)) (hXb : ∀ j ω, ‖X j ω‖ ≤ D)
    (hA : ∀ u, Measurable (fun ω ↦ A ω u)) (hB : ∀ u, Measurable (fun ω ↦ B ω u))
    (hAb : ∀ ω, ‖A ω‖ ≤ D) (hBb : ∀ ω, ‖B ω‖ ≤ D) :
    let τ := cutoffTime r₀ s
    let ht := mul_pos hα (cutoffTime_pos hr s)
    let K := physicalResidualConnector m α τ
    let L (z : UnitTorus × UnitTorus) (ω : Ω) := K (z.1-z.2)*physicalHeatSmoothedKernel ht (A ω) (x,z.1)
    let R (z : UnitTorus × UnitTorus) (ω : Ω) := physicalHeatSmoothedKernel ht (B ω) (z.2,y)
    uvOrderedCumulant P (update X i (fun ω ↦ physicalHeatSmoothedKernel ht (A ω*cutoffHeatLog m hr s*B ω) (x,y))) =
      ∫ z : UnitTorus × UnitTorus, orderedCumulantSplitSource P X i (L z) (R z) := by
  intro τ ht K L R
  rw [physicalCumulant_updated_cutoffHeatLog_contract P hr hα hα' s hD X i A B x y hX hXb hA hB hAb hBb]
  apply integral_congr_ae
  refine .of_forall fun z ↦ ?_
  obtain ⟨C,hC,hHeat⟩ := exists_norm_physicalHeatSmoothedKernel_le ht
  let k := K (z.1-z.2)
  let M := D+C*D+‖k‖*(C*D)
  have hCD : 0 ≤ C*D := mul_nonneg hC hD
  have hMD : D ≤ M := le_add_of_nonneg_right hCD |>.trans
    (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hCD))
  have hMC : C*D ≤ M := (le_add_of_nonneg_left hD).trans
    (le_add_of_nonneg_right (mul_nonneg (norm_nonneg _) hCD))
  have hMK : ‖k‖*(C*D) ≤ M := le_add_of_nonneg_left (add_nonneg hD hCD)
  have hL : Measurable (L z) := (measurable_kernelPair hA (physicalHeatVector ht x)
    (physicalHeatVector ht z.1)).const_mul k
  have hR : Measurable (R z) := measurable_kernelPair hB (physicalHeatVector ht z.2) (physicalHeatVector ht y)
  have hLb (ω : Ω) : ‖L z ω‖ ≤ M := by
    change ‖k*physicalHeatSmoothedKernel ht (A ω) (x,z.1)‖ ≤ M
    rw [norm_mul]
    exact (mul_le_mul_of_nonneg_left ((hHeat _ _).trans (mul_le_mul_of_nonneg_left (hAb ω) hC))
      (norm_nonneg _)).trans hMK
  have hRb (ω : Ω) : ‖R z ω‖ ≤ M :=
    ((hHeat _ _).trans (mul_le_mul_of_nonneg_left (hBb ω) hC)).trans hMC
  exact uvOrderedCumulant_update_mul_eq_split P X (L z) (R z) i hX hL hR (hD.trans hMD)
    (fun j ω ↦ (hXb j ω).trans hMD) hLb hRb

end FixedMass
