import FixedMass.PhysicalMarkedClockResidual
import FixedMass.PhysicalMarkedClockValidDrift

/-! The exact scalar residual at a fixed observation heat, bounded by
the current-radius mixed defect and the ordinary mean discrepancy. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1300000 in
theorem exists_physicalMarkedClockResidual_bound_of_profiles {m α : ℝ}
    (hm : 0 < m) (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {r₀ ε Bclamp : ℝ} (hr₀ : 0 < r₀) (hε : 0 < ε) (hCl : 0 ≤ Bclamp)
      (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      {s M t X Y B J : ℝ} (hM : 0 ≤ M) (ht : 0 < t) (hY : 0 ≤ Y) (hB : 0 ≤ B),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hCl strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) q
      let r := r₀*Real.exp s
      let τ := cutoffTime r₀ s
      let hₛ := mul_pos hα (cutoffTime_pos hr₀ s)
      let V := ordinaryEffectivePath hm r₀ U.operator s
      let e := torusOperatorMode 1 (0:Grid 4)
      let a := (τ:ℂ)*(∫ ω,kernelPair (V ω) e e ∂μ)
      let b := physicalArityFullMass μ hₛ V 2
      let j := physicalMarkedClockMass μ (r₀ := r₀) hm U.operator s
      let E := physicalMarkedMixedClockDefect (r₀ := r₀) μ hm hₛ U.operator s
      r ≤ 1 → r^2 ≤ 1/2 →
      (∀ ω, IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ s)) →
      (∀ ω, ‖V ω‖ ≤ M) →
      (∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω)‖ ≤ M) →
      scaledCumulantNorm (-2) r E ≤ X → ‖a+(heatContractionConstant:ℂ)*b‖ ≤ Y → ‖b‖ ≤ B → ‖j‖ ≤ J →
      ‖physicalMarkedClockResidual μ hm hr₀ ht U.operator s‖ ≤ C*(X+Y*J+r^2*B*J) := by
  obtain ⟨C,hC,h⟩ := exists_physicalMarkedClockValidDrift_defect_le hm hα hα'
  refine ⟨C,hC,?_⟩
  intro Ω _ P _ φ W r₀ ε Bclamp hr₀ hε hCl strength counterterm L n q s M t X Y B J hM ht hY hB
    μ U r τ hₛ V e a b j E hr₁ hr₂ hI hV hJ hX hO hB₀ hJ₀
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  have hVm := measurable_ordinaryEffectivePath_apply hm hr₀ U.operator U.bound_nonneg U.operator_norm_le U.operator_measurable hI
  have hHeat := physicalMarkedClockResidual_eq_of_heat μ hm hr₀ ht hₛ hM U.operator hVm hV
  rw [hHeat]
  have hR : ‖physicalMarkedClockResidual μ hm hr₀ hₛ U.operator s‖ ≤
      C*(scaledCumulantNorm (-2) r E+‖a+(heatContractionConstant:ℂ)*b‖*‖j‖+r^2*‖b‖*‖j‖) :=
    h φ W hr₀ hε hCl strength counterterm L q hM hr₁ hr₂ hI hV hJ
  exact hR.trans (mul_le_mul_of_nonneg_left (add_le_add (add_le_add hX (mul_le_mul hO hJ₀ (norm_nonneg _) hY))
    (mul_le_mul (mul_le_mul_of_nonneg_left hB₀ (sq_nonneg _)) hJ₀ (norm_nonneg _) (mul_nonneg (sq_nonneg _) hB))) hC)

end FixedMass
