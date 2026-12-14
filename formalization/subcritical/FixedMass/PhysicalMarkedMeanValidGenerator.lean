import FixedMass.PhysicalMarkedMeanGeneratorBound
import FixedMass.PhysicalMarkedMeanGeneratorSymmetry
import FixedMass.PhysicalMarkedMeanIntervalGenerator
import FixedMass.PhysicalMarkedValidStationarity

/-! The projected marked-mean source at the observation radius for
the actual valid Gaussian--Poisson prefix. -/

open Function MeasureTheory PAM4D Set
open scoped FixedMass Classical

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem exists_validProjectedMarkedMeanGenerator_le {α : ℝ} (hα : 0 < α) (hα' : α ≤ 1/4) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {m r₀ ε Bclamp : ℝ} (hm : 0 < m) (hr₀ : 0 < r₀) (hε : 0 < ε) (hCl : 0 ≤ Bclamp)
      (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius)
      {s R d D : ℝ} (hd : 0 < d) (hD : 0 ≤ D),
      let μ := physicalScreeningProductLaw P L q
      let U := physicalScreeningValidOnProduct hm (clampedScreeningInitial hCl strength ε counterterm
        (φ.sample W ε) (φ.measurable_sample W ε)) q
      let r := r₀*Real.exp s
      ∀ (hrR : r < R), r ≤ 1 →
      let ht := mul_pos hα (cutoffTime_pos hr₀ s)
      let hT := mul_pos hα (sq_pos_of_pos ((mul_pos hr₀ (Real.exp_pos s)).trans hrR))
      let V := ordinaryEffectivePath hm r₀ U.operator s
      let J (ω : Ω × (Fin n → UnitTorusCandidate)) := effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω)
      let A (F : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) (z : UnitTorus × UnitTorus) :=
        ∫ ω,physicalHeatSmoothedKernel ht (F ω) z ∂μ
      let C (F G : (Ω × (Fin n → UnitTorusCandidate)) → UnitTorusOperator) :=
        physicalRelativeCumulant μ ht (![F,G] : Fin 2 → _) coarseCovarianceOrder
      (∀ u ∈ Metric.ball s d, ∀ ω, IsUnit (1-U.operator ω*cutoffGreenLog m hm r₀ u)) →
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖ordinaryEffectivePath hm r₀ U.operator u ω‖ ≤ D) →
      (∀ u ∈ Metric.ball s d, ∀ ω, ‖effectiveMarked (cutoffGreenLog m hm r₀ u) (U.operator ω)‖ ≤ D) →
      (∀ u ∈ Metric.ball s d, ‖cutoffHeatLog m hr₀ u‖ ≤ D) →
      scaledCumulantNorm 0 R (removeCumulantDiagonal (α*R^2)
        (physicalMarkedMeanFrozenGeneratorAt μ hm hr₀ hT U.operator s)) ≤ B*(r/R)^2*
        (scaledCumulantNorm (-2) r (C J V)+scaledCumulantNorm (-2) r (C V J)+
          2*scaledCumulantNorm 0 r (meanRelativeKernel (A J))*ordinaryCumulantNorm 1 r (meanRelativeKernel (A V))) := by
  obtain ⟨B,hB,h⟩ := exists_physicalMarkedMeanGenerator_projected_atOutput_le hα hα'
  refine ⟨B,hB,?_⟩
  intro Ω _ P _ φ W m r₀ ε Bclamp hm hr₀ hε hCl strength counterterm L n q s R d D hd hD
    μ U r hrR hr₁ ht hT V J A C hI hV hJ hH
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  let τ := cutoffTime r₀ s
  let hτ := cutoffTime_pos hr₀ s
  let K := cutoffGreen m τ hm hτ
  have hK : cutoffGreenLog m hm r₀ s = K := cutoffGreenPath_of_pos hm hτ
  have hStaV (a : UnitTorus) (z : UnitTorus × UnitTorus) : A V (a+z.1,a+z.2) = A V z := by
    change (∫ ω,physicalHeatSmoothedKernel ht (effectivePotential (cutoffGreenLog m hm r₀ s) (U.operator ω))
        (a+z.1,a+z.2) ∂μ) = ∫ ω,physicalHeatSmoothedKernel ht
          (effectivePotential (cutoffGreenLog m hm r₀ s) (U.operator ω)) z ∂μ
    rw [hK]
    exact physicalMarkedValid_mean_translate hm hτ ht hε hCl φ W strength counterterm L q false a z
  have hStaJ (a : UnitTorus) (z : UnitTorus × UnitTorus) : A J (a+z.1,a+z.2) = A J z := by
    change (∫ ω,physicalHeatSmoothedKernel ht (effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω))
        (a+z.1,a+z.2) ∂μ) = ∫ ω,physicalHeatSmoothedKernel ht
          (effectiveMarked (cutoffGreenLog m hm r₀ s) (U.operator ω)) z ∂μ
    rw [hK]
    exact physicalMarkedValid_mean_translate hm hτ ht hε hCl φ W strength counterterm L q true a z
  have hSym := physicalMarkedMeanGenerator_valid_translate_reflect φ W hm hr₀ ht hd hD hCl hε strength counterterm L q
    hI hV hJ hH
  exact h μ hm hr₀ hd U.bound_nonneg hD U.operator U.operator_norm_le U.operator_measurable hI hV hJ hH
    hr₁ hrR hStaV hStaJ hSym.1 hSym.2

end FixedMass
