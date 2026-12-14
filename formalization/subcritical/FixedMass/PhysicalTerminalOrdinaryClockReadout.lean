import FixedMass.PhysicalTerminalMeanClockReadout
import FixedMass.PhysicalTerminalCovarianceClockReadout
import FixedMass.PhysicalArityProfileValidMarks

/-! The terminal ordinary hierarchy controls the literal Fourier mean
and covariance of the effective operator entering the joint law. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOrdinaryClockReadoutUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
theorem physicalTerminalOrdinaryClock_endpoint_statistics
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α c B ε : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hB : 0 ≤ B) (hε : 0 < ε) (hπ : 2*Real.pi*terminalPhysicalRadius ε ≤ 1)
    (hTime : 4*(α*(terminalPhysicalRadius ε)^2) ≤ 1)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength C : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) {E Y : ℝ} :
    let L := logCutoff ε
    let r := terminalPhysicalRadius ε
    let hr := terminalPhysicalRadius_pos ε
    let r₀ := c*ε
    let hr₀ := mul_pos hc hε
    let S := terminalPhysicalClock c ε
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let ht₀ := mul_pos hα (cutoffTime_pos hr₀ S)
    let μ := physicalScreeningProductLaw P L q
    let init := clampedScreeningInitial hB strength ε C (φ.sample W ε) (φ.measurable_sample W ε)
    let U := physicalScreeningValidOnProduct hm init q
    let raw := physicalScreeningOnProduct m hm init q
    let V := ordinaryEffectivePath hm r₀ U.operator S
    let Vraw := ordinaryEffectivePath hm r₀ raw.operator S
    let D := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε C q
    let X (p : Ω × (Fin n → UnitTorusCandidate)) := torusOperatorKernelCoeff (D 0 p) 0 0
    let A (x : UnitTorus) := (∫ p, physicalHeatSmoothedKernel ht (D 0 p) (0,x) ∂μ).re
    (∀ p, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    physicalNormalizedMean P L m hm r₀ hB strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      q (unitTorusConstantDomain : UnitTorusL2) (C,S) = 0 →
    ‖physicalArityFullMass μ ht Vraw 2-(covarianceClockReference strength L S : ℂ)‖ ≤ E →
    ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*cutoffTime r₀ S)
      (physicalRelativeCumulant μ ht₀ (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder)) ≤ Y →
    (∫ p,X p ∂μ).re = 0 ∧ Integrable (fun x ↦ |A x| * ‖x‖^2) ∧ (∫ x, |A x| * ‖x‖^2) ≤ Y ∧
      ‖physicalTestedCovariance μ X X-(covarianceClockReference strength L S : ℂ)‖ ≤ E := by
  intro L r hr r₀ hr₀ S ht ht₀ μ init U raw V Vraw D X A hGap hMean hCov hY
  have hRawGap (p : Ω × (Fin n → UnitTorusCandidate)) :
      physicalScreeningGapAt m hm hr δ (raw.operator (validScreeningSample p)) := by
    rw [← physicalScreeningValidOnProduct_operator hm init q p]
    exact hGap p
  have hTest := physicalTerminalCovarianceClock_mass_eq_testedVariance hm hδ hα hc hB hε hπ hTime
    φ W strength C q hRawGap
  change physicalArityFullMass μ ht Vraw 2 = physicalTestedCovariance μ X X at hTest
  have h := physicalTerminalMeanClock_weighted_le hm hδ hα hc hB hε φ W strength C q hGap hMean
  have hV : Vraw = D 0 := ordinaryEffectivePath_eq_atRadius hm hr₀ hr raw.operator S
    (terminalPhysicalClock_radius_eq hc hε)
  have he := physicalRelativeCumulant_validEffectivePath P L q (r₀ := r₀) hm ht₀ init S physicalMeanEndpointOrder
  change _ = physicalRelativeCumulant μ ht₀ (fun _ : Fin 1 ↦ Vraw) physicalMeanEndpointOrder at he
  rw [hV] at he
  have hClock : cutoffTime r₀ S = r^2 := (cutoffTime_eq_clockRadius_sq r₀ S).trans
    (congrArg (·^2) (terminalPhysicalClock_radius_eq hc hε))
  have hT : α*cutoffTime r₀ S = α*r^2 := congrArg (α*·) hClock
  rw [he] at hY
  have hY' : ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*r^2)
      (physicalRelativeCumulant μ ht (fun _ : Fin 1 ↦ D 0) physicalMeanEndpointOrder)) ≤ Y := by
    have hF : physicalRelativeCumulant μ ht₀ (fun _ : Fin 1 ↦ D 0) physicalMeanEndpointOrder =
        physicalRelativeCumulant μ ht (fun _ : Fin 1 ↦ D 0) physicalMeanEndpointOrder := by
      unfold physicalRelativeCumulant
      rw [physicalHeatCumulant_eq_of_time_eq _ ht₀ ht hT]
    rwa [hF,hT] at hY
  rw [hTest] at hCov
  exact ⟨h.1,h.2.1,h.2.2.trans hY',hCov⟩

end FixedMass
