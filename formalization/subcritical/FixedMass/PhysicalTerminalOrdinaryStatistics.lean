import FixedMass.PhysicalTerminalOrdinaryClockReadout
import FixedMass.PhysicalTerminalCovarianceBudget
import FixedMass.PhysicalCouplingLogRates
import FixedMass.PhysicalCoupledGeometricRateScalars

/-! The quantitative estimates of the actual ordinary endpoint imply
its canonical weighted mean and its normalized Fourier variance. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOrdinaryStatisticsUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3700000 in
theorem physicalTerminalOrdinaryStatistics_of_clock_bounds
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m δ α c B strength E Y Bmass : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hc : 0 < c)
    (hB : 0 ≤ B) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (hE : 0 ≤ E) (hY : 0 ≤ Y) (hBmass : 0 ≤ Bmass) (p : ℕ)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hEndpoint : ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let g := coupling strength ε
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let r₀ := c*ε
      let S := terminalPhysicalClock c ε
      let ht := mul_pos hα (sq_pos_of_pos hr)
      ∀ hε : 0 < ε,
      let ht₀ := mul_pos hα (cutoffTime_pos (mul_pos hc hε) S)
      let μ := physicalScreeningProductLaw (P : Measure Ω) L (q ε)
      let init := clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
      let U := physicalScreeningValidOnProduct hm init (q ε)
      let raw := physicalScreeningOnProduct m hm init (q ε)
      let V := ordinaryEffectivePath hm r₀ U.operator S
      let Vraw := ordinaryEffectivePath hm r₀ raw.operator S
      (∀ ω, physicalScreeningGapAt m hm hr δ (U.operator ω)) ∧
      physicalNormalizedMean (P : Measure Ω) L m hm r₀ hB strength ε (φ.sample W ε) (φ.measurable_sample W ε)
        (q ε) (unitTorusConstantDomain : UnitTorusL2) (counterterm ε,S) = 0 ∧
      ‖physicalArityFullMass μ ht Vraw 2-(covarianceClockReference strength L S : ℂ)‖ ≤
        E*covarianceClockErrorRate strength (2*p) L r*Real.exp ((2*rgCoefficient*(Bmass*g^2))*S) ∧
      ordinaryCumulantNorm 1 r (removeCumulantDiagonal (α*cutoffTime r₀ S)
        (physicalRelativeCumulant μ ht₀ (fun _ : Fin 1 ↦ V) physicalMeanEndpointOrder)) ≤
        Y*(1+Real.log L)^p*g^2) :
    let μ (ε : ℝ) := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let D (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hB strength ε (counterterm ε) (q ε)
    let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (D ε 0 p) 0 0
    physicalTerminalWeightedMeanData (strength := strength) P hm hα hB φ W n q counterterm ∧
    Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε)/(coupling strength ε : ℂ)^2)
      cutoffFilter (𝓝 ((discriminant strength)⁻¹ : ℂ)) := by
  intro μ r hr D X
  have hrπ : Tendsto (fun ε ↦ 2*Real.pi*(r ε)) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2*Real.pi)
  have hrTime : Tendsto (fun ε ↦ 4*(α*(r ε)^2)) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  let Bcov (ε : ℝ) := physicalTestedCovariance (μ ε) (X ε) (X ε)
  let A (ε : ℝ) (x : UnitTorus) := (∫ p, physicalHeatSmoothedKernel
    (mul_pos hα (sq_pos_of_pos (hr ε))) (D ε 0 p) (0,x) ∂μ ε).re
  have hRead : ∀ᶠ ε in cutoffFilter,
      (∫ p,X ε p ∂μ ε).re = 0 ∧ Integrable (fun x ↦ |A ε x| * ‖x‖^2) ∧
      (∫ x, |A ε x| * ‖x‖^2) ≤ Y*(1+Real.log (logCutoff ε))^p*(coupling strength ε)^2 ∧
      ‖Bcov ε-(covarianceClockReference strength (logCutoff ε) (terminalPhysicalClock c ε) : ℂ)‖ ≤
        E*covarianceClockErrorRate strength (2*p) (logCutoff ε) (r ε)*
          Real.exp ((2*rgCoefficient*(Bmass*(coupling strength ε)^2))*terminalPhysicalClock c ε) := by
    filter_upwards [hEndpoint,self_mem_nhdsWithin,hrπ.eventually_le_const zero_lt_one,
      hrTime.eventually_le_const zero_lt_one] with ε hEnd hε hπ hTime
    have hε' : 0 < ε := hε
    obtain ⟨hGap,hMean,hCov,hY'⟩ := hEnd hε'
    exact physicalTerminalOrdinaryClock_endpoint_statistics hm hδ hα hc hB hε' hπ hTime
      φ W strength (counterterm ε) (q ε) hGap hMean hCov hY'
  constructor
  · have hSmall := (tendsto_logCutoff_power_mul_coupling strength p).const_mul Y
    rw [mul_zero] at hSmall
    refine ⟨hRead.mono fun _ h ↦ h.1,hRead.mono fun _ h ↦ h.2.1,squeeze_zero' ?_ ?_ hSmall⟩
    · filter_upwards [coupling_eventually_pos_real_cutoff hStrength] with ε hε
      exact div_nonneg (integral_nonneg (fun _ ↦ mul_nonneg (abs_nonneg _) (sq_nonneg _))) hε.le
    · filter_upwards [hRead,coupling_eventually_pos_real_cutoff hStrength] with ε h hε
      exact (div_le_div_of_nonneg_right h.2.2.1 hε.le).trans_eq (by field_simp [hε.ne']; ring)
  · refine tendsto_normalized_terminalCovariance_of_clock_budget hStrength hCrit hc hE
      (mul_nonneg hBmass (sq_nonneg strength)) (2*p) Bcov (fun ε ↦ Bmass*(coupling strength ε)^2) ?_
    filter_upwards [hRead,tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ)] with ε h hL
    have hLpos : 0 < logCutoff ε := zero_lt_one.trans_le hL
    have hg : (coupling strength ε)^2 = strength^2/logCutoff ε := coupling_sq_eq_of_logCutoff_nonneg hLpos.le
    refine ⟨mul_nonneg hBmass (sq_nonneg _),?_,h.2.2.2⟩
    rw [hg]
    exact (by field_simp [hLpos.ne'] <;> ring : logCutoff ε*(Bmass*(strength^2/logCutoff ε)) =
      Bmass*strength^2).le

end FixedMass
