import FixedMass.PhysicalMarkedTerminalResponseBridge
import FixedMass.RareMarkedResponseReference
import FixedMass.PhysicalTerminalCovarianceClock

/-! The reference response at the physical terminal logarithmic clock
is the response flow at time one. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

theorem markedResponseReferenceProfile_eq_responseFlow (strength s : ℝ) :
    markedResponseReferenceProfile strength s = responseFlow strength s := by
  unfold markedResponseReferenceProfile responseFlow flowDenominator
  rw [rgCoefficient_eq]
  congr 1 <;> ring

theorem tendsto_physicalMarkedTerminalReference {c strength : ℝ}
    (hc : 0 < c) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) :
    Tendsto (fun ε =>
      (1-rgCoefficient*(coupling strength ε)^2*terminalPhysicalClock c ε)^(-(1/4:ℝ)))
      cutoffFilter (𝓝 (responseFlow strength 1)) := by
  have hDen : 0 < 1-rgCoefficient*strength^2 := by
    rw [rgCoefficient_eq]
    have h := flowDenominator_pos (t := 1) hStrength hCrit le_rfl
    unfold flowDenominator at h
    rw [mul_one] at h
    simpa only [div_eq_mul_inv,mul_comm (strength^2)] using h
  have h := (markedResponseReferenceProfile_continuousAt (t := 1) (by simpa only [mul_one] using hDen)).tendsto.comp
    (tendsto_terminalPhysicalClock_div_logCutoff hc)
  rw [markedResponseReferenceProfile_eq_responseFlow] at h
  refine h.congr' ?_
  filter_upwards [tendsto_logCutoff_atTop.eventually_ge_atTop (1:ℝ)] with ε hL
  change markedResponseReferenceProfile strength (terminalPhysicalClock c ε/logCutoff ε) =
    (1-rgCoefficient*(strength/Real.sqrt (logCutoff ε))^2*terminalPhysicalClock c ε)^(-(1/4:ℝ))
  exact (markedResponseReference_eq_of_macroscopic_time (zero_lt_one.trans_le hL)).symm

theorem tendsto_physicalTerminalConstantMarked_of_reference_error
    {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ B strength c : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hB : 0 ≤ B)
    (hc : 0 < c) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ) :
    let r := terminalPhysicalRadius
    let r₀ (ε : ℝ) := c*ε
    let A (ε : ℝ) := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let e := torusOperatorMode 1 (0:Grid 4)
    let j (ε : ℝ) := ∫ p,kernelPair (effectiveMarked (cutoffGreenLog m hm (r₀ ε)
      (terminalPhysicalClock c ε)) ((A ε).operator p)) e e ∂μ ε
    let ref (ε : ℝ) : ℝ := (1-rgCoefficient*(coupling strength ε)^2*terminalPhysicalClock c ε)^(-(1/4:ℝ))
    (∀ᶠ ε in cutoffFilter, ∀ᵐ p ∂μ ε,
      physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ ((A ε).operator p)) →
    Tendsto (fun ε => j ε-(ref ε:ℂ)) cutoffFilter (𝓝 0) →
    Tendsto (fun ε => ∫ p,physicalTerminalConstantMarked m (r ε^2) hm
      (pow_pos (terminalPhysicalRadius_pos ε) 2) (A ε) p ∂μ ε) cutoffFilter (𝓝 (responseFlow strength 1)) := by
  intro r r₀ A μ e j ref hGap hError
  have hRef : Tendsto ref cutoffFilter (𝓝 (responseFlow strength 1)) :=
    tendsto_physicalMarkedTerminalReference hc hStrength hCrit
  have hRefC : Tendsto (fun ε => (ref ε:ℂ)) cutoffFilter (𝓝 ((responseFlow strength 1:ℝ):ℂ)) :=
    Complex.continuous_ofReal.continuousAt.tendsto.comp hRef
  have hJ : Tendsto j cutoffFilter (𝓝 ((responseFlow strength 1:ℝ):ℂ)) := by
    have h := hError.add hRefC
    rw [zero_add] at h
    exact h.congr' (.of_forall fun ε => sub_add_cancel _ _)
  have hGap' : ∀ᶠ ε in cutoffFilter, 0 < r₀ ε ∧ ∀ᵐ p ∂μ ε,
      physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ ((A ε).operator p) := by
    filter_upwards [self_mem_nhdsWithin,hGap] with ε hε hg
    exact ⟨mul_pos hc hε,hg⟩
  exact tendsto_physicalTerminalConstantMarked_of_logZeroMode hm hδ hB φ W n q r r₀ counterterm
    terminalPhysicalRadius_pos hGap' hJ

end FixedMass
