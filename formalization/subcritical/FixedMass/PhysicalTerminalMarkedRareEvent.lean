import FixedMass.PhysicalMarkedRareIntake
import FixedMass.PhysicalTerminalGeometricBudget
import FixedMass.PhysicalTerminalShootingClock
import FixedMass.PhysicalContinuationData

/-! The selected failed activation gives the rare lower bound on the same
full Gaussian–Poisson law used in the marked Rayleigh contradiction. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalMarkedRareEvent_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3500 in
theorem eventually_measure_physicalTerminalMarkedActivation_ge_of_half_failure
    {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m strength ν c a α δ B D tlim Aband z₁ : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hD : 0 ≤ D) (htlim : tlim ≤ 1)
    (ε C : ℕ → ℝ) (hε : ∀ n, 0 < ε n)
    (focus : ∀ n, Fin (screeningCount (c*ε n) a (terminalPhysicalRadius (ε n))))
    (tailConstant weakLower weakRate : ℕ → ℝ)
    (momentBefore momentJump : ℕ → ℕ → ℝ → Prop)
    (hCutoff : Tendsto ε atTop cutoffFilter) :
    let L (n : ℕ) := logCutoff (ε n)
    let q (n : ℕ) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε n))
      (mul_pos hc (hε n)) ha B δ
    let d (n : ℕ) := physicalContinuationData P (L n) m hm
      (mul_pos hc (hε n)) hα hD strength (ε n) (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
      (q n) (physicalTerminalShootingClock a (terminalPhysicalClock c (ε n)))
      (unitTorusConstantDomain : UnitTorusL2) Aband (tailConstant n)
      (roughThreshold strength (L n) k₀) z₁ (weakLower n) (weakRate n)
      (physicalTerminalGeometricRareRate strength ν c a (ε n)) (momentBefore n) (momentJump n) (C n)
    let U₀ (n : ℕ) := clampedScreeningInitial hD strength (ε n) (C n) (φ.sample W (ε n))
      (φ.measurable_sample W (ε n))
    let U (n : ℕ) := physicalScreeningOnSchedulePrefix m hm (U₀ n) (q n) (focus n).isLt.le
    let win (n : ℕ) := scaleFraction (ε n) c ((q n (focus n)).radius)
    Tendsto win atTop (𝓝 tlim) →
    (∀ᶠ n in atTop, (d n).rareBound (focus n).val/2 < (d n).activationProbability (focus n).val) →
    ∀ b > ldBudget strength ν tlim, ∀ᶠ n in atTop,
      ENNReal.ofReal (Real.exp (-(b*L n))) ≤ physicalScreeningProductLaw P (L n) (q n)
        {w | screeningEnergy m hm (q n (focus n)) (U n) w 0 < 5*(q n (focus n)).delta} := by
  intro L q d U₀ U win hWin hFail
  have hL : Tendsto L atTop atTop := tendsto_logCutoff_atTop.comp hCutoff
  have hWinSmall : ∀ᶠ n in atTop, win n ≤ 1 := by
    filter_upwards [hCutoff.eventually (Ioo_mem_nhdsGT (by norm_num : (0 : ℝ) < 1))] with n hn
    have hLo : c*ε n ≤ (q n (focus n)).radius :=
      geometricScreeningSteps_radius_lower (mul_pos hc (hε n)) ha (B := B) (δ := δ) (focus n)
    exact (scaleFraction_mem (hε n) hn.2 hc hLo).2
  have hActual : ∀ᶠ n in atTop, (1/2)*Real.exp (-(ldBudget strength ν (win n)*L n)) ≤
      physicalContinuationActivationProbability P (L n) m hm (U₀ n) (physicalStagePrefix (q n) (focus n)) := by
    filter_upwards [hFail] with n hn
    have hActivation : (d n).activationProbability (focus n).val =
        physicalContinuationActivationProbability P (L n) m hm (U₀ n) (physicalStagePrefix (q n) (focus n)) :=
      dif_pos (focus n).isLt
    have hRate : (d n).rareBound (focus n).val = Real.exp (-(ldBudget strength ν (win n)*L n)) := by
      change Real.exp (-physicalTerminalGeometricRareRate strength ν c a (ε n) (focus n).val*L n) = _
      rw [physicalTerminalGeometricRareRate_eq_stage (B := B) (δ := δ) (mul_pos hc (hε n)) ha (focus n),neg_mul]
    have hHalf : (1/2)*Real.exp (-(ldBudget strength ν (win n)*L n)) = (d n).rareBound (focus n).val/2 := by
      rw [hRate]
      ring
    exact (hHalf.trans_le hn.le).trans_eq hActivation
  intro b hb
  simpa only [neg_mul] using eventually_measure_physicalMarkedActivation_ge_of_half_failure
    hm hStrength hCrit htlim q focus U₀ L win hL hWin hWinSmall hActual b hb

end FixedMass
