import FixedMass.PhysicalTerminalMixedLimit
import FixedMass.PhysicalTerminalModeCovarianceLimit

/-! The mixed constant covariance identifies the complex diagonal
mass at every positive smoothing time. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalMixedMassBridge_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

theorem tendsto_physical_terminal_mixed_mass_of_real_constantMass
    {m δ α strength Bclamp : ℝ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hBclamp : 0 ≤ Bclamp)
    (e : Fin 2 × Bool ≃ Fin 4)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (c : ℝ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let F (ε : ℝ) := physicalRelativeCumulant (μ ε) (pow_pos (hr ε) 2) (V ε) e
    let G (ε : ℝ) := physicalRelativeCumulant (μ ε) (mul_pos hα (sq_pos_of_pos (hr ε))) (V ε) e
    let g (ε : ℝ) := coupling strength ε
    Tendsto (fun ε ↦ ((∫ z, F ε z) / (g ε : ℂ)^2).re) cutoffFilter (𝓝 c) →
    Tendsto (fun ε ↦ (∫ z, G ε z) / (g ε : ℂ)^2) cutoffFilter (𝓝 (c : ℂ)) := by
  intro μ r hr V F G g hMass
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hMass
  refine h.congr' ?_
  filter_upwards [hGap,self_mem_nhdsWithin] with ε hGap' hε
  have hF := integral_physicalRelativeMixedVZCumulant_eq_real_constantMoment_of_ae_gap
    hm (hr ε) hBclamp hε hδ (pow_pos (hr ε) 2) (counterterm ε) (logCutoff ε) (q ε) e φ W hGap'
  have hG := integral_physicalRelativeMixedVZCumulant_eq_real_constantMoment_of_ae_gap
    hm (hr ε) hBclamp hε hδ (mul_pos hα (sq_pos_of_pos (hr ε))) (counterterm ε) (logCutoff ε) (q ε) e φ W hGap'
  let U := physicalScreeningOnProduct m hm
    (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
  let X := g ε * ∫ p, W.evaluate (torusConstantNoiseTest 1) p.1 *
    physicalTerminalConstantObservation m ((r ε)^2) hm (pow_pos (hr ε) 2) U p ∂μ ε
  change (∫ z, F ε z) = (X : ℂ) at hF
  change (∫ z, G ε z) = (X : ℂ) at hG
  change (((((∫ z, F ε z) / (g ε : ℂ)^2).re : ℝ) : ℂ)) = (∫ z, G ε z) / (g ε : ℂ)^2
  rw [hF,hG, ← Complex.ofReal_pow, ← Complex.ofReal_div, Complex.ofReal_re]

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_mixed_modeCovariance_of_rough_and_real_constantMass
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4) (k l : Fin 2 → Grid 4)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hReach : ∀ᶠ ε in cutoffFilter,
      screeningScheduleInputReach (q ε) + ε * φ.radius ≤ A * terminalPhysicalRadius ε)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (hTail : ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let μ := physicalScreeningProductLaw P L (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      let K := cutoffGreen m (r ^ 2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      ∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (U.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) (v : ℝ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let F (ε : ℝ) := physicalRelativeCumulant (μ ε) (pow_pos (hr ε) 2) (V ε) e
    let g (ε : ℝ) := coupling strength ε
    Tendsto (fun ε ↦ ((∫ z, F ε z) / (g ε : ℂ)^2).re) cutoffFilter (𝓝 v) →
    Tendsto (fun ε ↦ uvOrderedCumulant (μ ε)
      (fun i p ↦ (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε i p) (k i) (l i))) cutoffFilter
      (𝓝 ((v : ℂ) * ∫ x, ∏ i : Fin 2 × Bool, torusCovarianceEndpointTest k l i x)) := by
  intro μ r hr V F g hMass
  let b : Fin 2 → Bool := ![false,true]
  have hChoice : physicalMixedSlotChoice b = id := by
    funext i
    fin_cases i <;> rfl
  have hMass' := tendsto_physical_terminal_mixed_mass_of_real_constantMass hm hδ hα hBclamp
    e φ W n q counterterm hGap v hMass
  obtain ⟨C,_hC,hMoment⟩ := exists_physical_terminal_relative_covariance_firstMoment_of_rough
    hm hδ hα hα₁ hA hc hstrength hBclamp hk₀ e b φ W n q counterterm hReach hGap hTail
  have h := tendsto_physical_terminal_modeCovariance_of_diagonalMass hm hδ hα hstrength hBclamp
    e b k l φ W n q counterterm hGap C (2*k₀+20) (v : ℂ) hMoment
  simp only [hChoice,comp_id] at h
  exact h hMass'

end FixedMass
