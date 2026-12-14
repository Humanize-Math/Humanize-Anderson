import FixedMass.PhysicalTerminalMixedModeRate
import FixedMass.PhysicalMixedModeComponents

/-! Higher cumulant convergence for real and imaginary fixed-mode tests. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalMixedComponentsRate_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_higher_mixedModeComponentCumulant
    {m δ α A c strength Bclamp : ℝ} {ell k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀) (hCard : 3 ≤ Fintype.card I)
    (e : I × Bool ≃ Fin (ell + 1)) (isNoise isImag : I → Bool) (k l : I → Grid 4)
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
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) :
    Tendsto (fun ε ↦
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
        ∘ physicalMixedSlotChoice isNoise
      uvOrderedCumulant (physicalScreeningProductLaw P (logCutoff ε) (q ε))
        (fun i p ↦ (modeComponentValue (isImag i)
          ((coupling strength ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V i p) (k i) (l i)) : ℂ)))
      cutoffFilter (𝓝 0) := by
  classical
  let V (ε : ℝ) := physicalMixedVZOperators φ W m ((terminalPhysicalRadius ε)^2) hm
    (pow_pos (terminalPhysicalRadius_pos ε) 2) hBclamp strength ε (counterterm ε) (q ε)
      ∘ physicalMixedSlotChoice isNoise
  let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
  let Y (a : I → Fin 2) (ε : ℝ) :=
    uvOrderedCumulant (μ ε) (fun i p ↦ (coupling strength ε : ℂ)⁻¹ *
      torusOperatorKernelCoeff (V ε i p) (modeComponentSign (k i) (a i)) (modeComponentSign (l i) (a i)))
  let C (a : I → Fin 2) := ∏ i, modeComponentCoeff (isImag i) (a i)
  have hY (a : I → Fin 2) : Tendsto (Y a) cutoffFilter (𝓝 0) :=
    tendsto_physical_terminal_higher_mixedModeCumulant hm hδ hα hα₁ hA hc hstrength hBclamp hk₀ hCard
      e isNoise (fun i ↦ modeComponentSign (k i) (a i)) (fun i ↦ modeComponentSign (l i) (a i))
      φ W n q counterterm hReach hGap hTail
  have hSum : Tendsto (fun ε ↦ ∑ a : I → Fin 2, C a * Y a ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero,Finset.sum_const_zero] using tendsto_finset_sum (Finset.univ : Finset (I → Fin 2))
      (fun a _ ↦ (hY a).const_mul (C a))
  refine hSum.congr' ?_
  have hπT : Tendsto (fun ε ↦ 2 * Real.pi * terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2 * Real.pi)
  have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hGap,hπ,hSmall,self_mem_nhdsWithin] with ε hGap' hπ' hSmall' hε
  let r := terminalPhysicalRadius ε
  let hr := terminalPhysicalRadius_pos ε
  let ht := mul_pos hα (sq_pos_of_pos hr)
  obtain ⟨hLp,_,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα hr hBclamp hε
    (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) isNoise
    (by omega : 0 < Fintype.card I) hGap'
  letI : IsProbabilityMeasure (μ ε) := physicalScreeningProductLaw_isProbabilityMeasure P _ _
  have hV : ∀ᵐ p ∂μ ε, ∀ i f,
      unitTorusL2Conjugation (V ε i p f) = V ε i p (unitTorusL2Conjugation f) :=
    hGap'.mono fun p hp i f ↦ physicalMixedVZOperators_conjugation_commutes φ W hm hδ hr hBclamp
      strength ε (counterterm ε) (q ε) p (physicalMixedSlotChoice isNoise i) f hp
  exact (uvOrderedCumulant_physicalModeComponents_eq (P := μ ε) ht (V ε) k l isImag hV hLp).symm

end FixedMass
