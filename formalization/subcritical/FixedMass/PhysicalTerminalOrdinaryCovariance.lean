import FixedMass.PhysicalTerminalFourierDiagonal
import FixedMass.PhysicalVarianceFlow
import FixedMass.PhysicalMixedVZMoments

/-! Identification of the ordinary D₂ diagonal mass with the same
constant-mode covariance occurring in the physical variance flow. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOrdinaryCovariance_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem integral_physicalRelativeOrdinaryCumulant_eq_testedVariance
    {m δ α r B ε : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hr : 0 < r)
    (hB : 0 ≤ B) (hε : 0 < ε) (hr₁ : r ≤ 1) (hπr : 2*Real.pi*r ≤ 1) (hTime : 4*(α*r^2) ≤ 1)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (strength counterterm L : ℝ) {n : ℕ} (q : Fin n → ScreeningRadius) (e : Fin 2 × Bool ≃ Fin 4) :
    let μ := physicalScreeningProductLaw P L q
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hB strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)) q
    (∀ᵐ p ∂μ, physicalScreeningGapAt m hm hr δ (U.operator p)) →
    let ht := mul_pos hα (sq_pos_of_pos hr)
    let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hB strength ε counterterm q
    let X (p : Ω × (Fin n → UnitTorusCandidate)) := torusOperatorKernelCoeff (V 0 p) 0 0
    (∫ z, physicalRelativeCumulant μ ht (fun _ : Fin 2 ↦ V 0) e z) = physicalTestedCovariance μ X X := by
  intro μ U hGap ht V X
  let Z (_ : Fin 2) := V 0
  let b (_ : Fin 2) := false
  letI : IsProbabilityMeasure μ := physicalScreeningProductLaw_isProbabilityMeasure P L q
  obtain ⟨hLp,hI,_⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα hr hB hε hr₁ hπr hTime
    φ W strength counterterm L q b (by simp : 0 < Fintype.card (Fin 2)) hGap
  have hLp' (i : Fin 2) : MemLp (fun z : (UnitTorus × UnitTorus) × (Ω × (Fin n → UnitTorusCandidate)) ↦
      physicalHeatSmoothedKernel ht (Z i z.2) z.1) 2
      (((volume : Measure UnitTorus).prod volume).prod μ) := by
    simpa only [Fintype.card_fin,Nat.cast_ofNat] using hLp i
  have hS (a : UnitTorus) (z : Fin 2 × Bool → UnitTorus) :
      physicalHeatCumulant μ ht Z ((a + ·) ∘ z) = physicalHeatCumulant μ ht Z z :=
    physicalMixedVZCumulant_translate_slots ht φ W m (r^2) hm (pow_pos hr 2) hB hε
      strength counterterm L q (fun _ ↦ 0) z a
  change (∫ z, physicalRelativeCumulant μ ht Z e z) = physicalTestedCovariance μ X X
  rw [physicalRelativeCumulant_two_integral_eq_full μ ht Z e hI hS,
    integral_physicalHeatCumulant_two_eq_constant μ ht Z
      (physicalHeatCumulant_two_block_integrable_of_memLp ht Z hLp'), uvOrderedCumulant_two]
  rfl

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_ordinary_modeCovariance_of_varianceFlow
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
        ENNReal.ofReal (Real.exp (-(c * L * z ^ 2)))) (v : ℂ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε) 0
    let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (V ε p) 0 0
    let g (ε : ℝ) := coupling strength ε
    Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε) / (g ε : ℂ)^2) cutoffFilter (𝓝 v) →
    Tendsto (fun ε ↦ uvOrderedCumulant (μ ε)
      (fun i p ↦ (g ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V ε p) (k i) (l i))) cutoffFilter
      (𝓝 (v * if l 0+l 1 = k 0+k 1 then (1 : ℂ) else 0)) := by
  intro μ r hr V X g hVar
  let b (_ : Fin 2) := false
  obtain ⟨C,_hC,hMoment⟩ := exists_physical_terminal_relative_covariance_firstMoment_of_rough
    hm hδ hα hα₁ hA hc hstrength hBclamp hk₀ e b φ W n q counterterm hReach hGap hTail
  have h := tendsto_physical_terminal_modeCovariance_of_diagonalMass hm hδ hα hstrength hBclamp
    e b k l φ W n q counterterm hGap C (2*k₀+20) v hMoment
  have hMass : Tendsto (fun ε ↦
      (∫ z, physicalRelativeCumulant (μ ε) (mul_pos hα (sq_pos_of_pos (hr ε))) (fun _ : Fin 2 ↦ V ε) e z) /
        (g ε : ℂ)^2) cutoffFilter (𝓝 v) := by
    refine hVar.congr' ?_
    have hπT : Tendsto (fun ε ↦ 2 * Real.pi * terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
      simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2 * Real.pi)
    have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
    have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
    simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
    have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
    filter_upwards [hGap,hπ,hSmall,self_mem_nhdsWithin] with ε hGap' hπ' hSmall' hε
    have h' := integral_physicalRelativeOrdinaryCumulant_eq_testedVariance hm hδ hα (hr ε) hBclamp hε
      (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) (logCutoff ε) (q ε) e hGap'
    exact congrArg (fun z : ℂ ↦ z / (g ε : ℂ)^2) h'.symm
  simpa only [integral_torusCovarianceEndpointTest_diag] using h hMass

end FixedMass
