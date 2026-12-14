import FixedMass.PhysicalTerminalMixedModeRate

/-! The first absolute relative moment of the literal terminal covariance
has the extra factor (r) needed for diagonal replacement. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalMixedFirstMoment_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω : Type*} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]

set_option maxHeartbeats 1500000 in
theorem exists_physical_terminal_relative_covariance_firstMoment_of_rough
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4) (isNoise : Fin 2 → Bool)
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
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let μ := physicalScreeningProductLaw P L (q ε)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let V := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
        ∘ physicalMixedSlotChoice isNoise
      let F := physicalRelativeCumulant μ ht V e
      Integrable (fun z ↦ ‖F z‖ * ∑ j : Fin 3, ‖z j‖) ∧
      (∫ z, ‖F z‖ * ∑ j : Fin 3, ‖z j‖) ≤
        (coupling strength ε)^2 * (C * (finalRadius L * (1 + Real.log L)^(2*k₀+20))) := by
  obtain ⟨C,L₀,hC,_hL₀,hBound⟩ := exists_physicalRelativeMixedCumulant_weighted_polylog_of_rough
    (P := P) hm hδ hα hα₁ hA hc hstrength hk₀ (by simp : 2 ≤ Fintype.card (Fin 2)) e isNoise
  refine ⟨3*C,by positivity,?_⟩
  have hπT : Tendsto (fun ε ↦ 2 * Real.pi * terminalPhysicalRadius ε) cutoffFilter (𝓝 0) := by
    simpa only [mul_zero] using tendsto_terminalPhysicalRadius_zero.const_mul (2 * Real.pi)
  have hπ := hπT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hT := ((tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α).const_mul 4
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at hT
  have hSmall := hT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  have hgT : Tendsto (fun ε ↦ |coupling strength ε|) cutoffFilter (𝓝 0) := by
    simpa only [abs_zero] using (coupling_tendsto_real_cutoff_zero strength).abs
  have hg := hgT.eventually_le_const (by norm_num : (0 : ℝ) < 1)
  filter_upwards [hReach,hGap,hTail,tendsto_logCutoff_atTop.eventually_ge_atTop L₀,self_mem_nhdsWithin,
    hπ,hSmall,hg,terminalLogScale_eventually_eq] with ε hReach' hGap' hTail' hL hε hπ' hSmall' hg' hScale
  intro L r hr μ ht V F
  have hV (i : Fin 2) (f : UnitTorusL2) : Measurable (fun p ↦ V i p f) :=
    measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
      (physicalMixedSlotChoice isNoise i) f
  have hF := measurable_physicalRelativeCumulant μ ht V e hV
  obtain ⟨_,_,hWeight⟩ := exists_physicalMixedHeatSlots_memLp_of_gap hm hδ hα hr hBclamp hε
    (terminalPhysicalRadius_le_one ε) hπ' hSmall' φ W strength (counterterm ε) L (q ε) isNoise
    (by simp : 0 < Fintype.card (Fin 2)) hGap'
  obtain ⟨hI,hMoment⟩ := integral_firstRelativeMoment_le_weighted hr F hF (hWeight e)
  have h := hBound φ W hBclamp hε hr hL (terminalPhysicalRadius_le_one ε) hπ' hSmall'
    (counterterm ε) (q ε) hg' hReach' hGap' hTail'
  refine ⟨hI,hMoment.trans ((mul_le_mul_of_nonneg_left h (by positivity)).trans_eq ?_)⟩
  simp only [Fintype.card_fin,show (2 : ℕ)*2-4=0 by decide,pow_zero,mul_one,
    show (4 : ℕ)*3+8=20 by decide, ← Nat.add_assoc, sq_abs]
  have hrEq : r = finalRadius L := congrArg finalRadius hScale
  change (3 : ℝ) * r * (C * (1 + Real.log L)^(2*k₀+4*3+8) * (coupling strength ε)^2) = _
  rw [hrEq, show 2*k₀+4*3+8 = 2*k₀+20 by omega]
  generalize (1 + Real.log L)^(2*k₀+20) = a
  ring

end FixedMass
