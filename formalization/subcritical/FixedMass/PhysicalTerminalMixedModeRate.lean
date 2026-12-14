import FixedMass.PhysicalMixedModeCumulantBound
import FixedMass.PhysicalTerminalRough
import FixedMass.QuadraticTightnessCovarianceLocalization

/-! Fixed Fourier cumulants and the first relative moment at the
manuscript terminal scale. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalMixedModeRate_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

variable {Ω I : Type*} [MeasurableSpace Ω] [Fintype I] {P : Measure Ω}
  [IsProbabilityMeasure P]

private theorem continuous_torusHeatSymbol_time (k : Grid 4) :
    Continuous (fun t : ℝ ↦ torusHeatSymbol 1 t k) :=
  Complex.continuous_exp.comp (Complex.continuous_ofReal.comp
    (continuous_id.mul (continuous_const : Continuous (fun _ : ℝ ↦ squareSum (periodicFrequency 1 k))))).neg

private theorem tendsto_inverse_torusHeatModes_one (α : ℝ) (k l : I → Grid 4) :
    Tendsto (fun ε ↦
      ‖(∏ i, conj (torusHeatSymbol 1 (α*(terminalPhysicalRadius ε)^2) (k i)) *
        torusHeatSymbol 1 (α*(terminalPhysicalRadius ε)^2) (l i))⁻¹‖) cutoffFilter (𝓝 1) := by
  let F (t : ℝ) := ∏ i, conj (torusHeatSymbol 1 t (k i)) * torusHeatSymbol 1 t (l i)
  have hF : Continuous F := continuous_finset_prod _ fun i _ ↦
    (Complex.continuous_conj.comp (continuous_torusHeatSymbol_time (k i))).mul
      (continuous_torusHeatSymbol_time (l i))
  have hF₀ : F 0 = 1 := by simp [F,torusHeatSymbol]
  have ht := (tendsto_terminalPhysicalRadius_zero.pow 2).const_mul α
  simp only [zero_pow (by decide : (2 : ℕ) ≠ 0),mul_zero] at ht
  have h := (hF.continuousAt.tendsto.comp ht)
  rw [hF₀] at h
  have h' := (h.inv₀ one_ne_zero).norm
  simpa only [F, Function.comp_apply, inv_one, norm_one] using h'

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_higher_mixedModeCumulant
    {m δ α A c strength Bclamp : ℝ} {ell k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀) (hCard : 3 ≤ Fintype.card I)
    (e : I × Bool ≃ Fin (ell + 1)) (isNoise : I → Bool) (k l : I → Grid 4)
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
        (fun i p ↦ (coupling strength ε : ℂ)⁻¹ * torusOperatorKernelCoeff (V i p) (k i) (l i)))
      cutoffFilter (𝓝 0) := by
  obtain ⟨C,L₀,hC,_hL₀,hBound⟩ := exists_normalized_physicalMixedModeCumulant_polylog_of_rough
    (P := P) hm hδ hα hα₁ hA hc hstrength hk₀ (by omega : 2 ≤ Fintype.card I) e isNoise
  let d := Fintype.card I * k₀ + 4 * ell + 8
  have hRadius := tendsto_terminalHigherCumulant_error (Fintype.card I) d hCard C
  have hR : Tendsto (fun ε ↦ C * (1 + Real.log (logCutoff ε))^d *
      (terminalPhysicalRadius ε)^(2*Fintype.card I-4)) cutoffFilter (𝓝 0) := by
    refine hRadius.congr' ?_
    filter_upwards [terminalLogScale_eventually_eq] with ε hε
    rw [terminalPhysicalRadius,hε]
    ac_rfl
  have h := (tendsto_inverse_torusHeatModes_one α k l).mul hR
  rw [mul_zero] at h
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ ↦ norm_nonneg _) ?_ h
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
    hπ,hSmall,hg] with ε hReach' hGap' hTail' hL hε hπ' hSmall' hg'
  exact hBound φ W hBclamp hε (terminalPhysicalRadius_pos ε) hL (terminalPhysicalRadius_le_one ε)
    hπ' hSmall' (counterterm ε) (q ε) hg' hReach' hGap' hTail' k l

end FixedMass
