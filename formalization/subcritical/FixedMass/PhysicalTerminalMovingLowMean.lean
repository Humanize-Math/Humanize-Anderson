import FixedMass.PhysicalTerminalLowMeanLimit
import FixedMass.PhysicalTerminalGapTestMoment

/-! The tuned weighted terminal mean controls the literal first
cumulant of every finite collection of low-mode sources. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingLowMean_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 1500000 in
theorem tendsto_physical_terminal_native_mixedLowPairing_firstCumulant
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α strength Bclamp : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (f : J → UnitTorusL2) (ℓ : RealTorusL2) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let ht (ε : ℝ) := mul_pos hα (sq_pos_of_pos (hr ε))
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let E (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (V ε 0 p) 0 0
    let A (ε : ℝ) (x : UnitTorus) := (∫ p, physicalHeatSmoothedKernel (ht ε) (V ε 0 p) (0,x) ∂μ ε).re
    let g (ε : ℝ) := coupling strength ε
    let u (ε : ℝ) (j : J) := bareGreen m hm (terminalLowProjection ((r ε)^2) (f j))
    (∀ᶠ ε in cutoffFilter, (∫ p, E ε p ∂μ ε).re = 0) →
    (∀ᶠ ε in cutoffFilter, Integrable (fun x ↦ |A ε x| * ‖x‖^2)) →
    Tendsto (fun ε ↦ (∫ x, |A ε x| * ‖x‖^2) / g ε) cutoffFilter (𝓝 0) →
    Tendsto (fun ε ↦ realTestedCumulant (μ ε)
      (fun p ↦ (∑ j, ((g ε : ℂ)⁻¹ * ⟪u ε j,V ε 0 p (u ε j)⟫_ℂ).re) + W.evaluate ℓ p.1) 1) cutoffFilter (𝓝 0) := by
  classical
  intro μ r hr ht V E A g u hZero hAI hDecay
  let Z (ε : ℝ) (j : J) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) :=
    ((g ε : ℂ)⁻¹ * ⟪u ε j,V ε 0 p (u ε j)⟫_ℂ).re
  have hLim (j : J) : Tendsto (fun ε ↦ (∫ p, ((g ε : ℂ)⁻¹ * ⟪u ε j,V ε 0 p (u ε j)⟫_ℂ) ∂μ ε).re)
      cutoffFilter (𝓝 0) := by
    have h := tendsto_physical_terminal_normalized_lowMean_of_weighted hm hδ hα hstrength hBclamp
      φ W n q counterterm hGap (f j) hZero hAI hDecay
    have h' := Complex.continuous_re.continuousAt.tendsto.comp h
    simpa only [Complex.zero_re,Function.comp_apply] using h'
  have hSum := tendsto_finset_sum (Finset.univ : Finset J) (fun j _ ↦ hLim j)
  simp only [Finset.sum_const_zero] at hSum
  apply hSum.congr'
  filter_upwards [hGap, coupling_eventually_pos_real_cutoff hstrength] with ε hGap' hg
  let ν (i : Fin (n ε)) := poissonCandidates unitTorusMarkedCentreLaw ((q ε i).poissonRate (logCutoff ε))
  letI : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
  have hMP : MeasurePreserving (Prod.fst : Ω × (Fin (n ε) → UnitTorusCandidate) → Ω) (μ ε) P := by
    refine ⟨measurable_fst,?_⟩
    change (P.prod (Measure.pi ν)).map Prod.fst = P
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hNI : Integrable (fun p : Ω × (Fin (n ε) → UnitTorusCandidate) ↦ W.evaluate ℓ p.1) (μ ε) := by
    apply (integrable_map_measure (W.measurable_evaluate ℓ).aestronglyMeasurable hMP.measurable.aemeasurable).mp
    rw [hMP.map_eq]
    exact (whiteNoise_terminal_memLp_two W ℓ).integrable (by norm_num)
  have hN : (∫ p : Ω × (Fin (n ε) → UnitTorusCandidate), W.evaluate ℓ p.1 ∂μ ε) = 0 := by
    have h := integral_map hMP.measurable.aemeasurable (by rw [hMP.map_eq]; exact (W.measurable_evaluate ℓ).aestronglyMeasurable)
    rw [hMP.map_eq,whiteNoise_terminalMean_eq_zero W ℓ] at h
    exact h.symm
  have hVm (f : UnitTorusL2) : Measurable (fun p ↦ V ε 0 p f) :=
    measurable_physicalMixedVZOperators_apply φ W hm (pow_pos (hr ε) 2) hBclamp strength ε (counterterm ε) (q ε) 0 f
  have hI (j : J) : Integrable (fun p ↦ (g ε : ℂ)⁻¹ * ⟪u ε j,V ε 0 p (u ε j)⟫_ℂ) (μ ε) := by
    let U := physicalScreeningOnProduct m hm
      (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
    let f' := terminalLowProjection ((r ε)^2) (f j)
    let B := ((1+δ⁻¹)*(1+m⁻¹)^2)*((r ε)^2)⁻¹*‖f'‖^2
    letI : IsProbabilityMeasure (μ ε) := physicalScreeningProductLaw_isProbabilityMeasure P _ _
    refine (integrable_const ((g ε)⁻¹*B)).mono'
      ((measurable_kernelPair hVm (u ε j) (u ε j)).const_mul _).aestronglyMeasurable ?_
    filter_upwards [hGap'] with p hp
    have h := norm_effectivePotential_greenPairing_le_of_screeningGap hm (pow_pos (hr ε) 2)
      (pow_le_one₀ (hr ε).le (terminalPhysicalRadius_le_one ε)) hδ (U.operator p) (U.operator_inner_symmetric p) hp f'
    rw [norm_mul,norm_inv,Complex.norm_real,Real.norm_of_nonneg hg.le]
    exact mul_le_mul_of_nonneg_left h (inv_nonneg.mpr hg.le)
  have hIZ (j : J) : Integrable (Z ε j) (μ ε) := (hI j).re
  rw [realTestedCumulant_one]
  change _ = ∫ p, (∑ j, Z ε j p)+W.evaluate ℓ p.1 ∂μ ε
  rw [integral_add (integrable_finset_sum _ (fun j _ ↦ hIZ j)) hNI,hN,add_zero,integral_finset_sum _ (fun j _ ↦ hIZ j)]
  exact Finset.sum_congr rfl fun j _ ↦ (integral_re (hI j)).symm

end
end FixedMass
