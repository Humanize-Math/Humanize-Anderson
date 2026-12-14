import FixedMass.PhysicalTerminalMovingModeCovariance
import FixedMass.PhysicalTerminalCovarianceNativePairing
import FixedMass.PhysicalTerminalOriginalNoiseMoments
import FixedMass.PhysicalTerminalGapTestMoment

/-! The second cumulant of native low-mode sources and the same original
white-noise direction converges to the terminal covariance series. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalMovingSmoothCovariance_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem tendsto_physical_terminal_native_mixedLowPairing_second_of_masses
    {Ω J : Type*} [MeasurableSpace Ω] [Fintype J] {P : Measure Ω} [IsProbabilityMeasure P]
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hReach : ∀ᶠ ε in cutoffFilter,
      screeningScheduleInputReach (q ε) + ε*φ.radius ≤ A*terminalPhysicalRadius ε)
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
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      ∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (U.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c*L*z^2))))
    (F : J → C(UnitTorus, ℂ))
    (hF : ∀ j, ContDiff ℝ ∞ (fun x : Coordinates 4 ↦ F j (torusProjection4 1 x)))
    {n₀ : ℕ} (t : EuclideanSpace ℝ (Fin n₀)) (ordinary : ℂ) (mixed : ℝ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw P (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let g (ε : ℝ) := coupling strength ε
    let f j := torusInitialDataL2 (F j)
    let u (ε : ℝ) (j : J) := bareGreen m hm (terminalLowProjection ((r ε)^2) (f j))
    let a (j : J) (i : Grid 4) := (torusOperatorFourierBasis 1).repr (bareGreen m hm (f j)) i
    let b (i : Grid 4 × Grid 4) := ∑ j, conj (a j i.1)*a j i.2
    let w := physicalTerminalNativeModeWeight b t
    let tests := physicalTerminalNativeModeTest (n := n₀)
    let ℓ := ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ (canonicalTerminalNoiseDirectionTest t)
    let H (a : Fin 2 → PhysicalTerminalNativeMode n₀) (b : Fin 2 → Fin 2) :=
      physicalTerminalModeCovarianceLimit ordinary mixed
        (tests (a 0)).species (tests (a 1)).species (fun i ↦ (physicalFourierSignArray tests a b i).1)
        (fun i ↦ (physicalFourierSignArray tests a b i).2)
    let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (V ε 0 p) 0 0
    let R (ε : ℝ) := physicalRelativeCumulant (μ ε) (pow_pos (hr ε) 2) (V ε) e
    Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε) / (g ε : ℂ)^2) cutoffFilter (𝓝 ordinary) →
    Tendsto (fun ε ↦ ((∫ z, R ε z) / (g ε : ℂ)^2).re) cutoffFilter (𝓝 mixed) →
    Tendsto (fun ε ↦ realTestedCumulant (μ ε)
      (fun p ↦ (∑ j, ((g ε : ℂ)⁻¹ * ⟪u ε j,V ε 0 p (u ε j)⟫_ℂ).re) + W.evaluate ℓ p.1) 2) cutoffFilter
      (𝓝 (∑' z, physicalFourierCovarianceSummand tests w H z).re) := by
  classical
  intro μ r hr V g f u a b w tests ℓ H X R hOrd hMixed
  letI : ∀ ε, IsProbabilityMeasure (μ ε) := fun ε ↦ physicalScreeningProductLaw_isProbabilityMeasure P _ _
  let s (ε : ℝ) := physicalTerminalNativeModeSupport n₀ (pow_pos (hr ε) 2)
  letI : ∀ ε, Inhabited ↥(s ε) := fun ε ↦ ⟨⟨(physicalTerminalNativeModeSupport_nonempty n₀ (pow_pos (hr ε) 2)).choose,
    (physicalTerminalNativeModeSupport_nonempty n₀ (pow_pos (hr ε) 2)).choose_spec⟩⟩
  have hCover (j : PhysicalTerminalNativeMode n₀) : ∀ᶠ ε in cutoffFilter, j ∈ s ε := by
    rcases j with p | j
    · filter_upwards [eventually_subset_terminalLowModes ({p.1.1,p.1.2} : Finset (Grid 4))] with ε h
      apply Finset.inl_mem_disjSum.mpr
      exact Finset.mem_product.mpr ⟨Finset.mem_product.mpr ⟨h (by simp),h (by simp)⟩,Finset.mem_univ _⟩
    · exact Eventually.of_forall fun _ ↦ Finset.inr_mem_disjSum.mpr (Finset.mem_univ _)
  let fixedModes := (Finset.univ : Finset (Fin n₀)).image (fun j ↦ (canonicalTerminalNoiseMode j.val).1)
  have hLow : ∀ᶠ ε in cutoffFilter, ∀ j ∈ s ε,
      (tests j).leftMode ∈ terminalLowModes (pow_pos (hr ε) 2) ∧ (tests j).rightMode ∈ terminalLowModes (pow_pos (hr ε) 2) := by
    filter_upwards [eventually_subset_terminalLowModes fixedModes] with ε hFixed
    intro j hj
    rcases j with p | j
    · have h := Finset.inl_mem_disjSum.mp hj
      exact Finset.mem_product.mp (Finset.mem_product.mp h).1
    · have h0 := (mem_terminalLowModes (pow_pos (hr ε) 2) 0).2 (by simp [squareSum,periodicFrequency,gridPoint])
      exact ⟨h0,hFixed (Finset.mem_image_of_mem _ (Finset.mem_univ _))⟩
  have hSum := physicalTerminalNativeModeWeight_summable b t (summable_native_green_weighted_coefficients hm F hF)
  have hMoving := tendsto_physical_terminal_movingModeObservation_second_of_masses hm hδ hα hα₁ hA hc hstrength
    hBclamp hk₀ e φ W n q counterterm hReach hGap hTail s tests w hCover hLow hSum ordinary mixed hOrd hMixed
  let T := canonicalTerminalNoiseDirectionTest t
  let Y (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) :=
    ∑ j, ((g ε : ℂ)⁻¹ * ⟪u ε j,V ε 0 p (u ε j)⟫_ℂ).re
  have hApprox : Tendsto (fun ε ↦ realTestedCumulant (μ ε)
      (fun p ↦ Y ε p + ∫ x, T x*(φ.sample W ε p.1 x).re) 2) cutoffFilter
      (𝓝 (∑' z, physicalFourierCovarianceSummand tests w H z).re) := by
    apply hMoving.congr'
    filter_upwards [coupling_eventually_pos_real_cutoff hstrength] with ε hg
    apply congrArg (fun G ↦ realTestedCumulant (μ ε) G 2)
    funext p
    rw [physicalTerminalNativeModeObservation_eq hm (pow_pos (hr ε) 2) (V ε) (g ε) f t p]
    rw [integral_canonicalTerminalNoiseDirectionTest_eq_modeObservation φ W ε hg.ne' t p.1]
    rfl
  obtain ⟨K,hK⟩ := exists_lipschitzWith_canonicalTerminalNoiseDirectionTest t
  let B₀ := ∑ j, ((1+δ⁻¹)*(1+m⁻¹)^2)*strength⁻¹*‖f j‖^2
  have hB₀ : 0 ≤ B₀ := Finset.sum_nonneg fun _ _ ↦ by positivity
  have hGapBound := eventually_physical_terminal_normalized_low_pairing_ae_bound hm hδ hstrength hBclamp
    φ W n q counterterm hGap
  have hBY : ∀ᶠ ε in cutoffFilter, ∀ᵐ p ∂μ ε, |Y ε p| ≤ B₀*logCutoff ε := by
    filter_upwards [hGapBound] with ε hE
    filter_upwards [hE] with p hp
    unfold Y B₀
    rw [Finset.sum_mul]
    exact (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ hp (f j))
  have hYm (ε : ℝ) : Measurable (Y ε) :=
    Finset.measurable_sum _ fun j _ ↦ Complex.continuous_re.measurable.comp
      ((measurable_kernelPair
        (fun v ↦ measurable_physicalMixedVZOperators_apply φ W hm (pow_pos (hr ε) 2) hBclamp
          strength ε (counterterm ε) (q ε) 0 v) (u ε j) (u ε j)).const_mul _)
  have hPres (ε : ℝ) : MeasurePreserving (Prod.fst : Ω × (Fin (n ε) → UnitTorusCandidate) → Ω) (μ ε) P := by
    let ν (i : Fin (n ε)) := poissonCandidates unitTorusMarkedCentreLaw ((q ε i).poissonRate (logCutoff ε))
    letI : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
    refine ⟨measurable_fst,?_⟩
    change (P.prod (Measure.pi ν)).map Prod.fst = P
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  have hDiff := tendsto_testedCumulant_mollified_actual_noise_test_sub_original_varying_measure
    φ W μ (fun _ ↦ Prod.fst) hPres T hK 2 (by omega) Y hYm hB₀ 1
    (by simpa only [pow_one] using hBY)
  change Tendsto (fun ε ↦ realTestedCumulant (μ ε) (fun p ↦ Y ε p+W.evaluate ℓ p.1) 2) cutoffFilter _
  simpa only [sub_sub_cancel,sub_zero] using hApprox.sub hDiff

end
end FixedMass
