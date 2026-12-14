import FixedMass.PhysicalTerminalCanonicalMassMean
import FixedMass.PhysicalTerminalGeometricReach
import FixedMass.PhysicalCoupledPoissonCanonicalLawPullback

/-! The centered native strong law with the physical screening
comparison and both boundaries constructed from the same operator. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonMassMeanStrongLaw_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_canonicalNativeStrongLaw_of_geometric_terminal_masses_and_weighted_mean_uniform_rate
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    {m δ strength a ν γ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (hcrit : strength < lambdaCritical) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hγ : 0 < γ)
    (hα : 0 < α) (hαmax : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k)
    (e : Fin 2 × Bool ≃ Fin 4)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t) :
    ∃ Bscreen₀ > 0, ∃ Bclip > 0,
      ∀ {cRough : ℝ}, 0 < cRough →
      ∀ {Bscreen D c : ℝ} (hD₀ : 0 ≤ D) (hc : 0 < c), Bscreen₀ ≤ Bscreen → Bclip ≤ D → D*c^2 ≤ 1/8 →
      ∀ (counterterm : ℝ → ℝ), (∀ᶠ ε in cutoffFilter, |counterterm ε| * (c*ε)^2 ≤ 1/8) →
      let N (ε : ℝ) := screeningCount (terminalMicroscopicRadius c ε) a (terminalPhysicalRadius ε)
      let q (ε : ℝ) : Fin (N ε) → ScreeningRadius := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
        (terminalMicroscopicRadius_pos hc ε) ha Bscreen δ
      let U (ε : ℝ) := clampedScreeningInitial hD₀ strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
      let g (ε : ℝ) := coupling strength ε
      let π := measurePreserving_screeningSupply_original terminalLogScale q (P : Measure Ω)
      let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply terminalLogScale q),inferInstance⟩
      let V := W.pullback π
      let V' := W'.pullback π
      let hV : ∀ f g, IndepFun (V.evaluate f) (V'.evaluate g) (Q : Measure _) :=
        fun f g ↦ W.indepFun_evaluate_pullback W' π (hind f g)
      (∀ᶠ ε in cutoffFilter, ∀ i : Fin (N ε),
        physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (physicalStagePrefix (q ε) i ∘ Fin.castSucc)
          {p | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm (U ε)
            (physicalStagePrefix (q ε) i ∘ Fin.castSucc)) p 0 < 5*(q ε i).delta} ≤
          ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q ε i).radius))*terminalLogScale ε))) →
      (∀ᶠ ε in cutoffFilter,
        let μ := physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (q ε)
        let S := physicalScreeningOnProduct m hm (U ε) (q ε)
        let r := terminalPhysicalRadius ε
        let τ := r^2
        let z := roughThreshold strength (terminalLogScale ε) k
        let hτ := sq_pos_of_pos (terminalPhysicalRadius_pos ε)
        let K := cutoffGreen m τ hm hτ
        let V p := effectivePotential K (S.operator p)
        μ (physicalRoughKernelGood (mul_pos hα hτ) r z V 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(cRough*terminalLogScale ε*z^2)))) →
      physicalTerminalCovarianceMassData (strength := strength) P hm hD₀ e φ W N q counterterm →
      physicalTerminalWeightedMeanData (strength := strength) P hm hα hD₀ φ W N q counterterm →
      let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
      letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
      letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
      PAM4D.ConvergesInLaw P cutoffFilter
        (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp (M.measurable_observed counterterm ε))
        (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) := by
  obtain ⟨Bscreen₀,hBS,Bclip,hBC,hBuild⟩ :=
    exists_canonical_rough_input_with_screening_comparison_uniform_rate P φ W W' hind hm hδ hδSmall hStrength
      ha haδ hγ hα hαmax hk hBudget
  have hδGap : 3*δ ≤ 2 := by linarith
  obtain ⟨Bgap,hBgap,hBuildGap⟩ := exists_physicalScreeningOnProduct_terminal_gap_width_ge hm hδ hδGap
  let B₀ := max Bscreen₀ Bgap
  have hB₀ : 0 < B₀ := hBS.trans_le (le_max_left _ _)
  refine ⟨B₀,hB₀,Bclip,hBC,?_⟩
  intro cRough hcRough Bscreen D c hD₀ hc hScreen hD hDsmall counterterm hC N q U g π Q V V' hV hRare hTail hMass hMean M
  have hS : Bscreen₀ ≤ Bscreen := (le_max_left _ _).trans hScreen
  have hBgap' : Bgap ≤ Bscreen := (le_max_right _ _).trans hScreen
  have hBscreen : 0 ≤ Bscreen := hB₀.le.trans hScreen
  obtain ⟨rough,hU,hDiag,hMixed⟩ := hBuild hcRough hD₀ hc hS hD hDsmall counterterm hC hRare hTail
  have hGap : ∀ᶠ ε in cutoffFilter, ∀ᵐ p ∂physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε),
      physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ
        ((physicalScreeningOnProduct m hm (U ε) (q ε)).operator p) := by
    have hWidth' (b : ℝ) : ∀ᶠ ε in cutoffFilter, b*terminalPhysicalRadius ε ≤ 1 := by
      have h := tendsto_terminalPhysicalRadius_zero.const_mul b
      exact (h.eventually (Iio_mem_nhds (show b*0 < 1 by simp))).mono fun _ he ↦ he.le
    filter_upwards [hC,eventually_terminalMicroscopicRadius_le c,hWidth' (2*Real.pi),
      hWidth' Bscreen,self_mem_nhdsWithin (s := Ioi (0 : ℝ))]
      with ε hCε hFine hSmall hWidth hε
    change 0 < ε at hε
    have hInit (ω : Ω) : physicalScreeningGapAt m hm (terminalMicroscopicRadius_pos hc ε) (3*δ) ((U ε).operator ω) := by
      have h := physicalScreeningGapAt_of_initial_clamp (strength := strength) hm hD₀ hε hc hδSmall hDsmall hCε
        (φ.sample W ε ω)
      simp only [physicalScreeningGapAt,terminalMicroscopicRadius,if_pos hε] at ⊢ h
      rw [clampedScreeningInitial_operator_eq]
      exact h
    exact hBuildGap hBgap' (P : Measure Ω) (logCutoff ε) (terminalMicroscopicRadius_pos hc ε) ha hFine haδ
      (terminalPhysicalRadius_le_one ε) hSmall hWidth (U ε) hInit
  let A := (5/2)*Bscreen*(a/(a-1))+φ.radius/c
  have hA : 0 ≤ A := by
    have ha₀ : 0 ≤ a := by linarith
    have ha₁ : 0 ≤ a-1 := by linarith
    exact add_nonneg (mul_nonneg (mul_nonneg (by norm_num) hBscreen) (div_nonneg ha₀ ha₁))
      (div_nonneg φ.radius_nonneg hc.le)
  have hReach : ∀ᶠ ε in cutoffFilter, screeningScheduleInputReach (q ε)+ε*φ.radius ≤ A*terminalPhysicalRadius ε :=
    (eventually_terminal_geometric_reach_count (δ := δ) φ ha hc hBscreen).mono fun _ h ↦ h.1
  have hTail' : ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let μ := physicalScreeningProductLaw (P : Measure Ω) L (q ε)
      let S := physicalScreeningOnProduct m hm (U ε) (q ε)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k
      ∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (S.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(cRough*L*z^2))) := by
    filter_upwards [hTail,terminalLogScale_eventually_eq,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hT hL hε
    intro L r hr μ S K ht z x
    have hEq := measure_physicalRoughKernelGood_eq_origin (P : Measure Ω) φ W m (r^2) hm (pow_pos hr 2)
      (z := z) hD₀ hε ht hr strength (counterterm ε) L (q ε) x
    change μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (S.operator p)) x)ᶜ =
      μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (S.operator p)) 0)ᶜ at hEq
    rw [hEq]
    simpa only [hL] using hT
  obtain ⟨hDC,hMC⟩ := canonicalTerminalFirstSecond_of_physical_masses_and_weighted_mean P hm hδ hα
    (hαmax.trans (by norm_num)) hA hcRough hStrength hD₀ hk e φ W W' hind N q counterterm
    hReach hGap hTail' hMass hMean rough (Eventually.of_forall hU)
  have hContinuation : CanonicalPhaseContinuationInputs (p := Q) (strength := strength) hm φ V V' hV counterterm :=
    canonicalTerminalPhaseContinuation_of_physical_first_second P hm hδ hα (hαmax.trans (by norm_num)) hA hcRough hStrength
      hD₀ hk φ W W' hind N q counterterm hReach hGap hTail' rough (Eventually.of_forall hU) hDiag hMixed hDC hMC
  have hLaw := canonicalNativeStrongLaw_tendsto_of_phase_continuation (p := Q) hm φ V V' hV hStrength hcrit counterterm
    hContinuation
  exact canonicalNativeStrongLaw_of_measurePreserving_pullback P Q π W W' hind φ m hm strength counterterm hLaw

set_option maxHeartbeats 2300000 in
theorem exists_canonicalNativeStrongLaw_of_geometric_terminal_masses_and_weighted_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    {m δ strength a ν γ α cRough : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (hcrit : strength < lambdaCritical) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hγ : 0 < γ)
    (hα : 0 < α) (hαmax : α ≤ 1/2) (hcRough : 0 < cRough) {k : ℕ} (hk : 1 ≤ k)
    (e : Fin 2 × Bool ≃ Fin 4)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t) :
    ∃ Bscreen₀ > 0, ∃ Bclip > 0,
      ∀ {Bscreen D c : ℝ} (hD₀ : 0 ≤ D) (hc : 0 < c), Bscreen₀ ≤ Bscreen → Bclip ≤ D → D*c^2 ≤ 1/8 →
      ∀ (counterterm : ℝ → ℝ), (∀ᶠ ε in cutoffFilter, |counterterm ε| * (c*ε)^2 ≤ 1/8) →
      let N (ε : ℝ) := screeningCount (terminalMicroscopicRadius c ε) a (terminalPhysicalRadius ε)
      let q (ε : ℝ) : Fin (N ε) → ScreeningRadius := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
        (terminalMicroscopicRadius_pos hc ε) ha Bscreen δ
      let U (ε : ℝ) := clampedScreeningInitial hD₀ strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
      let g (ε : ℝ) := coupling strength ε
      let π := measurePreserving_screeningSupply_original terminalLogScale q (P : Measure Ω)
      let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply terminalLogScale q),inferInstance⟩
      let V := W.pullback π
      let V' := W'.pullback π
      let hV : ∀ f g, IndepFun (V.evaluate f) (V'.evaluate g) (Q : Measure _) :=
        fun f g ↦ W.indepFun_evaluate_pullback W' π (hind f g)
      (∀ᶠ ε in cutoffFilter, ∀ i : Fin (N ε),
        physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (physicalStagePrefix (q ε) i ∘ Fin.castSucc)
          {p | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm (U ε)
            (physicalStagePrefix (q ε) i ∘ Fin.castSucc)) p 0 < 5*(q ε i).delta} ≤
          ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q ε i).radius))*terminalLogScale ε))) →
      (∀ᶠ ε in cutoffFilter,
        let μ := physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (q ε)
        let S := physicalScreeningOnProduct m hm (U ε) (q ε)
        let r := terminalPhysicalRadius ε
        let τ := r^2
        let z := roughThreshold strength (terminalLogScale ε) k
        let hτ := sq_pos_of_pos (terminalPhysicalRadius_pos ε)
        let K := cutoffGreen m τ hm hτ
        let V p := effectivePotential K (S.operator p)
        μ (physicalRoughKernelGood (mul_pos hα hτ) r z V 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(cRough*terminalLogScale ε*z^2)))) →
      physicalTerminalCovarianceMassData (strength := strength) P hm hD₀ e φ W N q counterterm →
      physicalTerminalWeightedMeanData (strength := strength) P hm hα hD₀ φ W N q counterterm →
      let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
      letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
      letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
      PAM4D.ConvergesInLaw P cutoffFilter
        (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp (M.measurable_observed counterterm ε))
        (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) := by
  obtain ⟨B,hB,D,hD,h⟩ :=
    exists_canonicalNativeStrongLaw_of_geometric_terminal_masses_and_weighted_mean_uniform_rate P φ W W' hind
      hm hδ hδSmall hStrength hcrit ha haδ hγ hα hαmax hk e hBudget
  exact ⟨B,hB,D,hD,h hcRough⟩

end
end FixedMass

