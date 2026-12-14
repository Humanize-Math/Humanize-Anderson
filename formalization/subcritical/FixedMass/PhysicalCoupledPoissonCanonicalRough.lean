import FixedMass.PhysicalCoupledPoissonCanonicalLimit
import FixedMass.PhysicalCoupledPoissonOperatorIdentity
import FixedMass.PhysicalCoupledPoissonCentered

/-! The terminal rough and Poisson comparison arguments use the same
operator, geometric width, and marked supply. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonCanonicalRough_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_canonical_rough_input_with_screening_comparison_uniform_rate
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    {m δ strength a ν γ α : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hγ : 0 < γ)
    (hα : 0 < α) (hαmax : α ≤ 1/2) {k : ℕ} (hk : 1 ≤ k)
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
      ∃ rough : CanonicalTerminalRoughInput (Q : Measure _) m hm strength,
      let data := rough.operator
      (∀ ε p, data.U ε p = (physicalScreeningOnProduct m hm (U ε) (q ε)).operator (p.1,p.2 ε)) ∧
      (∀ f : UnitTorusRapidCoefficientSpace,
        Tendsto (fun ε ↦ canonicalOriginalDiagonalComplexPhase Q V φ m hm strength counterterm f ε -
          data.nonrealPhase g Finset.univ (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
            (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) cutoffFilter (𝓝 0)) ∧
      (∀ {n : ℕ} (t : EuclideanSpace ℝ (Fin n)), (∀ i, 0 ≤ t i) →
        Tendsto (fun ε ↦ canonicalOriginalComplexPhase Q V V' hV φ m hm strength counterterm t ε -
          data.nonrealPhase g Finset.univ (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
            (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε) cutoffFilter (𝓝 0)) := by
  obtain ⟨Bphase,hBphase,Bclip,hBC,hCompare⟩ :=
    exists_canonical_screening_comparison_tendsto P φ W W' hind hm hδ hδSmall hStrength ha haδ hγ hBudget
  have hδGap : 3*δ ≤ 2 := by linarith
  obtain ⟨Bgap,hBgap,hGap⟩ := exists_physicalScreeningOnProduct_terminal_gap_width_ge hm hδ hδGap
  let Bscreen₀ := max Bphase Bgap
  refine ⟨Bscreen₀,hBphase.trans_le (le_max_left _ _),Bclip,hBC,?_⟩
  intro cRough hcRough Bscreen D c hD₀ hc hScreen hD hDsmall counterterm hC N q U g π Q V V' hV hRare hTail
  have hBgap' : Bgap ≤ Bscreen := (le_max_right _ _).trans hScreen
  have hGap' : ∀ᶠ ε in cutoffFilter, ∀ᵐ p ∂physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (q ε),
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
    exact hGap hBgap' (P : Measure Ω) (terminalLogScale ε) (terminalMicroscopicRadius_pos hc ε) ha hFine haδ
      (terminalPhysicalRadius_le_one ε) hSmall hWidth (U ε) hInit
  let rough := canonicalTerminalRoughInput_of_physical_origin_tail (P : Measure Ω) φ W hm hStrength hα hαmax
    hδ hcRough hk hD₀ counterterm q hGap' hTail
  have hU (ε : ℝ) (p : Ω × (∀ e, Fin (N e) → UnitTorusCandidate)) :
      rough.operator.U ε p = (physicalScreeningOnProduct m hm (U ε) (q ε)).operator (p.1,p.2 ε) :=
    canonicalTerminalRoughInput_of_physical_origin_tail_operator_eq (P : Measure Ω) φ W hm hStrength
      hα hαmax hδ hcRough hk hD₀ counterterm q hGap' hTail ε p
  refine ⟨rough,hU,?_⟩
  exact hCompare hD₀ hc ((le_max_left _ _).trans hScreen) hD hDsmall counterterm hC hRare
    rough.operator (Eventually.of_forall hU)

set_option maxHeartbeats 2300000 in
theorem exists_canonical_rough_input_with_screening_comparison
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    {m δ strength a ν γ α cRough : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hγ : 0 < γ)
    (hα : 0 < α) (hαmax : α ≤ 1/2) (hcRough : 0 < cRough) {k : ℕ} (hk : 1 ≤ k)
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
      ∃ rough : CanonicalTerminalRoughInput (Q : Measure _) m hm strength,
      let data := rough.operator
      (∀ ε p, data.U ε p = (physicalScreeningOnProduct m hm (U ε) (q ε)).operator (p.1,p.2 ε)) ∧
      (∀ f : UnitTorusRapidCoefficientSpace,
        Tendsto (fun ε ↦ canonicalOriginalDiagonalComplexPhase Q V φ m hm strength counterterm f ε -
          data.nonrealPhase g Finset.univ (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
            (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) cutoffFilter (𝓝 0)) ∧
      (∀ {n : ℕ} (t : EuclideanSpace ℝ (Fin n)), (∀ i, 0 ≤ t i) →
        Tendsto (fun ε ↦ canonicalOriginalComplexPhase Q V V' hV φ m hm strength counterterm t ε -
          data.nonrealPhase g Finset.univ (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
            (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε) cutoffFilter (𝓝 0)) := by
  obtain ⟨B,hB,D,hD,h⟩ :=
    exists_canonical_rough_input_with_screening_comparison_uniform_rate P φ W W' hind
      hm hδ hδSmall hStrength ha haδ hγ hα hαmax hk hBudget
  exact ⟨B,hB,D,hD,h hcRough⟩

end
end FixedMass
