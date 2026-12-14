import FixedMass.PhysicalCoupledPoissonTerminalLimit
import FixedMass.PhysicalCoupledPoissonCentered

/-! The canonical mixed characteristic-function comparison on the
same supply as the terminal operator. Width and clipping thresholds
are shared by every finite-dimensional test. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonCanonicalLimit_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_canonical_screening_comparison_tendsto
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    {m δ strength a ν γ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hγ : 0 < γ)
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
      ∀ (data : TerminalOperatorInput (Q : Measure _) cutoffFilter m hm),
      (∀ᶠ ε in cutoffFilter, ∀ p,
        data.U ε p = (physicalScreeningOnProduct m hm (U ε) (q ε)).operator (p.1,p.2 ε)) →
      (∀ f : UnitTorusRapidCoefficientSpace,
        Tendsto (fun ε ↦ canonicalOriginalDiagonalComplexPhase Q V φ m hm strength counterterm f ε -
          data.nonrealPhase g Finset.univ (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
            (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) cutoffFilter (𝓝 0)) ∧
      (∀ {n : ℕ} (t : EuclideanSpace ℝ (Fin n)), (∀ i, 0 ≤ t i) →
        Tendsto (fun ε ↦ canonicalOriginalComplexPhase Q V V' hV φ m hm strength counterterm t ε -
          data.nonrealPhase g Finset.univ (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
            (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε) cutoffFilter (𝓝 0)) := by
  obtain ⟨Bscreen₀,hBS,Bclip,hBC,hCompare⟩ :=
    exists_geometric_terminalWeightedPoisson_phase_difference_tendsto_uniform φ W hm hδ hδSmall
      hStrength ha haδ hγ hBudget
  refine ⟨Bscreen₀,hBS,Bclip,hBC,?_⟩
  intro Bscreen D c hD₀ hc hScreen hD hDsmall counterterm hC N q U g π Q V V' hV hRare data hU
  constructor
  · intro f
    let F (_ : Fin 1) := (unitTorusRapidPhysicalProbe m hm f).test
    have hℓ : ∀ᵐ x ∂(volume : Measure UnitTorus), |(0 : RealTorusL2) x| ≤ 0 := by
      filter_upwards [Lp.coeFn_zero ℝ 2 (volume : Measure UnitTorus)] with x hx
      simp [hx]
    apply tendsto_canonicalOriginalDiagonalComplexPhase_sub_screeningSupply_nonrealPhase P W φ m hm strength counterterm
      terminalLogScale q U data f hU
    exact hCompare (0 : RealTorusL2) (le_refl (0 : ℝ)) hℓ hD₀ hc hScreen hD hDsmall counterterm hC Finset.univ F
      (fun _ _ ↦ unitTorusRapidPhysicalProbe_test_conjugation_eq m hm f) hRare
  · intro n t ht
    obtain ⟨Mℓ,hMℓ,hℓ⟩ := unitTorusCanonicalLawData_noiseDirection_bounded P m hm strength φ W W' hind t
    let ℓ := (unitTorusCanonicalLawData P m hm strength φ W W' hind).noiseDirection t
    let f := weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t
    have hf (i : Fin n) : unitTorusL2Conjugation (f i) = f i :=
      weightedTerminalTest_conjugation_eq hm φ W W' hind t i
    apply tendsto_canonicalOriginalComplexPhase_sub_screeningSupply_nonrealPhase P W W' hind φ m hm strength counterterm
      terminalLogScale q U data t ht hU
    exact hCompare ℓ hMℓ hℓ hD₀ hc hScreen hD hDsmall counterterm hC Finset.univ f (fun i _ ↦ hf i) hRare

end
end FixedMass
