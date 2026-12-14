import FixedMass.PhysicalTerminalCanonicalSecond
import FixedMass.PhysicalTerminalCanonicalMean
import FixedMass.PhysicalTerminalCanonicalFirstSecond

/-! The terminal first two cumulants depend only on the physical tuned
weighted mean and the ordinary and marked covariance masses. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalMassMean_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem canonicalTerminalFirstSecond_of_physical_masses_and_weighted_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ)
    (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A) (hc : 0 < c) (hstrength : 0 < strength)
    (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hReach : ∀ᶠ ε in cutoffFilter,
      screeningScheduleInputReach (q ε) + ε*φ.radius ≤ A*terminalPhysicalRadius ε)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (hTail : ∀ᶠ ε in cutoffFilter,
      let L := logCutoff ε
      let r := terminalPhysicalRadius ε
      let hr := terminalPhysicalRadius_pos ε
      let μ := physicalScreeningProductLaw (P : Measure Ω) L (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      let K := cutoffGreen m (r^2) hm (pow_pos hr 2)
      let ht := mul_pos hα (sq_pos_of_pos hr)
      let z := roughThreshold strength L k₀
      ∀ x : UnitTorus, μ (physicalRoughKernelGood ht r z (fun p ↦ effectivePotential K (U.operator p)) x)ᶜ ≤
        ENNReal.ofReal (Real.exp (-(c*L*z^2))))
    (hMass : physicalTerminalCovarianceMassData (strength := strength) P hm hBclamp e φ W n q counterterm)
    (hMean : physicalTerminalWeightedMeanData (strength := strength) P hm hα hBclamp φ W n q counterterm)
    (rough : CanonicalTerminalRoughInput ((P : Measure Ω).prod (screeningSupply terminalLogScale q)) m hm strength)
    (hU : ∀ᶠ ε in cutoffFilter, ∀ (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)),
      rough.operator.U ε p = (physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)).operator
          (p.1,p.2 ε)) :
    let π := measurePreserving_screeningSupply_original terminalLogScale q (P : Measure Ω)
    let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply terminalLogScale q),inferInstance⟩
    let V := W.pullback π
    let V' := W'.pullback π
    let hV : ∀ f g, IndepFun (V.evaluate f) (V'.evaluate g) (Q : Measure _) :=
      fun f g ↦ W.indepFun_evaluate_pullback W' π (hind f g)
    (∀ f, canonicalTerminalDiagonalFirstSecond (P := Q) (strength := strength) hm V rough.operator f) ∧
    (∀ {n₀ : ℕ} (t : EuclideanSpace ℝ (Fin n₀)), (∀ j, 0 ≤ t j) →
      canonicalTerminalMixedFirstSecond (P := Q) (strength := strength) hm φ V V' hV rough.operator t) := by
  intro π Q V V' hV
  obtain ⟨hDS,hMS⟩ := tendsto_canonicalTerminalEffective_second_of_masses P hm hδ hα hα₁ hA hc hstrength
    hBclamp hk₀ e φ W W' hind n q counterterm hReach hGap hTail hMass rough hU
  refine ⟨?_,?_⟩
  · intro f
    exact ⟨tendsto_canonicalTerminalDiagonalEffective_first_of_weighted_mean P hm hδ hα hstrength hBclamp
      φ W n q counterterm hGap hMean rough hU f,hDS f⟩
  · intro n₀ t ht
    exact ⟨tendsto_canonicalTerminalMixedEffective_first_of_weighted_mean P hm hδ hα hstrength hBclamp
      φ W W' hind n q counterterm hGap hMean rough hU t ht,hMS t ht⟩

end
end FixedMass
