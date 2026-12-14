import FixedMass.PhysicalTerminalMovingSmoothCovariance
import FixedMass.PhysicalTerminalCanonicalCovarianceTarget
import FixedMass.PhysicalTerminalCanonicalObservationTransport

/-! The two nontrivial masses of the physical terminal operator give the
canonical diagonal and mixed second cumulants. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalSecond_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalTerminalCovarianceMassData
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {m strength Bclamp : ℝ}
    (hm : 0 < m) (hBclamp : 0 ≤ Bclamp) (e : Fin 2 × Bool ≃ Fin 4)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ) : Prop :=
  let μ (ε : ℝ) := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
  let r := terminalPhysicalRadius
  let hr := terminalPhysicalRadius_pos
  let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
    hBclamp strength ε (counterterm ε) (q ε)
  let g (ε : ℝ) := coupling strength ε
  let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (V ε 0 p) 0 0
  let F (ε : ℝ) := physicalRelativeCumulant (μ ε) (pow_pos (hr ε) 2) (V ε) e
  Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε) / (g ε : ℂ)^2)
    cutoffFilter (𝓝 ((((beta strength)⁻¹)^4 : ℝ) : ℂ)) ∧
  Tendsto (fun ε ↦ ((∫ z, F ε z) / (g ε : ℂ)^2).re) cutoffFilter (𝓝 (beta strength)⁻¹)

theorem physicalTerminalCovarianceMassData.of_ordinary_statistics_and_mixed
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω) {m strength Bclamp : ℝ}
    (hm : 0 < m) (hBclamp : 0 ≤ Bclamp) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (e : Fin 2 × Bool ≃ Fin 4) (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ) :
    let μ (ε : ℝ) := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let V (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
      hBclamp strength ε (counterterm ε) (q ε)
    let g (ε : ℝ) := coupling strength ε
    let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (V ε 0 p) 0 0
    let F (ε : ℝ) := physicalRelativeCumulant (μ ε) (pow_pos (hr ε) 2) (V ε) e
    Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε) / (g ε : ℂ)^2)
      cutoffFilter (𝓝 (((discriminant strength)⁻¹ : ℝ) : ℂ)) →
    Tendsto (fun ε ↦ ((∫ z, F ε z) / (g ε : ℂ)^2).re) cutoffFilter (𝓝 (beta strength)⁻¹) →
    physicalTerminalCovarianceMassData (strength := strength) P hm hBclamp e φ W n q counterterm := by
  intro μ r hr V g X F hOrd hMixed
  refine ⟨?_,hMixed⟩
  simpa only [inv_pow,(beta_properties hStrength hCrit).2.2] using hOrd

set_option maxHeartbeats 2600000 in
theorem tendsto_canonicalTerminalEffective_second_of_masses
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
    let M := unitTorusCanonicalLawData Q m hm strength φ V V' hV
    (∀ f : UnitTorusRapidCoefficientSpace, Tendsto (fun ε ↦ realTestedCumulant (Q : Measure _)
      (rough.operator.effectiveObservation (coupling strength) Finset.univ
        (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
        (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) 2) cutoffFilter
      (𝓝 (jointVariance (beta strength) 0 (unitTorusRapidPhysicalProbe m hm f).greenTest))) ∧
    (∀ {n₀ : ℕ} (t : EuclideanSpace ℝ (Fin n₀)), (∀ j, 0 ≤ t j) →
      Tendsto (fun ε ↦ realTestedCumulant (Q : Measure _)
        (rough.operator.effectiveObservation (coupling strength) Finset.univ
          (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
          (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε) 2) cutoffFilter
        (𝓝 (jointVariance (beta strength) (M.noiseDirection t) (M.kernelDirection t)))) := by
  intro π Q V V' hV M
  obtain ⟨hOrd,hMixed⟩ := hMass
  let mOrd : ℂ := (((beta strength)⁻¹^4 : ℝ) : ℂ)
  let mMixed := (beta strength)⁻¹
  constructor
  · intro f
    let t : EuclideanSpace ℝ (Fin 0) := 0
    let F (_ : Fin 1) := unitTorusNativeRapidTest f
    let v := jointVariance (beta strength) 0 (unitTorusRapidPhysicalProbe m hm f).greenTest
    have h := tendsto_physical_terminal_native_mixedLowPairing_second_of_masses hm hδ hα hα₁ hA hc hstrength
      hBclamp hk₀ e φ W n q counterterm hReach hGap hTail F (fun _ ↦ unitTorusNativeRapidTest_smooth f) t
      mOrd mMixed hOrd hMixed
    have hV := canonicalTerminalDiagonal_covarianceSeries_eq_jointVariance hm strength f
    change _ = v at hV
    have h' : Tendsto _ cutoffFilter (𝓝 v) := h.mono_right (congrArg nhds hV).le
    apply tendsto_canonicalTerminalDiagonalEffective_of_physical P hm hBclamp 2 v φ W n q counterterm rough hU f
    refine h'.congr fun ε ↦ ?_
    let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
    have hN : W.evaluate 0 =ᵐ[(P : Measure Ω)] fun _ ↦ 0 := by
      have h := (W.linearIsometry_coeFn 0).symm
      rw [map_zero] at h
      exact h.trans (Lp.coeFn_zero ℝ 2 (P : Measure Ω))
    have hMP : MeasurePreserving (Prod.fst : Ω × (Fin (n ε) → UnitTorusCandidate) → Ω) μ (P : Measure Ω) := by
      let ν (i : Fin (n ε)) := poissonCandidates unitTorusMarkedCentreLaw ((q ε i).poissonRate (logCutoff ε))
      letI : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
      refine ⟨measurable_fst,?_⟩
      change ((P : Measure Ω).prod (Measure.pi ν)).map Prod.fst = P
      rw [Measure.map_fst_prod,measure_univ,one_smul]
    have htest : ContinuousMap.toLp (E := ℝ) 2 (volume : Measure UnitTorus) ℝ (canonicalTerminalNoiseDirectionTest t) = 0 := by
      simp [canonicalTerminalNoiseDirectionTest]
    apply Complex.ofReal_injective
    rw [realTestedCumulant_ofReal,realTestedCumulant_ofReal]
    apply uvOrderedCumulant_congr_ae
    intro _
    filter_upwards [hMP.quasiMeasurePreserving.ae hN] with p hp
    have hp0 : W.evaluate 0 p.1 = 0 := hp
    simp only [htest,hp0,Fin.sum_univ_one,F,unitTorusNativeRapidTest_toL2,add_zero]
    rfl
  · intro n₀ t ht
    let M₀ := unitTorusCanonicalLawData P m hm strength φ W W' hind
    let v := jointVariance (beta strength) (M₀.noiseDirection t) (M₀.kernelDirection t)
    choose F hf hF using fun j : Fin n₀ ↦ weightedTerminalTest_has_native_source (p := P) (strength := strength) hm φ W W' hind t j
    have h := tendsto_physical_terminal_native_mixedLowPairing_second_of_masses hm hδ hα hα₁ hA hc hstrength
      hBclamp hk₀ e φ W n q counterterm hReach hGap hTail F hF t mOrd mMixed hOrd hMixed
    have hV := canonicalTerminalMixed_covarianceSeries_eq_jointVariance P (strength := strength) hm φ W W' hind t ht F hF hf
    change _ = v at hV
    have h' : Tendsto _ cutoffFilter (𝓝 v) := h.mono_right (congrArg nhds hV).le
    apply tendsto_canonicalTerminalMixedEffective_of_physical P hm hBclamp 2 v φ W W' hind n q counterterm rough hU t ht
    simpa only [hf,canonicalTerminalNoiseDirectionTest_toLp P m hm strength φ W W' hind t] using h'

end
end FixedMass
