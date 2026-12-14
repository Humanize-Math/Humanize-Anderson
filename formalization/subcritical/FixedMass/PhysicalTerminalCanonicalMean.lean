import FixedMass.PhysicalTerminalCanonicalObservationTransport

/-! The tuned zero Fourier coefficient and the weighted mean excess
determine the first cumulant of every canonical terminal observation. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalMean_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalTerminalWeightedMeanData
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m α strength Bclamp : ℝ} (hm : 0 < m) (hα : 0 < α) (hBclamp : 0 ≤ Bclamp)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ) : Prop :=
  let μ (ε : ℝ) := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
  let r := terminalPhysicalRadius
  let hr := terminalPhysicalRadius_pos
  let ht (ε : ℝ) := mul_pos hα (sq_pos_of_pos (hr ε))
  let D (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
    hBclamp strength ε (counterterm ε) (q ε)
  let A (ε : ℝ) (x : UnitTorus) := (∫ p, physicalHeatSmoothedKernel (ht ε) (D ε 0 p) (0,x) ∂μ ε).re
  (∀ᶠ ε in cutoffFilter, (∫ p, torusOperatorKernelCoeff (D ε 0 p) 0 0 ∂μ ε).re = 0) ∧
  (∀ᶠ ε in cutoffFilter, Integrable (fun x ↦ |A ε x| * ‖x‖^2)) ∧
  Tendsto (fun ε ↦ (∫ x, |A ε x| * ‖x‖^2) / coupling strength ε) cutoffFilter (𝓝 0)

set_option maxHeartbeats 1500000 in
theorem tendsto_canonicalTerminalMixedEffective_first_of_weighted_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m δ α strength Bclamp : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (hMean : physicalTerminalWeightedMeanData (strength := strength) P hm hα hBclamp φ W n q counterterm)
    (rough : CanonicalTerminalRoughInput ((P : Measure Ω).prod (screeningSupply terminalLogScale q)) m hm strength)
    (hU : ∀ᶠ ε in cutoffFilter, ∀ (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)),
      rough.operator.U ε p = (physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)).operator
          (p.1,p.2 ε))
    {n₀ : ℕ} (t : EuclideanSpace ℝ (Fin n₀)) (ht : ∀ j, 0 ≤ t j) :
    let π := measurePreserving_screeningSupply_original terminalLogScale q (P : Measure Ω)
    let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply terminalLogScale q),inferInstance⟩
    let V := W.pullback π
    let V' := W'.pullback π
    let hV : ∀ f g, IndepFun (V.evaluate f) (V'.evaluate g) (Q : Measure _) :=
      fun f g ↦ W.indepFun_evaluate_pullback W' π (hind f g)
    Tendsto (fun ε ↦ realTestedCumulant (Q : Measure _)
      (rough.operator.effectiveObservation (coupling strength) Finset.univ
        (weightedTerminalTest (p := Q) (strength := strength) hm φ V V' hV t)
        (mixedTerminalOffset (p := Q) (strength := strength) hm φ V V' hV t) ε) 1) cutoffFilter (𝓝 0) := by
  obtain ⟨hZero,hAI,hDecay⟩ := hMean
  let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
  let f := weightedTerminalTest (p := P) (strength := strength) hm φ W W' hind t
  exact tendsto_canonicalTerminalMixedEffective_of_physical P hm hBclamp 1 0 φ W W' hind n q
    counterterm rough hU t ht (tendsto_physical_terminal_native_mixedLowPairing_firstCumulant
      hm hδ hα hstrength hBclamp φ W n q counterterm hGap f (M.noiseDirection t) hZero hAI hDecay)

set_option maxHeartbeats 1500000 in
theorem tendsto_canonicalTerminalDiagonalEffective_first_of_weighted_mean
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m δ α strength Bclamp : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (n : ℝ → ℕ) (q : ∀ ε, Fin (n ε) → ScreeningRadius) (counterterm : ℝ → ℝ)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
      let U := physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (hMean : physicalTerminalWeightedMeanData (strength := strength) P hm hα hBclamp φ W n q counterterm)
    (rough : CanonicalTerminalRoughInput ((P : Measure Ω).prod (screeningSupply terminalLogScale q)) m hm strength)
    (hU : ∀ᶠ ε in cutoffFilter, ∀ (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)),
      rough.operator.U ε p = (physicalScreeningOnProduct m hm
        (clampedScreeningInitial hBclamp strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)).operator
          (p.1,p.2 ε)) (f : UnitTorusRapidCoefficientSpace) :
    let π := measurePreserving_screeningSupply_original terminalLogScale q (P : Measure Ω)
    let Q : ProbabilityMeasure _ := ⟨(P : Measure Ω).prod (screeningSupply terminalLogScale q),inferInstance⟩
    let V := W.pullback π
    Tendsto (fun ε ↦ realTestedCumulant (Q : Measure _)
      (rough.operator.effectiveObservation (coupling strength) Finset.univ
        (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
        (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) 1) cutoffFilter (𝓝 0) := by
  obtain ⟨hZero,hAI,hDecay⟩ := hMean
  apply tendsto_canonicalTerminalDiagonalEffective_of_physical P hm hBclamp 1 0 φ W n q counterterm rough hU f
  have h := tendsto_physical_terminal_native_mixedLowPairing_firstCumulant hm hδ hα hstrength hBclamp
    φ W n q counterterm hGap (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test) 0 hZero hAI hDecay
  refine h.congr fun ε ↦ ?_
  let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
  have hZeroNoise : W.evaluate 0 =ᵐ[(P : Measure Ω)] fun _ ↦ 0 := by
    have h := (W.linearIsometry_coeFn 0).symm
    rw [map_zero] at h
    exact h.trans (Lp.coeFn_zero ℝ 2 (P : Measure Ω))
  have hMP : MeasurePreserving (Prod.fst : Ω × (Fin (n ε) → UnitTorusCandidate) → Ω) μ (P : Measure Ω) := by
    let ν (i : Fin (n ε)) := poissonCandidates unitTorusMarkedCentreLaw ((q ε i).poissonRate (logCutoff ε))
    letI : ∀ i, IsProbabilityMeasure (ν i) := fun _ ↦ poissonCandidates_isProbabilityMeasure _ _
    refine ⟨measurable_fst,?_⟩
    change ((P : Measure Ω).prod (Measure.pi ν)).map Prod.fst = P
    rw [Measure.map_fst_prod,measure_univ,one_smul]
  apply Complex.ofReal_injective
  rw [realTestedCumulant_ofReal,realTestedCumulant_ofReal]
  apply uvOrderedCumulant_congr_ae
  intro _
  filter_upwards [hMP.quasiMeasurePreserving.ae hZeroNoise] with p hp
  have hp0 : W.evaluate 0 p.1 = 0 := hp
  simp only [hp0,Fin.sum_univ_one,add_zero]

end
end FixedMass
