import FixedMass.PhysicalCoupledPoissonMassMeanStrongLaw
import FixedMass.PhysicalTerminalOrdinaryStatisticsFromHistory

/-! The selected physical continuation supplies the ordinary terminal
statistics on the same geometric schedule as the marked mass. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalFixedMassFromContinuation_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

structure PhysicalSelectedTerminalOrdinaryHistory {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m c a α D : ℝ} (hm : 0 < m) (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hD : 0 < D)
    (B δ strength : ℝ) (k₀ : ℕ) (C : ℝ → ℝ) where
  rate : ℝ
  tailRate : ℝ
  varianceBound : ℝ
  clippingBound : ℝ
  meanBand : ℝ
  rate_pos : 0 < rate
  tailRate_pos : 0 < tailRate
  varianceBound_lt : (discriminant strength)⁻¹ < varianceBound
  clippingBound_nonneg : 0 ≤ clippingBound
  meanBand_nonneg : 0 ≤ meanBand
  tailConstant : ℝ → ℝ
  zMin : ℝ → ℝ
  zMax : ℝ → ℝ
  weakLower : ℝ → ℝ
  weakRate : ℝ → ℝ
  rareRate : ℝ → ℕ → ℝ
  momentBefore : ℝ → ℕ → ℝ → Prop
  momentJump : ℝ → ℕ → ℝ → Prop
  history : ∀ᶠ ε in cutoffFilter,
    let L := logCutoff ε
    let r₀ := c*ε
    let g := coupling strength ε
    let S := terminalPhysicalClock c ε
    let s := physicalTerminalShootingClock a S
    let ζ := roughThreshold strength L k₀
    let n := screeningCount (terminalMicroscopicRadius c ε) a (terminalPhysicalRadius ε)
    let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
      (terminalMicroscopicRadius_pos hc ε) ha B δ
    ∀ hε : 0 < ε,
    let hr₀ := mul_pos hc hε
    let d := physicalContinuationData (P : Measure Ω) L m hm hr₀ hα hD.le strength ε
      (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2)
      meanBand (tailConstant ε) (zMin ε) (zMax ε) (weakLower ε) (weakRate ε) (rareRate ε)
      (momentBefore ε) (momentJump ε) (C ε)
    |C ε| * r₀^2 ≤ clippingBound*g^2 ∧ ζ ∈ Icc (zMin ε) (zMax ε) ∧ weakLower ε ≤ ζ ∧
      tailRate ≤ tailConstant ε ∧ tailRate ≤ weakRate ε ∧ (∀ j < n, rate ≤ rareRate ε j) ∧
      physicalNormalizedMean (P : Measure Ω) L m hm r₀ hD.le strength ε (φ.sample W ε)
        (φ.measurable_sample W ε) q (unitTorusConstantDomain : UnitTorusL2) (C ε,S) = 0 ∧
      d.History n ∧ d.MeanPrefix n 1 ∧ (∀ v ∈ Icc (0 : ℝ) 1, d.weakBefore n v)

def physicalTerminalCountertermAtZero {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m c a D : ℝ} (hm : 0 < m) (hc : 0 < c) (ha : 1 < a) (hD : 0 ≤ D)
    (B δ strength : ℝ) (C : ℝ → ℝ) : Prop :=
  ∀ᶠ ε in cutoffFilter,
    let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
      (terminalMicroscopicRadius_pos hc ε) ha B δ
    physicalNormalizedMean (P : Measure Ω) (logCutoff ε) m hm (c*ε) hD strength ε (φ.sample W ε)
      (φ.measurable_sample W ε) q (unitTorusConstantDomain : UnitTorusL2)
      (C ε,terminalPhysicalClock c ε) = 0

def GeometricTerminalContinuationAndMixedData {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m a α : ℝ} (hm : 0 < m) (ha : 1 < a) (hα : 0 < α)
    (δ strength ν cRough : ℝ) (k₀ : ℕ) (B₀ D₀ : ℝ) (e : Fin 2 × Bool ≃ Fin 4) : Prop :=
  ∃ (B D c : ℝ) (hD : 0 < D) (hc : 0 < c) (C : ℝ → ℝ),
    B₀ ≤ B ∧ D₀ ≤ D ∧ D*c^2 ≤ 1/8 ∧
    ∃ _ : PhysicalSelectedTerminalOrdinaryHistory P φ W hm hc ha hα hD B δ strength k₀ C,
    let r := terminalPhysicalRadius
    let hr := terminalPhysicalRadius_pos
    let n (ε : ℝ) := screeningCount (terminalMicroscopicRadius c ε) a (r ε)
    let q (ε : ℝ) : Fin (n ε) → ScreeningRadius := geometricScreeningSteps (rFinal := r ε)
      (terminalMicroscopicRadius_pos hc ε) ha B δ
    let U (ε : ℝ) := clampedScreeningInitial hD.le strength ε (C ε) (φ.sample W ε) (φ.measurable_sample W ε)
    (∀ᶠ ε in cutoffFilter, ∀ i : Fin (n ε),
      physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (physicalStagePrefix (q ε) i ∘ Fin.castSucc)
        {p | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm (U ε)
          (physicalStagePrefix (q ε) i ∘ Fin.castSucc)) p 0 < 5*(q ε i).delta} ≤
        ENNReal.ofReal (Real.exp (-(ldBudget strength ν (scaleFraction ε c (q ε i).radius))*terminalLogScale ε))) ∧
    (∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw (P : Measure Ω) (terminalLogScale ε) (q ε)
      let S := physicalScreeningOnProduct m hm (U ε) (q ε)
      let K := cutoffGreen m (r ε^2) hm (pow_pos (hr ε) 2)
      let z := roughThreshold strength (terminalLogScale ε) k₀
      μ (physicalRoughKernelGood (mul_pos hα (sq_pos_of_pos (hr ε))) (r ε) z
        (fun p ↦ effectivePotential K (S.operator p)) 0)ᶜ ≤
          ENNReal.ofReal (Real.exp (-(cRough*terminalLogScale ε*z^2)))) ∧
    Tendsto (fun ε ↦
      let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
      let V := physicalMixedVZOperators φ W m (r ε^2) hm (pow_pos (hr ε) 2) hD.le strength ε (C ε) (q ε)
      ((∫ z, physicalRelativeCumulant μ (pow_pos (hr ε) 2) V e z) / (coupling strength ε : ℂ)^2).re)
      cutoffFilter (𝓝 (beta strength)⁻¹)

set_option maxHeartbeats 2800000 in
theorem canonical_counterterm_and_native_strong_law_of_continuation_history_and_mixed_mass
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    {m δ strength a α cRough : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2)
    (hα : 0 < α) (hαmax : α ≤ 1/4) (hcRough : 0 < cRough) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4)
    (hData : ∀ ν ∈ Ioo (0 : ℝ) 1, ∀ γ > 0,
      (∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4*(1-t)+γ < ldBudget strength ν t)) →
      ∀ B₀ D₀, 0 < B₀ → 0 < D₀ →
        GeometricTerminalContinuationAndMixedData P φ W hm ha hα δ strength ν cRough k₀ B₀ D₀ e) :
    let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
    letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
    letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
    ∃ (ν γ : ℝ) (C : ℝ → ℝ), ν ∈ Ioo 0 1 ∧ 0 < γ ∧
      (∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t ∧
        (strength < lambdaSpectral → 4*(1-t)+γ < ldBudget strength ν t)) ∧
      (∃ (B D c : ℝ) (hD : 0 ≤ D) (hc : 0 < c),
        physicalTerminalCountertermAtZero P φ W hm hc ha hD B δ strength C) ∧
      (∀ ε ∈ Ioo (0 : ℝ) 1, ∀ᵐ p ∂(P : Measure Ω),
        IsDomainInverse (fixedMassOperator m strength ε (C ε) (M.mollifiedNoise ε p))
          (M.realInverse C ε p)) ∧
      PAM4D.ConvergesInLaw P cutoffFilter
        (fun ε ↦ continuous_unitTorusJointNativeStrongDistribution.measurable.comp (M.measurable_observed C ε))
        (continuous_unitTorusJointNativeStrongDistribution.measurable.comp M.measurable_limit) := by
  classical
  intro M
  obtain ⟨ν,hν,γ,hγ,hBudget⟩ := exists_common_budget hStrength hCrit
  obtain ⟨Bstat,hBS,hStats⟩ := exists_physicalTerminalOrdinaryStatistics_of_continuation_history hm hδ hδSmall
  obtain ⟨Blaw,hBL,D₀,hDL,hLaw⟩ := exists_canonicalNativeStrongLaw_of_geometric_terminal_masses_and_weighted_mean
    P φ W W' hind hm hδ hδSmall hStrength hCrit ha haδ hγ hα (hαmax.trans (by norm_num)) hcRough hk₀ e
    (fun t ht ↦ (hBudget t ht).1)
  let B₀ := max Bstat Blaw
  obtain ⟨B,D,c,hD,hc,C,hWidth,hClip,hSize,d,hRare,hTail,hMixed⟩ :=
    hData ν hν γ hγ hBudget B₀ D₀ (hBL.trans_le (le_max_right _ _)) hDL
  let e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1) := Fintype.equivOfCardEq (by norm_num)
  let e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1) := Fintype.equivOfCardEq (by norm_num)
  let n (ε : ℝ) := screeningCount (terminalMicroscopicRadius c ε) a (terminalPhysicalRadius ε)
  let q (ε : ℝ) : Fin (n ε) → ScreeningRadius := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
    (terminalMicroscopicRadius_pos hc ε) ha B δ
  have hB : Bstat ≤ B := (le_max_left _ _).trans hWidth
  have hLawB : Blaw ≤ B := (le_max_right _ _).trans hWidth
  have hCbound : ∀ᶠ ε in cutoffFilter, |C ε| * (c*ε)^2 ≤ d.clippingBound*coupling strength ε^2 := by
    filter_upwards [d.history,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε hPos
    exact (hε hPos).1
  have hCsmall := eventually_microscopic_counterterm_small C hCbound
  have hZero : physicalTerminalCountertermAtZero P φ W hm hc ha hD.le B δ strength C := by
    filter_upwards [d.history,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε hPos
    obtain ⟨_,_,_,_,_,_,hZero,_,_,_⟩ := hε hPos
    exact hZero
  obtain ⟨hMean,hOrd⟩ := hStats hB P φ W hc ha hα hαmax hD haδ hSize d.rate_pos d.tailRate_pos
    hStrength hCrit d.varianceBound_lt hk₀ e₃ e₄ d.clippingBound_nonneg d.meanBand_nonneg
    C d.tailConstant d.zMin d.zMax d.weakLower d.weakRate d.rareRate d.momentBefore d.momentJump d.history
  have hMass := physicalTerminalCovarianceMassData.of_ordinary_statistics_and_mixed
    P hm hD.le hStrength hCrit e φ W n q C (by simpa only [Complex.ofReal_inv] using hOrd) hMixed
  refine ⟨ν,γ,C,hν,hγ,hBudget,⟨B,D,c,hD.le,hc,hZero⟩,
    fun _ hε ↦ canonicalLawData_inverse hm φ W W' hind hStrength C hε,?_⟩
  exact hLaw hD.le hc hLawB hClip hSize C hCsmall hRare hTail hMass hMean

end
end FixedMass
