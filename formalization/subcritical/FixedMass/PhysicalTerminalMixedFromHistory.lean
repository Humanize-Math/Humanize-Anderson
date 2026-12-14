import FixedMass.PhysicalMarkedTerminalFromHistory
import FixedMass.PhysicalTerminalGeometricMixedMass

/-! The selected ordinary continuation determines the terminal marked
response. Together with its physical origin exclusion, this determines
the mixed mass on the same Gaussian–Poisson path. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalMixedFromHistoryUnitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def GeometricTerminalUnmarkedSelectionData {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m a α : ℝ} (hm : 0 < m) (ha : 1 < a) (hα : 0 < α)
    (δ strength ν cRough : ℝ) (k₀ : ℕ) (B₀ D₀ : ℝ) : Prop :=
  ∃ (B D c : ℝ) (hD : 0 < D) (hc : 0 < c) (C : ℝ → ℝ),
    B₀ ≤ B ∧ D₀ ≤ D ∧ D*c^2 ≤ 1/8 ∧
    ∃ (d : PhysicalSelectedTerminalOrdinaryHistory P φ W hm hc ha hα hD B δ strength k₀ C) (z₁ : ℝ),
    0 < z₁ ∧ (∀ᶠ ε in cutoffFilter, z₁ ≤ d.zMax ε) ∧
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
          ENNReal.ofReal (Real.exp (-(cRough*terminalLogScale ε*z^2))))

set_option maxHeartbeats 3200000 in
set_option maxRecDepth 3000 in
theorem geometricTerminalContinuationAndMixedData_of_unmarked_with_rate
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m δ a α strength ν γ : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2)
    (hα : 0 < α) (hαmax : α ≤ 1/4) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (hγ : 0 < γ) (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t)
    (hk₀ : 1 ≤ k₀) (e : Fin 2 × Bool ≃ Fin 4) (rateCondition : ℝ → Prop)
    (hData : ∀ B₀ D₀, 0 < B₀ → 0 < D₀ →
      ∃ cRough, rateCondition cRough ∧
        GeometricTerminalUnmarkedSelectionData P φ W hm ha hα δ strength ν cRough k₀ B₀ D₀) :
    ∀ B₀ D₀, 0 < B₀ → 0 < D₀ →
      ∃ cRough, rateCondition cRough ∧
        GeometricTerminalContinuationAndMixedData P φ W hm ha hα δ strength ν cRough k₀ B₀ D₀ e := by
  intro B₀ D₀ hB₀ hD₀
  haveI : IsProbabilityMeasure (P : Measure Ω) := inferInstance
  obtain ⟨Bmark,hBmark,hMark⟩ := exists_physicalMarkedTerminal_response_of_continuation_history hm hδ hδSmall
  obtain ⟨Bmix,hBmix,Dmix,hDmix,hMix⟩ := exists_geometric_terminal_mixed_mass_of_marked_response
    (P : Measure Ω) φ W hm hδ hδSmall ha haδ hStrength hCrit hγ hBudget e
  let B₁ := max B₀ (max Bmark Bmix)
  let D₁ := max D₀ Dmix
  have hB₀' : B₀ ≤ B₁ := le_max_left _ _
  have hD₀' : D₀ ≤ D₁ := le_max_left _ _
  obtain ⟨cRough,hRate,B,D,c,hD,hc,C,hWidth,hClip,hSize,d,z₁,hz₁,hUpper,hRare,hRough⟩ :=
    hData B₁ D₁ (hB₀.trans_le hB₀') (hD₀.trans_le hD₀')
  let e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1) := Fintype.equivOfCardEq (by norm_num)
  let e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1) := Fintype.equivOfCardEq (by norm_num)
  have hMarkB : Bmark ≤ B := (le_max_left Bmark Bmix).trans ((le_max_right B₀ _).trans hWidth)
  have hResp := hMark hMarkB P φ W hc ha hα hαmax hD haδ hSize hStrength hCrit hz₁ hk₀ e₃ e₄ C d hUpper
  have hCbound : ∀ᶠ ε in cutoffFilter, |C ε| * (c*ε)^2 ≤ d.clippingBound*coupling strength ε^2 := by
    filter_upwards [d.history,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε hPos
    exact (hε hPos).1
  have hCsmall := eventually_microscopic_counterterm_small C hCbound
  have hMixB : Bmix ≤ B := (le_max_right Bmark Bmix).trans ((le_max_right B₀ _).trans hWidth)
  have hMixD : Dmix ≤ D := (le_max_right D₀ Dmix).trans hClip
  have hMixed := hMix hD.le hc hMixB hMixD hSize C hCsmall (by simpa only [neg_mul] using hRare) hResp
  exact ⟨cRough,hRate,B,D,c,hD,hc,C,hB₀'.trans hWidth,hD₀'.trans hClip,hSize,d,hRare,hRough,hMixed⟩

theorem geometricTerminalContinuationAndMixedData_of_unmarked
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    {m δ a α strength ν γ cRough : ℝ} {k₀ : ℕ}
    (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2)
    (hα : 0 < α) (hαmax : α ≤ 1/4) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (hγ : 0 < γ) (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t)
    (hk₀ : 1 ≤ k₀) (e : Fin 2 × Bool ≃ Fin 4)
    (hData : ∀ B₀ D₀, 0 < B₀ → 0 < D₀ →
      GeometricTerminalUnmarkedSelectionData P φ W hm ha hα δ strength ν cRough k₀ B₀ D₀) :
    ∀ B₀ D₀, 0 < B₀ → 0 < D₀ →
      GeometricTerminalContinuationAndMixedData P φ W hm ha hα δ strength ν cRough k₀ B₀ D₀ e := by
  intro B₀ D₀ hB hD
  obtain ⟨cR,rfl,h⟩ := geometricTerminalContinuationAndMixedData_of_unmarked_with_rate P φ W hm hδ hδSmall
    ha haδ hα hαmax hStrength hCrit hγ hBudget hk₀ e (fun cR => cR = cRough)
    (fun B D hB hD => ⟨cRough,rfl,hData B D hB hD⟩) B₀ D₀ hB hD
  exact h

set_option maxHeartbeats 3500000 in
theorem canonical_counterterm_and_native_strong_law_of_unmarked_continuation_history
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
        GeometricTerminalUnmarkedSelectionData P φ W hm ha hα δ strength ν cRough k₀ B₀ D₀) :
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
  apply canonical_counterterm_and_native_strong_law_of_continuation_history_and_mixed_mass
    P φ W W' hind hm hδ hδSmall hStrength hCrit ha haδ hα hαmax hcRough hk₀ e
  intro ν hν γ hγ hBudget
  exact geometricTerminalContinuationAndMixedData_of_unmarked P φ W hm hδ hδSmall ha haδ hα hαmax
    hStrength hCrit hγ (fun t ht => (hBudget t ht).1) hk₀ e (hData ν hν γ hγ hBudget)

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3000 in
theorem canonical_counterterm_and_native_strong_law_of_chosen_unmarked_continuation_history
    {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    (φ : UnitTorusMollifier) (W W' : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
    (hind : ∀ f g, IndepFun (W.evaluate f) (W'.evaluate g) (P : Measure Ω))
    {m δ strength a α ν γ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2)
    (hα : 0 < α) (hαmax : α ≤ 1/4) {k₀ : ℕ} (hk₀ : 1 ≤ k₀)
    (e : Fin 2 × Bool ≃ Fin 4)
    (hν : ν ∈ Ioo (0 : ℝ) 1) (hγ : 0 < γ)
    (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t ∧
      (strength < lambdaSpectral → 4*(1-t)+γ < ldBudget strength ν t))
    (hData : ∀ B₀ D₀, 0 < B₀ → 0 < D₀ →
      ∃ cRough > 0, GeometricTerminalUnmarkedSelectionData P φ W hm ha hα δ strength ν cRough k₀ B₀ D₀) :
    let M := unitTorusCanonicalLawData P m hm strength φ W W' hind
    letI : MeasurableSpace UnitTorusNativeStrongJointDistribution := borel _
    letI : BorelSpace UnitTorusNativeStrongJointDistribution := ⟨rfl⟩
    ∃ (C : ℝ → ℝ),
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
  have hBudget' (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) := (hBudget t ht).1
  have hCombined := geometricTerminalContinuationAndMixedData_of_unmarked_with_rate P φ W hm hδ hδSmall ha haδ hα hαmax
    hStrength hCrit hγ hBudget' hk₀ e (fun cRough => 0 < cRough) hData
  obtain ⟨Bstat,hBS,hStats⟩ := exists_physicalTerminalOrdinaryStatistics_of_continuation_history hm hδ hδSmall
  obtain ⟨Blaw,hBL,D₀,hDL,hLaw⟩ := exists_canonicalNativeStrongLaw_of_geometric_terminal_masses_and_weighted_mean_uniform_rate
    P φ W W' hind hm hδ hδSmall hStrength hCrit ha haδ hγ hα (hαmax.trans (by norm_num)) hk₀ e hBudget'
  let B₀ := max Bstat Blaw
  obtain ⟨cRough,hcRough,B,D,c,hD,hc,C,hWidth,hClip,hSize,d,hRare,hTail,hMixed⟩ :=
    hCombined B₀ D₀ (hBL.trans_le (le_max_right _ _)) hDL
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
  refine ⟨C,⟨B,D,c,hD.le,hc,hZero⟩,fun _ hε ↦ canonicalLawData_inverse hm φ W W' hind hStrength C hε,?_⟩
  exact hLaw hcRough hD.le hc hLawB hClip hSize C hCsmall hRare hTail hMass hMean

end FixedMass
