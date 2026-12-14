import FixedMass.PhysicalTerminalMixedFromHistory
import FixedMass.PhysicalTerminalSelectedHistoryReadout
import FixedMass.PhysicalTerminalOrdinaryWeakCutoff
import FixedMass.PhysicalTerminalGeometricBudget

/-! Bounded continuation and the ordinary shooting theorem select the
counterterm and its ordinary history. The origin and rough probabilities
are read from that history at the chosen logarithmic rates. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass ENNReal Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalSelectionFromShooterFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6300000 in
set_option maxRecDepth 3700 in
theorem exists_geometricTerminalUnmarkedSelectionData_of_bounded_ordinary_continuation_weak_cutoff
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ Bshoot : ℝ, 16 ≤ Bshoot ∧
      ∀ {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {Breq Dreq B D c a α strength Bmass K ν γ cRough z₁ : ℝ} {k₀ : ℕ}
      (hBshoot : Bshoot ≤ B) (hWidth : Breq ≤ B) (hClip : Dreq ≤ D)
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hαmax : α ≤ 1/4) (hD : 0 < D)
      (hStep : a^2 ≤ 1+δ/2) (hLocal : D*c^2 ≤ 1/8)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
      (hBmass : (discriminant strength)⁻¹ < Bmass) (hk₀ : 1 ≤ k₀)
      (hγ : 0 < γ) (hcRough : 0 < cRough) (hz₁ : 0 < z₁)
      (hBudget : ∀ t ∈ Icc (0:ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∃ A Cstar : ℝ, 0 < A ∧ 0 < Cstar ∧
        ∀ (tailConstant zMin zMax weakLower weakRate : ℝ → ℝ)
          (momentBefore momentJump : ℝ → ℝ → ℕ → ℝ → Prop),
        (∀ᶠ ε in cutoffFilter,
          let r₀ := c*ε
          let L := logCutoff ε
          let g := coupling strength ε
          let S := terminalPhysicalClock c ε
          let ζ := roughThreshold strength L k₀
          let ζRG := roughThreshold strength L (k₀+1)
          let n := screeningCount (terminalMicroscopicRadius c ε) a (terminalPhysicalRadius ε)
          let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
            (terminalMicroscopicRadius_pos hc ε) ha B δ
          ∀ hε : 0 < ε,
          let d (C : ℝ) := physicalContinuationData (P : Measure Ω) L m hm (mul_pos hc hε) hα hD.le
            strength ε (φ.sample W ε) (φ.measurable_sample W ε) q (physicalTerminalShootingClock a S)
            (unitTorusConstantDomain : UnitTorusL2) (2*A) (tailConstant ε) (zMin ε) (zMax ε) (weakLower ε)
            (weakRate ε) (physicalTerminalGeometricRareRate strength ν c a ε) (momentBefore ε C) (momentJump ε C) C
          zMin ε ≤ ζ ∧ ζRG ≤ zMax ε ∧ weakLower ε ≤ K*ζ ∧ cRough ≤ tailConstant ε ∧ cRough ≤ weakRate ε ∧ z₁ ≤ zMax ε ∧
          ∀ C ∈ Icc (-(Cstar*g^2)/r₀^2) (Cstar*g^2/r₀^2), BoundedContinuationInputsWithMeanPrefix n (d C)) →
        GeometricTerminalUnmarkedSelectionData P φ W hm ha hα δ strength ν cRough (k₀+1) Breq Dreq := by
  classical
  obtain ⟨Bshoot,hBshoot,hShoot⟩ :=
    exists_eventually_physicalTerminalShooting_of_bounded_ordinary_continuation_weak_cutoff hm hδ hδsmall
  refine ⟨Bshoot,hBshoot,?_⟩
  intro Ω _ P φ W Breq Dreq B D c a α strength Bmass K ν γ cRough z₁ k₀
    hBwidth hWidth hClip hc ha hα hαmax hD hStep hLocal hStrength hCrit hBmass hk₀ hγ hcRough hz₁ hBudget e₃ e₄
  letI : IsProbabilityMeasure (P : Measure Ω) := inferInstance
  obtain ⟨A,Cstar,hA,hCstar,hShoot'⟩ := hShoot hBwidth φ W (K := K) hc ha hα hαmax hD hStep hLocal hγ
    hcRough hStrength hCrit hBmass hk₀ e₃ e₄
  refine ⟨A,Cstar,hA,hCstar,?_⟩
  intro tailConstant zMin zMax weakLower weakRate momentBefore momentJump hCtrl
  let rareRate := physicalTerminalGeometricRareRate strength ν c a
  let Good (ε C : ℝ) : Prop :=
    let L := logCutoff ε
    let r₀ := c*ε
    let g := coupling strength ε
    let S := terminalPhysicalClock c ε
    let s := physicalTerminalShootingClock a S
    let ζ := roughThreshold strength L (k₀+1)
    let n := screeningCount (terminalMicroscopicRadius c ε) a (terminalPhysicalRadius ε)
    let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) (terminalMicroscopicRadius_pos hc ε) ha B δ
    ∀ hε : 0 < ε,
    let d := physicalContinuationData (P : Measure Ω) L m hm (mul_pos hc hε) hα hD.le strength ε
      (φ.sample W ε) (φ.measurable_sample W ε) q s (unitTorusConstantDomain : UnitTorusL2)
      (2*A) (tailConstant ε) (zMin ε) (zMax ε) (weakLower ε) (weakRate ε) (rareRate ε)
      (momentBefore ε C) (momentJump ε C) C
    |C| * r₀^2 ≤ Cstar*g^2 ∧ ζ ∈ Icc (zMin ε) (zMax ε) ∧ weakLower ε ≤ ζ ∧
      cRough ≤ tailConstant ε ∧ cRough ≤ weakRate ε ∧ (∀ j < n, γ ≤ rareRate ε j) ∧
      physicalNormalizedMean (P : Measure Ω) L m hm r₀ hD.le strength ε (φ.sample W ε)
        (φ.measurable_sample W ε) q (unitTorusConstantDomain : UnitTorusL2) (C,S) = 0 ∧
      d.History n ∧ d.MeanPrefix n 1 ∧ (∀ v ∈ Icc (0 : ℝ) 1, d.weakBefore n v)
  have hεOne : ∀ᶠ ε : ℝ in cutoffFilter, ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0)).eventually_lt_const zero_lt_one
  have hExists : ∀ᶠ ε in cutoffFilter, ∃ C, Good ε C := by
    filter_upwards [hCtrl,hShoot',eventually_physicalOrdinary_rgThreshold_covers hStrength.le one_pos K k₀,
      self_mem_nhdsWithin (s := Ioi (0 : ℝ)),hεOne] with ε hCtrl hShoot' hDom hε hOne
    have hε₀ : 0 < ε := hε
    let r₀ := c*ε
    let h₀ := mul_pos hc hε₀
    let S := terminalPhysicalClock c ε
    let L := logCutoff ε
    let g := coupling strength ε
    let n := screeningCount r₀ a (terminalPhysicalRadius ε)
    let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) h₀ ha B δ
    let small := -(Cstar*g^2)/r₀^2
    let large := Cstar*g^2/r₀^2
    have hMicro :
        (⟨terminalMicroscopicRadius c ε,terminalMicroscopicRadius_pos hc ε⟩ : {x : ℝ // 0 < x}) =
          ⟨r₀,h₀⟩ := Subtype.ext (if_pos hε₀)
    have hRare (j : ℕ) (hj : j<n) : γ ≤ rareRate ε j := by
      exact physicalTerminalGeometricRareRate_ge (rFinal := terminalPhysicalRadius ε)
        (B := B) (δ := δ) hc hε₀ hOne ha hBudget ⟨j,hj⟩
    obtain ⟨hMin,hMax,hWeakLower,hTail,hWeakRate,_,hBound⟩ := hCtrl hε₀
    let QData (b : {x : ℝ // 0 < x}) (C : ℝ) :=
      physicalContinuationData (P : Measure Ω) L m hm h₀ hα hD.le strength ε (φ.sample W ε) (φ.measurable_sample W ε)
        (geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) b.property ha B δ)
        (physicalTerminalShootingClock a S) (unitTorusConstantDomain : UnitTorusL2)
        (2*A) (tailConstant ε) (zMin ε) (zMax ε) (weakLower ε) (weakRate ε) (rareRate ε)
        (momentBefore ε C) (momentJump ε C) C
    let Bounded (b : {x : ℝ // 0 < x}) :=
      ∀ C ∈ Icc small large, BoundedContinuationInputsWithMeanPrefix
        (screeningCount b.1 a (terminalPhysicalRadius ε)) (QData b C)
    have hBound' : Bounded ⟨r₀,h₀⟩ := (congrArg Bounded hMicro).mp hBound
    obtain ⟨C,hCI,hZero,_,hHistory,hMean,hWeak,_,_,_⟩ :=
      hShoot' hε₀ (tailConstant ε) (zMin ε) (zMax ε) (weakLower ε) (weakRate ε) (rareRate ε)
        (momentBefore ε) (momentJump ε) hMin hMax hWeakLower hTail hWeakRate hRare hBound'
    have hCabs : |C| ≤ Cstar*g^2/r₀^2 := abs_le.mpr ⟨by
      simpa only [neg_div] using hCI.1,hCI.2⟩
    refine ⟨C,?_⟩
    intro hε'
    let Selected (b : {x : ℝ // 0 < x}) : Prop :=
      let n' := screeningCount b.1 a (terminalPhysicalRadius ε)
      let q' := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) b.property ha B δ
      let d' := QData b C
      (∀ j < n', γ ≤ rareRate ε j) ∧
      physicalNormalizedMean (P : Measure Ω) L m hm r₀ hD.le strength ε (φ.sample W ε)
        (φ.measurable_sample W ε) q' (unitTorusConstantDomain : UnitTorusL2) (C,S) = 0 ∧
      d'.History n' ∧ d'.MeanPrefix n' 1 ∧ (∀ v ∈ Icc (0:ℝ) 1, d'.weakBefore n' v)
    have hh := (congrArg Selected hMicro).mpr (show Selected ⟨r₀,h₀⟩ from ⟨hRare,hZero,hHistory,hMean,hWeak⟩)
    exact ⟨(le_div_iff₀ (sq_pos_of_pos h₀)).mp hCabs,⟨hMin.trans hDom.1,hMax⟩,
      hWeakLower.trans hDom.2.1,hTail,hWeakRate,hh⟩
  let C (ε : ℝ) := if h : ∃ C, Good ε C then Classical.choose h else 0
  have hChosen : ∀ᶠ ε in cutoffFilter, Good ε (C ε) := by
    filter_upwards [hExists] with ε hε
    rw [show C ε = Classical.choose hε by dsimp only [C]; rw [dif_pos hε]]
    exact Classical.choose_spec hε
  let d : PhysicalSelectedTerminalOrdinaryHistory P φ W hm hc ha hα hD B δ strength (k₀+1) C :=
    { rate := γ
      tailRate := cRough
      varianceBound := Bmass
      clippingBound := Cstar
      meanBand := 2*A
      rate_pos := hγ
      tailRate_pos := hcRough
      varianceBound_lt := hBmass
      clippingBound_nonneg := hCstar.le
      meanBand_nonneg := by positivity
      tailConstant := tailConstant
      zMin := zMin
      zMax := zMax
      weakLower := weakLower
      weakRate := weakRate
      rareRate := rareRate
      momentBefore := fun ε => momentBefore ε (C ε)
      momentJump := fun ε => momentJump ε (C ε)
      history := hChosen }
  have hRate : ∀ᶠ ε in cutoffFilter,
      let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) (terminalMicroscopicRadius_pos hc ε) ha B δ
      ∀ i, ldBudget strength ν (scaleFraction ε c (q i).radius) ≤ d.rareRate ε i.val := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε
    change 0 < ε at hε
    let b₀ : {x : ℝ // 0 < x} := ⟨c*ε,mul_pos hc hε⟩
    let b₁ : {x : ℝ // 0 < x} := ⟨terminalMicroscopicRadius c ε,terminalMicroscopicRadius_pos hc ε⟩
    let Rate (b : {x : ℝ // 0 < x}) : Prop :=
      let q := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) b.property ha B δ
      ∀ i, ldBudget strength ν (scaleFraction ε c (q i).radius) ≤ d.rareRate ε i.val
    have hb : b₁ = b₀ := Subtype.ext (if_pos hε)
    have hRate₀ : Rate b₀ := fun i =>
      (physicalTerminalGeometricRareRate_eq_stage (B := B) (δ := δ) (mul_pos hc hε) ha i).ge
    exact (congrArg Rate hb).mpr hRate₀
  obtain ⟨hRare,hTail⟩ := physicalSelectedTerminalHistory_origin_and_rough
    P φ W hm hδ ha hα hc hD (hBshoot.trans hBwidth) hStep C d le_rfl hRate
  have hUpper : ∀ᶠ ε in cutoffFilter, z₁ ≤ d.zMax ε := by
    filter_upwards [hCtrl,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hε hPos
    exact (hε hPos).2.2.2.2.2.1
  exact ⟨B,D,c,hD,hc,C,hWidth,hClip,hLocal,d,z₁,hz₁,hUpper,hRare,hTail⟩

end FixedMass
