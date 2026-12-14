import FixedMass.PhysicalTerminalOrdinaryContinuation
import FixedMass.PhysicalTerminalOrdinaryStatistics
import FixedMass.PhysicalTerminalSupply

/-! A selected continuation history produces the terminal ordinary
statistics on the same geometric supply used in screening removal. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Classical InnerProductSpace Topology

noncomputable section
namespace FixedMass

local instance physicalTerminalOrdinaryStatisticsFromHistoryUnitFact : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6700000 in
theorem exists_physicalTerminalOrdinaryStatistics_of_continuation_history
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
      {c a α Bclamp rate tailRate strength Bmass : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hClamp : 0 < Bclamp)
      (hStep : a^2 ≤ 1+δ/2) (hSize : Bclamp*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hk₀ : 1 ≤ k₀)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1))
      {Aclip Aband : ℝ} (hAclip : 0 ≤ Aclip) (hAband : 0 ≤ Aband)
      (C tailConstant zMin zMax weakLower weakRate : ℝ → ℝ) (rareRate : ℝ → ℕ → ℝ)
      (momentBefore momentJump : ℝ → ℕ → ℝ → Prop),
      let n (ε : ℝ) := screeningCount (terminalMicroscopicRadius c ε) a (terminalPhysicalRadius ε)
      let q (ε : ℝ) : Fin (n ε) → ScreeningRadius := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
        (terminalMicroscopicRadius_pos hc ε) ha B δ
      (∀ᶠ ε in cutoffFilter,
        let L := logCutoff ε
        let r₀ := c*ε
        let g := coupling strength ε
        let S := terminalPhysicalClock c ε
        let s := physicalTerminalShootingClock a S
        let ζ := roughThreshold strength L k₀
        ∀ hε : 0 < ε,
        let hr₀ := mul_pos hc hε
        let d := physicalContinuationData (P : Measure Ω) L m hm hr₀ hα hClamp.le strength ε
          (φ.sample W ε) (φ.measurable_sample W ε) (q ε) s (unitTorusConstantDomain : UnitTorusL2)
          Aband (tailConstant ε) (zMin ε) (zMax ε) (weakLower ε) (weakRate ε) (rareRate ε)
          (momentBefore ε) (momentJump ε) (C ε)
        |C ε| * r₀^2 ≤ Aclip*g^2 ∧ ζ ∈ Icc (zMin ε) (zMax ε) ∧ weakLower ε ≤ ζ ∧
        tailRate ≤ tailConstant ε ∧ tailRate ≤ weakRate ε ∧ (∀ j < n ε, rate ≤ rareRate ε j) ∧
        physicalNormalizedMean (P : Measure Ω) L m hm r₀ hClamp.le strength ε (φ.sample W ε)
          (φ.measurable_sample W ε) (q ε) (unitTorusConstantDomain : UnitTorusL2) (C ε,S) = 0 ∧
        d.History (n ε) ∧ d.MeanPrefix (n ε) 1 ∧ (∀ v ∈ Icc (0:ℝ) 1, d.weakBefore (n ε) v)) →
      let μ (ε : ℝ) := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
      let r := terminalPhysicalRadius
      let hr := terminalPhysicalRadius_pos
      let D (ε : ℝ) := physicalMixedVZOperators φ W m ((r ε)^2) hm (pow_pos (hr ε) 2)
        hClamp.le strength ε (C ε) (q ε)
      let X (ε : ℝ) (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := torusOperatorKernelCoeff (D ε 0 p) 0 0
      physicalTerminalWeightedMeanData (strength := strength) P hm hα hClamp.le φ W n q C ∧
      Tendsto (fun ε ↦ physicalTestedCovariance (μ ε) (X ε) (X ε)/(coupling strength ε : ℂ)^2)
        cutoffFilter (𝓝 ((discriminant strength)⁻¹ : ℂ)) := by
  obtain ⟨B₁,hB₁,hOrd⟩ := exists_eventually_physicalTerminalOrdinaryContinuation_control hm hδ hδsmall
  obtain ⟨B₂,hB₂,hGap⟩ := exists_eventually_physicalTerminalSchedule_gap_width_ge hm hδ hδsmall
  let B₀ := max B₁ B₂
  refine ⟨B₀,hB₁.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P φ W c a α Bclamp rate tailRate strength Bmass k₀
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
    Aclip Aband hAclip hAband C tailConstant zMin zMax weakLower weakRate rareRate momentBefore momentJump n q
    hHistory μ r hr D X
  have hB := hB₁.trans ((le_max_left B₁ B₂).trans hBwidth)
  have hB' := (by norm_num : (0:ℝ) ≤ 16).trans hB
  have hBmass₀ := (inv_nonneg.mpr (discriminant_pos hStrength hCrit).le).trans hBmass.le
  obtain ⟨Z,hZ,hOrd⟩ := hOrd ((le_max_left B₁ B₂).trans hBwidth) φ W
    hc ha hα hα' hClamp hStep hSize hRate hTailRate hStrength hCrit hBmass hk₀ e₃ e₄
  obtain ⟨p,E,Y,D₀,K,hE,hY,hD₀,hK,hOrd⟩ := hOrd hAclip hAband
  have hSmall : Tendsto (fun ε ↦ Aclip*(coupling strength ε)^2) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2:ℕ) ≠ 0),mul_zero] using
      ((coupling_tendsto_real_cutoff_zero strength).pow 2).const_mul Aclip
  refine physicalTerminalOrdinaryStatistics_of_clock_bounds P φ W hm hδ hα hc hClamp.le
    hStrength hCrit hE (mul_nonneg hY (zero_le_one.trans hK)) hBmass₀ p n q C ?_
  filter_upwards [hOrd,hGap ((le_max_right B₁ B₂).trans hBwidth) φ W hc ha hα hClamp.le hStep hSize strength,
    eventually_physicalTerminalShootingClock_geometry φ hc ha hα hδ hB' hStep,
    hSmall.eventually_le_const (by norm_num : (0:ℝ) < 1/8),hHistory]
    with ε hOrd hGap hClock hSmall hHistory
  intro L g R hR r₀ S ht hε ht₀ μ' init U raw V Vraw
  let hr₀ := mul_pos hc hε
  let N := screeningCount r₀ a R
  let q₀ := geometricScreeningSteps (rFinal := R) hr₀ ha B δ
  let s := physicalTerminalShootingClock a S
  let G := fun j ↦ physicalScreeningPrefixes q₀ ⟨r₀,hr₀,B*r₀,δ⟩ j
  let rMicro : {b : ℝ // 0 < b} := ⟨terminalMicroscopicRadius c ε,terminalMicroscopicRadius_pos hc ε⟩
  let rActual : {b : ℝ // 0 < b} := ⟨r₀,hr₀⟩
  have hrMicro : rMicro = rActual := Subtype.ext (if_pos hε)
  let N' (b : {b : ℝ // 0 < b}) := screeningCount b.val a R
  let Q' (b : {b : ℝ // 0 < b}) : Fin (N' b) → ScreeningRadius :=
    geometricScreeningSteps (rFinal := R) b.property ha B δ
  obtain ⟨hTerm,hζ,hζW,hTailRate',hWeakRate',hRare,hMean,hHist,hPrefix,hWeak⟩ := hHistory hε
  have hN : n ε = N := congrArg N' hrMicro
  have hQ : G N = q₀ := by
    change physicalScreeningPrefixes q₀ ⟨r₀,hr₀,B*r₀,δ⟩ N = q₀
    rw [physicalScreeningPrefixes_of_le q₀ _ (le_refl N)]
    funext j
    exact congrArg q₀ (Fin.ext rfl)
  have hEnd : s (N+1) = S := (hClock hε).2.2.1
  have hClockR : Real.exp S*r₀ = R := terminalPhysicalClock_radius_eq hc hε
  have hAff : s N+(s (N+1)-s N)*(1:ℝ) = S := by rw [hEnd]; ring
  have hMaybe := (hGap hε (C ε) (hTerm.trans hSmall)).2
  let HistP (b : {b : ℝ // 0 < b}) :=
    let d := physicalContinuationData (P : Measure Ω) L m hm hr₀ hα hClamp.le strength ε
      (φ.sample W ε) (φ.measurable_sample W ε) (Q' b) s (unitTorusConstantDomain : UnitTorusL2)
      Aband (tailConstant ε) (zMin ε) (zMax ε) (weakLower ε) (weakRate ε) (rareRate ε)
      (momentBefore ε) (momentJump ε) (C ε)
    d.History (N' b) ∧ d.MeanPrefix (N' b) 1 ∧ ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore (N' b) v
  have hHistP : HistP rMicro := ⟨hHist,hPrefix,hWeak⟩
  have hActual : HistP rActual := hrMicro ▸ hHistP
  have hEndpoint := hOrd hε (C ε) hTerm (tailConstant ε) (zMin ε) (zMax ε) (weakLower ε) (weakRate ε)
    (rareRate ε) (momentBefore ε) (momentJump ε) hζ hζW hTailRate' hWeakRate'
    (by simpa only [hN] using hRare) N le_rfl 1 ⟨zero_le_one,le_rfl⟩
    hActual.1 hActual.2.1 hActual.2.2
  have hCov := hEndpoint.2.1
  have hY' := hEndpoint.2.2.2.2.2.1
  let T := s N+(s (N+1)-s N)*1
  let fresh := physicalScreeningOnProduct m hm init (G N)
  let tuned := physicalScreeningValidOnProduct hm init (G N)
  let hθ := mul_pos hα (sq_pos_of_pos (mul_pos (Real.exp_pos T) hr₀))
  let hθ₀ := mul_pos hα (cutoffTime_pos hr₀ T)
  let μ₀ := physicalScreeningProductLaw (P : Measure Ω) L (G N)
  change ‖physicalArityFullMass μ₀ hθ (ordinaryEffectivePath hm r₀ fresh.operator T) 2 -
      (covarianceClockReference strength L T : ℂ)‖ ≤
      E*covarianceClockErrorRate strength (2*p) L R*Real.exp ((2*rgCoefficient*(Bmass*g^2))*T) at hCov
  change ordinaryCumulantNorm 1 (Real.exp T*r₀) (removeCumulantDiagonal (α*cutoffTime r₀ T)
      (physicalRelativeCumulant μ₀ hθ₀ (fun _ : Fin 1 ↦ ordinaryEffectivePath hm r₀ tuned.operator T)
        physicalMeanEndpointOrder)) ≤ Y*(K*(1+Real.log L)^p)*g^2 at hY'
  let EndpointP (b : {b : ℝ // 0 < b}) :=
    let U' := physicalScreeningValidOnProduct hm init (Q' b)
    let V' := ordinaryEffectivePath hm r₀ U'.operator S
    let raw' := physicalScreeningOnProduct m hm init (Q' b)
    let Vraw' := ordinaryEffectivePath hm r₀ raw'.operator S
    let μ' := physicalScreeningProductLaw (P : Measure Ω) L (Q' b)
    (∀ p, physicalScreeningGapAt m hm hR δ (U'.operator p)) ∧
      ‖physicalArityFullMass μ' ht Vraw' 2-(covarianceClockReference strength L S : ℂ)‖ ≤
        E*covarianceClockErrorRate strength (2*p) L R*Real.exp ((2*rgCoefficient*(Bmass*g^2))*S) ∧
      ordinaryCumulantNorm 1 R (removeCumulantDiagonal (α*cutoffTime r₀ S)
        (physicalRelativeCumulant μ' ht₀ (fun _ : Fin 1 ↦ V') physicalMeanEndpointOrder)) ≤
        (Y*K)*(1+Real.log L)^p*g^2
  have hTS : T = S := hAff
  let μA := physicalScreeningProductLaw (P : Measure Ω) L q₀
  let VA := ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm init q₀).operator S
  let VAr := ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm init q₀).operator S
  have hμA : μ₀ = μA := congrArg (physicalScreeningProductLaw (P : Measure Ω) L) hQ
  have hVA : ordinaryEffectivePath hm r₀ tuned.operator T = VA := by
    change ordinaryEffectivePath hm r₀ (physicalScreeningValidOnProduct hm init (G N)).operator T = _
    rw [hQ,hTS]
  have hVAr : ordinaryEffectivePath hm r₀ fresh.operator T = VAr := by
    change ordinaryEffectivePath hm r₀ (physicalScreeningOnProduct m hm init (G N)).operator T = _
    rw [hQ,hTS]
  have hRT : Real.exp T*r₀ = R := (congrArg (fun t : ℝ ↦ Real.exp t*r₀) hTS).trans hClockR
  have hθeq : α*(Real.exp T*r₀)^2 = α*R^2 := congrArg (fun r : ℝ ↦ α*r^2) hRT
  have hHeq : α*cutoffTime r₀ T = α*cutoffTime r₀ S := congrArg (fun t : ℝ ↦ α*cutoffTime r₀ t) hTS
  have hb : physicalArityFullMass μ₀ hθ (ordinaryEffectivePath hm r₀ fresh.operator T) 2 =
      physicalArityFullMass μA ht VAr 2 := by
    rw [hμA,hVAr]
    unfold physicalArityFullMass
    rw [physicalHeatCumulant_eq_of_time_eq _ hθ ht hθeq]
  have hF : physicalRelativeCumulant μ₀ hθ₀ (fun _ : Fin 1 ↦ ordinaryEffectivePath hm r₀ tuned.operator T)
        physicalMeanEndpointOrder =
      physicalRelativeCumulant μA ht₀ (fun _ : Fin 1 ↦ VA) physicalMeanEndpointOrder := by
    rw [hμA,hVA]
    unfold physicalRelativeCumulant
    rw [physicalHeatCumulant_eq_of_time_eq _ hθ₀ ht₀ hHeq]
  rw [hb,hTS] at hCov
  rw [hF,hHeq,hRT] at hY'
  have hStats : EndpointP rActual := by
    refine ⟨hMaybe,?_,?_⟩
    · exact hCov
    · exact hY'.trans_eq (by ring)
  have hStats' : EndpointP rMicro := hrMicro.symm ▸ hStats
  exact ⟨hStats'.1,hMean,hStats'.2⟩

end FixedMass
