import FixedMass.PhysicalRoughJumpAfterMargin
import FixedMass.PhysicalContinuationData
import FixedMass.PhysicalLateStagePrefixBounds

/-! The margin estimate on a reached interval supplies the strict rough
field for every actual partial insertion of that stage. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass

noncomputable section
namespace FixedMass

set_option maxHeartbeats 3700000 in
set_option maxRecDepth 3500 in
theorem eventually_physicalContinuationData_jumpStrict_of_pre_margin
    {m δ α B c strength before rate z₁ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α)
    (hB : 16 ≤ B) (hc : 0 < c) (hStrength : 0 < strength)
    (hRate : 0 ≤ rate) (hBefore : rate < before) (hRateRare : rate*z₁^2 < c/2) {k : ℕ} (hk : 1 ≤ k) :
    ∀ᶠ L : ℝ in atTop,
      ∀ {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P] {n : ℕ}
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {Bclamp ε r₀ : ℝ} (hBclamp : 0 ≤ Bclamp) (hε : 0 < ε) (hr₀ : 0 < r₀)
      (counterterm : ℝ) (q : Fin n → ScreeningRadius) (s : ℕ → ℝ) (f : UnitTorusL2)
      (meanConstant zMin zMax weakLower weakRate : ℝ) (rareRate : ℕ → ℝ)
      (momentBefore momentJump : ℕ → ℝ → Prop),
      let d := physicalContinuationData P L m hm hr₀ hα hBclamp strength ε
        (φ.sample W ε) (φ.measurable_sample W ε) q s f
        meanConstant rate zMin zMax weakLower weakRate rareRate momentBefore momentJump counterterm
      let U := clampedScreeningInitial hBclamp strength ε counterterm (φ.sample W ε) (φ.measurable_sample W ε)
      roughThreshold strength L k ≤ zMin → zMax ≤ z₁ →
      ∀ (i : ℕ) (hi : i < n),
        let Q := q ⟨i,hi⟩
        let r := Q.radius
        let hr := Q.radius_pos
        r ≤ 1 → 2*Real.pi*r ≤ 1 → 4*(α*r^2) ≤ 1 →
        Q.width = B*r → Q.width ≤ 8 → 0 < Q.delta → cutoffTime r₀ (s (i+1)) = r^2 →
        d.activationProbability i ≤ Real.exp (-(c*L)) →
        (∀ w, physicalScreeningGapAt m hm hr δ
          ((physicalScreeningValidOnProduct hm U (q ∘ Fin.castLE hi.le)).operator w)) →
        (∀ z ∈ Icc zMin zMax, d.tailBefore i 1 (7*z/8) ≤ Real.exp (-(before*L*z^2))) →
        ∀ θ ≥ 0, d.StrictRough (d.tailDuringJump i θ) := by
  filter_upwards [eventually_physicalInsertedRoughTail_strict_of_pre_margin hm hδ hα hB hc hStrength
    hRate hBefore hRateRare hk] with L hL
  intro Ω _ P _ n φ W Bclamp ε r₀ hBclamp hε hr₀ C q s f meanConstant zMin zMax weakLower weakRate rareRate
    momentBefore momentJump d U hzMin hzMax i hi Q r hr hr₁ hπ hTime hWidth hSmall hDel hCut hActivation hValid
    hPre θ hθ z hz
  let p := physicalStagePrefix q ⟨i,hi⟩
  have hQ : p (Fin.last i) = Q := rfl
  have hPrefix : p ∘ Fin.castSucc = q ∘ Fin.castLE hi.le := by
    funext j
    exact congrArg q (Fin.ext rfl)
  have hClock : s i+(s (i+1)-s i)*1 = s (i+1) := by ring
  have hz' : z ∈ Icc (roughThreshold strength L k) z₁ := ⟨hzMin.trans hz.1,hz.2.trans hzMax⟩
  have hActualPre := hPre z hz
  change (if hj : i ≤ n then
    physicalOrdinaryRoughTail P L m hm hr₀ hα U (q ∘ Fin.castLE hj)
      (s i+(s (i+1)-s i)*1) (7*z/8) else 0) ≤ _ at hActualPre
  rw [dif_pos hi.le,hClock,← hPrefix] at hActualPre
  have hAct : physicalContinuationActivationProbability P L m hm U p ≤ Real.exp (-(c*L)) := by
    simpa only [d,physicalContinuationData,dif_pos hi,p] using hActivation
  let ν := physicalScreeningProductLaw P L (p ∘ Fin.castSucc)
  let U₀ := physicalScreeningOnProduct m hm U (p ∘ Fin.castSucc)
  have hAct' : ν {w | screeningEnergy m hm (p (Fin.last i)) U₀ w 0 < 5*(p (Fin.last i)).delta} ≤
      ENNReal.ofReal (Real.exp (-(c*L))) := by
    rw [← ofReal_measureReal (μ := ν)]
    exact ENNReal.ofReal_le_ofReal hAct
  have hValid' : ∀ w, physicalScreeningGapAt m hm (p (Fin.last i)).radius_pos δ
      ((physicalScreeningValidOnProduct hm U (p ∘ Fin.castSucc)).operator w) := by
    rw [hQ,hPrefix]
    exact hValid
  have hGap := ae_physicalScreeningOnProduct_gap_of_valid (P := P) hm (p (Fin.last i)).radius_pos L U
    (p ∘ Fin.castSucc) hValid'
  have h := hL φ W hBclamp hε hr₀ C p (s (i+1)) θ hr₁ hπ hTime hWidth hSmall hDel hCut hAct'
    hGap hθ hz' hActualPre
  simpa only [d,physicalContinuationData,dif_pos hi,p,ContinuationData.roughBound,neg_mul] using h

end FixedMass

