import FixedMass.PhysicalTerminalMarkedHighZoomReadouts

/-! The activation failure, reached schedule and ordinary profiles are
retained on one subsequence. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1:ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 9200000 in
set_option maxRecDepth 3500 in
theorem exists_physicalTerminalMarked_highZoom_packet
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
    ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {strength ν c a α D Sclip Aband z₁ K tailRate rareFloor Bmass : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hD : 0 < D)
      (hStep : a^2 ≤ 1+δ/2) (hSize : D*c^2 ≤ 1/8) (hStrength : 0 < strength)
      (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hRate : 0 < rareFloor) (hTailRate : 0 < tailRate) (hk₀ : 1 ≤ k₀)
      (hS : 0 ≤ Sclip) (hAband : 0 ≤ Aband) (hz₁ : 0 < z₁) (hK : 1 ≤ K)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1))
      (tailConstant weakLower weakRate : ℝ → ℝ)
      (momentBefore momentJump : ℝ → ℝ → ℕ → ℝ → Prop),
    let I (ε : ℝ) := {C : ℝ // 0 < ε ∧ |C| * (c*ε)^2 ≤ Sclip*(coupling strength ε)^2}
    let N (ε : ℝ) := screeningCount (c*ε) a (terminalPhysicalRadius ε)
    let q (ε : ℝ) (hε : 0 < ε) :=
      geometricScreeningSteps (rFinal := terminalPhysicalRadius ε) (mul_pos hc hε) ha B δ
    let s (ε : ℝ) := physicalTerminalShootingClock a (terminalPhysicalClock c ε)
    let data (ε : ℝ) (p : I ε) := physicalContinuationData P (logCutoff ε) m hm
      (mul_pos hc p.2.1) hα hD.le strength ε (φ.sample W ε) (φ.measurable_sample W ε)
      (q ε p.2.1) (s ε) (unitTorusConstantDomain : UnitTorusL2) Aband (tailConstant ε)
      (roughThreshold strength (logCutoff ε) k₀) z₁ (weakLower ε) (weakRate ε)
      (physicalTerminalGeometricRareRate strength ν c a ε) (momentBefore ε p.1) (momentJump ε p.1) p.1
    let J (ε : ℝ) := Σ p : I ε, PhysicalMarkedContinuationObservation (data ε p) (N ε)
    ∀ (ε : ℕ → ℝ) (j : ∀ n, J (ε n)),
    let C (n : ℕ) := (j n).1.1
    let hε (n : ℕ) := (j n).1.2.1
    let i (n : ℕ) : Fin (N (ε n)) := ⟨(j n).2.stage,(j n).2.stage_lt⟩
    let qFull (n : ℕ) := q (ε n) (hε n)
    let U₀ (n : ℕ) := clampedScreeningInitial hD.le strength (ε n) (C n) (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
    let r (n : ℕ) := (qFull n (i n)).radius
    (hCutoff : Tendsto ε atTop cutoffFilter) → (hε₁ : ∀ n, ε n < 1) →
    (∀ n, (data (ε n) (j n).1).rareBound (i n).val/2 < (data (ε n) (j n).1).activationProbability (i n).val) →
    (∀ᶠ n in atTop, weakLower (ε n) ≤ K*roughThreshold strength (logCutoff (ε n)) k₀ ∧
      tailRate ≤ tailConstant (ε n) ∧ tailRate ≤ weakRate (ε n) ∧
      ∀ p < N (ε n), rareFloor ≤ physicalTerminalGeometricRareRate strength ν c a (ε n) p) →
    (∀ᶠ n in atTop, let d := data (ε n) (j n).1;
      d.StrictRough (d.tailBefore 0 0) ∧
      ∀ p ≤ N (ε n), d.History p → d.Rough (d.tailBefore p 0) → ∀ v ∈ Icc (0:ℝ) 1, d.weakBefore p v) →
    Tendsto (fun n ↦ ε n/r n) atTop (𝓝 (0:ℝ)) →
    ∀ {tLim : ℝ}, tLim ∈ Icc 0 1 →
    Tendsto (fun n ↦ scaleFraction (ε n) c (r n)) atTop (𝓝 tLim) →
    ∃ f : PhysicalMarkedHighZoomClock c a α ε qFull i,
      (∀ n, PhysicalOrdinaryReachedWindow P hm (mul_pos hc (hε (f.θ n))) hα (logCutoff (ε (f.θ n))) δ a B
        ((5/2)*B*(a/(a-1))+φ.radius/c) (ε (f.θ n)*φ.radius) tailRate rareFloor 1
        (K*roughThreshold strength (logCutoff (ε (f.θ n))) k₀) z₁ (f.T n) (U₀ (f.θ n)) (f.qHead n)) ∧
      (∀ n, (f.scales.L n)⁻¹ = r (f.θ n)) ∧
      (∀ n, (data (ε (f.θ n)) (j (f.θ n)).1).rareBound (i (f.θ n)).val/2 <
        (data (ε (f.θ n)) (j (f.θ n)).1).activationProbability (i (f.θ n)).val) ∧
      (∀ᶠ n in atTop, c*ε (f.θ n) ≤ terminalPhysicalRadius (ε (f.θ n)) ∧
        terminalPhysicalRadius (ε (f.θ n)) ≤ 2 ∧ B*terminalPhysicalRadius (ε (f.θ n)) ≤ 8) ∧
      (let ε' := ε ∘ f.θ
      let L' (n : ℕ) := logCutoff (ε' n)
      let r₀ (n : ℕ) := c*ε' n
      let ρ (n : ℕ) := (L' n)^(-(20:ℝ))*(r₀ n*Real.exp (f.T n))
      let hρ (n : ℕ) := mul_pos
        (Real.rpow_pos_of_pos (logCutoff_pos (hε (f.θ n)) (hε₁ (f.θ n))) _)
        (mul_pos (mul_pos hc (hε (f.θ n))) (Real.exp_pos (f.T n)))
      let qStart (n : ℕ) := f.qHead n ∘ Fin.castLE (f.headStart_lt n).le
      let μ (n : ℕ) := physicalScreeningProductLaw P (L' n) (qStart n)
      let V (n : ℕ) := effectivePotential (cutoffGreen m ((ρ n)^2) hm (pow_pos (hρ n) 2)) ∘
        (physicalScreeningOnProduct m hm (U₀ (f.θ n)) (qStart n)).operator
      let Y (n : ℕ) w := kernelPair (V n w) (torusOperatorFourierBasis 1 0) (torusOperatorFourierBasis 1 0)
      (f.mode=true → Tendsto (fun n ↦ (L' n:ℂ)*physicalTestedCovariance (μ n) (Y n) (Y n))
        atTop (𝓝 (varianceFlow strength tLim : ℂ))) ∧
      (∃ (A₀ D₀ : ℕ → ℝ), Tendsto A₀ atTop (𝓝 0) ∧ Tendsto D₀ atTop (𝓝 0) ∧
        ∀ᶠ n in atTop, ∀ k,
        let qCut := f.qHead n ∘ Fin.castLE (Nat.sub_le (i (f.θ n)).val k)
        let νCut := physicalScreeningProductLaw P (L' n) qCut
        let b := Real.exp (f.stop k n)*r₀ n
        let hb := mul_pos (Real.exp_pos (f.stop k n)) (mul_pos hc (hε (f.θ n)))
        let VCut := effectivePotential (cutoffGreen m (b^2) hm (pow_pos hb 2)) ∘
          (physicalScreeningValidOnProduct hm (U₀ (f.θ n)) qCut).operator
        let FCut := physicalRelativeCumulant νCut (mul_pos hα (sq_pos_of_pos hb)) (fun _ : Fin 1 ↦ VCut)
          physicalMeanEndpointOrder
        |physicalNormalizedMean P (L' n) m hm (r₀ n) hD.le strength (ε' n)
          (φ.sample W (ε' n)) (φ.measurable_sample W (ε' n)) qCut
          (unitTorusConstantDomain : UnitTorusL2) (C (f.θ n),f.stop k n)| ≤ A₀ n ∧
        ordinaryCumulantNorm 1 b (removeCumulantDiagonal (α*b^2) FCut) ≤ D₀ n)) := by
  obtain ⟨Bwin,hBwin,hWin⟩ := exists_physicalTerminalMarked_highZoom_intake hm hδ hδsmall
  obtain ⟨Bread,hBread,hRead⟩ := exists_physicalTerminalMarked_highZoom_readouts hm hδ hδsmall
  refine ⟨max Bwin Bread,hBwin.trans (le_max_left _ _),?_⟩
  intro B hBwidth Ω _ P _ φ W strength ν c a α D Sclip Aband z₁ K tailRate rareFloor Bmass k₀
    hc ha hα hα' hD hStep hSize hStrength hCrit hBmass hRate hTailRate hk₀ hS hAband hz₁ hK e₃ e₄
    tailConstant weakLower weakRate momentBefore momentJump I N q s data J
    ε j C hε i qFull U₀ r hCutoff hε₁ hFail hPar hHistory hZoom tLim htLim hFraction
  have hBwin' : Bwin ≤ B := (le_max_left _ _).trans hBwidth
  have hBread' : Bread ≤ B := (le_max_right _ _).trans hBwidth
  obtain ⟨f,hWindow,hObserved,hSameFail,hGeom⟩ := hWin hBwin' φ W hc ha hα hD.le hStep hSize hStrength hz₁ hK
    tailConstant weakLower weakRate momentBefore momentJump ε j hCutoff hε₁ hFail hPar hHistory hZoom
  have hReadouts := hRead hBread' φ W hc ha hα hα' hD hStep hSize hStrength hCrit hBmass hRate hTailRate hk₀ hS hAband
    hz₁ hK e₃ e₄ tailConstant weakLower weakRate momentBefore momentJump ε j hCutoff hε₁ hPar hHistory htLim hFraction f
  exact ⟨f,hWindow,hObserved,hSameFail,hGeom,hReadouts⟩

end FixedMass

