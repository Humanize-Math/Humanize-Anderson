import FixedMass.PhysicalMarkedEarlierFromHistory
import FixedMass.PhysicalMarkedEarlierClock
import FixedMass.RareMarkedPrefixResponseLimits

/-! The two deterministic limits in the marked Gram proof come from the
reached, valid prefixes of the same geometrically screened clock. -/

open Filter Function MeasureTheory PAM4D Set
open scoped FixedMass Topology

noncomputable section
namespace FixedMass

local instance : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 6300000 in
set_option maxRecDepth 3500 in
theorem exists_physicalMarked_earlierGram_limits_of_history
    {m δ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) :
    ∃ B₀ : ℝ, 16 ≤ B₀ ∧
      ∀ {B : ℝ} (hBwidth : B₀ ≤ B) {Ω : Type} [MeasurableSpace Ω] {P : Measure Ω} [IsProbabilityMeasure P]
      (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
      {c a α D rate tailRate strength Bmass K Cstar Aband z₁ tlim : ℝ} {k₀ : ℕ}
      (hc : 0 < c) (ha : 1 < a) (hα : 0 < α) (hα' : α ≤ 1/4) (hD : 0 < D)
      (hStep : a^2 ≤ 1+δ/2) (hSize : D*c^2 ≤ 1/8) (hRate : 0 < rate) (hTailRate : 0 < tailRate)
      (hStrength : 0 < strength) (hCrit : strength < lambdaCritical) (hBmass : (discriminant strength)⁻¹ < Bmass)
      (hClip : 0 ≤ Cstar) (hMean : 0 ≤ Aband) (hz₁ : 0 < z₁) (hk₀ : 1 ≤ k₀) (hLim : tlim ≤ 1)
      (e₃ : Fin 3 × Bool ≃ Fin ((2*3-1)+1)) (e₄ : Fin 4 × Bool ≃ Fin ((2*4-1)+1)),
      ∀ (ε C : ℕ → ℝ) (hε₀ : ∀ n, 0 < ε n) (hεlim : Tendsto ε atTop cutoffFilter) (head : ℕ → ℕ),
      let r₀ (n : ℕ) := c*ε n
      let N (n : ℕ) := screeningCount (r₀ n) a (terminalPhysicalRadius (ε n))
      ∀ hHead : ∀ n, head n < N n,
      let q (n : ℕ) := geometricScreeningSteps (rFinal := terminalPhysicalRadius (ε n)) (mul_pos hc (hε₀ n)) ha B δ
      let L (n : ℕ) := logCutoff (ε n)
      let cut (j n : ℕ) := head n-j
      let hcut (j n : ℕ) : cut j n ≤ N n := (Nat.sub_le _ _).trans (hHead n).le
      let p (j n : ℕ) := q n ∘ Fin.castLE (hcut j n)
      let μ (j n : ℕ) := physicalScreeningProductLaw P (L n) (p j n)
      let init (n : ℕ) := clampedScreeningInitial hD.le strength (ε n) (C n) (φ.sample W (ε n)) (φ.measurable_sample W (ε n))
      let U (j n : ℕ) := physicalScreeningValidOnProduct hm (init n) (p j n)
      ∀ (τ stop : ℕ → ℕ → ℝ) (hτ₀ : ∀ j n, 0 < τ j n),
      ∀ (tailConstant zMin zMax weakLower weakRate : ℕ → ℝ) (rareRate : ℕ → ℕ → ℝ)
        (momentBefore momentJump : ℕ → ℕ → ℝ → Prop),
      let ζ (n : ℕ) := roughThreshold strength (L n) k₀
      let d (n : ℕ) := physicalContinuationData P (L n) m hm (mul_pos hc (hε₀ n)) hα hD.le strength (ε n)
        (φ.sample W (ε n)) (φ.measurable_sample W (ε n)) (q n) (physicalTerminalShootingClock a (terminalPhysicalClock c (ε n)))
        (unitTorusConstantDomain : UnitTorusL2) Aband (tailConstant n) (zMin n) (zMax n) (weakLower n) (weakRate n)
        (rareRate n) (momentBefore n) (momentJump n) (C n)
      (∀ j > 0, ∀ n, stop j n = ((cut j n:ℕ):ℝ)*Real.log a) →
      (∀ j > 0, ∀ n, τ j n = cutoffTime (r₀ n) (stop j n)) →
      Tendsto (fun n ↦ scaleFraction (ε n) c ((q n ⟨head n,hHead n⟩).radius)) atTop (𝓝 tlim) →
      (∀ᶠ n in atTop, |C n| * (r₀ n)^2 ≤ Cstar*(coupling strength (ε n))^2 ∧
        zMin n ≤ ζ n ∧ z₁ ≤ zMax n ∧ weakLower n ≤ K*ζ n ∧ tailRate ≤ tailConstant n ∧ tailRate ≤ weakRate n ∧
        (∀ j < N n, rate ≤ rareRate n j) ∧
        (d n).StrictRough ((d n).tailBefore 0 0) ∧ (∀ j < N n, (d n).tailBefore (j+1) 0 = (d n).tailDuringJump j 1) ∧
        (∀ j ≤ N n, (d n).History j → (d n).Rough ((d n).tailBefore j 0) →
          ∀ u ∈ Icc (0:ℝ) 1, (d n).weakBefore j u) ∧ (d n).History (head n) ∧ (d n).MeanPrefix (head n) 1) →
      let J (j n : ℕ) := effectiveMarked (cutoffGreen m (τ j n) hm (hτ₀ j n)) ∘ (U j n).operator
      let e := torusOperatorMode 1 (0:Grid 4)
      Tendsto (fun v : ℕ × ℕ => (∫ ω,kernelPair (J v.1 v.2 ω) e e ∂μ v.1 v.2).re)
        rareIteratedLimit (𝓝 (responseFlow strength tlim)) ∧
      Tendsto (fun v : ℕ × ℕ => scaledCumulantNorm 0 (Real.sqrt (τ v.1 v.2))
        (removeCumulantDiagonal (α*τ v.1 v.2)
          (physicalRelativeCumulant (μ v.1 v.2) (mul_pos hα (hτ₀ v.1 v.2))
            (fun _ : Fin 1 => J v.1 v.2) physicalMeanEndpointOrder))) rareIteratedLimit (𝓝 0) := by
  obtain ⟨B₀,hB₀,hEarlier⟩ := exists_eventually_physicalMarkedEarlier_response_and_projected_of_history hm hδ hδsmall
  refine ⟨B₀,hB₀,?_⟩
  intro B hBwidth Ω _ P _ φ W c a α D rate tailRate strength Bmass K Cstar Aband z₁ tlim k₀
    hc ha hα hα' hD hStep hSize hRate hTailRate hStrength hCrit hBmass hClip hMean hz₁ hk₀ hLim e₃ e₄
    ε C hε₀ hεlim head r₀ N hHead q L cut hcut p μ init U τ stop hτ₀ tailConstant zMin zMax weakLower weakRate
    rareRate momentBefore momentJump ζ d hStop hτ hFraction hReached J e
  have hB := ((by norm_num : (0:ℝ) ≤ 16).trans hB₀).trans hBwidth
  have hL : Tendsto (logCutoff ∘ ε) atTop atTop := tendsto_logCutoff_atTop.comp hεlim
  have hR := tendsto_terminalPhysicalRadius_zero.comp hεlim
  have hHeadClock : ∀ᶠ n in atTop, ((head n+1:ℕ):ℝ)*Real.log a ≤ L n :=
    (hεlim.eventually (eventually_physicalMarked_focus_clock_le_logCutoff φ hc ha hα hδ hB hStep)).mono
      fun n hn ↦ hn (hε₀ n) (head n) (hHead n)
  have hClock (j : ℕ) (hj : 0 < j) : Tendsto (fun n ↦ stop j n/L n) atTop (𝓝 tlim) := by
    let r (n : ℕ) := (q n ⟨head n,hHead n⟩).radius
    have h := (tendsto_physicalMarked_earlierStage_clock_fraction ε r head hc ha hε₀ hL
      (fun _ ↦ rfl) hHeadClock hFraction j).2
    exact h.congr fun n ↦ congrArg (· / L n) (hStop j hj n).symm
  obtain ⟨power,Cf,CY,_,_,hEarlier⟩ := hEarlier hBwidth φ W hc ha hα hα' hD hStep hSize hRate hTailRate
    hStrength hCrit hBmass hClip hMean hz₁ hk₀ e₃ e₄
  letI (j n : ℕ) : IsProbabilityMeasure (μ j n) := physicalScreeningProductLaw_isProbabilityMeasure P (L n) (p j n)
  refine tendsto_physicalMarked_prefix_scalar_and_projected_of_rate_with_error_radius μ hm hα hc hStrength hCrit hLim ε
    hε₀ hL τ stop (fun _ n ↦ terminalPhysicalRadius (ε n)) hτ₀ U (fun _ ↦ Cf) (fun _ ↦ CY) power
    (fun j hj ↦ .of_forall (hτ j hj)) (fun _ _ ↦ hR) hClock ?_ ?_
  all_goals
    intro j hj
    filter_upwards [hεlim.eventually hEarlier,hReached] with n hStep' hData
    obtain ⟨hCounter,hzMin,hzMax,hLower,hTail,hWeakRate,hRare,hInit,hNext,hWeak,hHistory,hPrefix⟩ := hData
    obtain ⟨hHistory',hMean',hWeak'⟩ := ContinuationData.earlierStage_entry (hHead n).le (Nat.sub_le _ _)
      hInit hNext hWeak hHistory hPrefix
    have h := hStep' (hε₀ n) (C n) hCounter (tailConstant n) (zMin n) (zMax n) (weakLower n) (weakRate n)
      (rareRate n) (momentBefore n) (momentJump n) hzMin hzMax hLower hTail hWeakRate hRare
      (cut j n) (hcut j n) hHistory' hMean' hWeak'
    rw [hStop j hj n]
  · exact h.1
  · exact h.2

end FixedMass
