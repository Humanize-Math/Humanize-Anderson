import FixedMass.PhysicalTerminalMovingSmoothCumulants
import FixedMass.PhysicalCoupledPoissonCanonicalLawPullback
import FixedMass.KernelVarianceIntegral

/-! The diagonal canonical terminal cumulants use the native synthesis of
the rapid coefficient test and the same marked screening supply. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContDiff ENNReal FixedMass InnerProductSpace Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalCanonicalDiagonalHigher_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2600000 in
theorem tendsto_canonicalTerminalDiagonalEffective_higher
    {Ω : Type*} [MeasurableSpace Ω] (P : ProbabilityMeasure Ω)
    {m δ α A c strength Bclamp : ℝ} {k₀ : ℕ} (hm : 0 < m) (hδ : 0 < δ) (hα : 0 < α) (hα₁ : α ≤ 1) (hA : 0 ≤ A)
    (hc : 0 < c) (hstrength : 0 < strength) (hBclamp : 0 ≤ Bclamp) (hk₀ : 1 ≤ k₀) (k : ℕ) (hk : 3 ≤ k)
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) (P : Measure Ω))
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
        (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) k) cutoffFilter (𝓝 0) := by
  intro π Q V
  have h := tendsto_physical_terminal_native_lowPairing_higherCumulant hm hδ hα hα₁ hA hc hstrength
    hBclamp hk₀ k hk φ W n q counterterm hReach hGap hTail (unitTorusNativeRapidTest f)
    (unitTorusNativeRapidTest_smooth f)
  have hNoise : V.evaluate 0 =ᵐ[(Q : Measure _)] fun _ ↦ 0 := by
    have h := (V.linearIsometry_coeFn 0).symm
    rw [map_zero] at h
    have hZ := Lp.coeFn_zero ℝ 2 ((P : Measure Ω).prod (screeningSupply terminalLogScale q))
    exact h.trans hZ
  refine h.congr' ?_
  filter_upwards [rough.time,terminalLogScale_eventually_eq,hU] with ε hTime hLε hUε
  let r := terminalPhysicalRadius ε
  let hr := terminalPhysicalRadius_pos ε
  let D := physicalMixedVZOperators φ W m (r^2) hm (pow_pos hr 2) hBclamp strength ε (counterterm ε) (q ε)
  let u := bareGreen m hm (terminalLowProjection (r^2) (unitTorusRapidPhysicalProbe m hm f).test)
  let μ := physicalScreeningProductLaw (P : Measure Ω) (logCutoff ε) (q ε)
  let Y (p : Ω × (Fin (n ε) → UnitTorusCandidate)) := ((coupling strength ε : ℂ)⁻¹ * ⟪u,D 0 p u⟫_ℂ).re
  have hMeasY : Measurable Y := Complex.continuous_re.measurable.comp
    ((measurable_kernelPair
      (fun v ↦ measurable_physicalMixedVZOperators_apply φ W hm (pow_pos hr 2) hBclamp
        strength ε (counterterm ε) (q ε) 0 v) u u).const_mul _)
  let pε (p : Ω × (∀ i, Fin (n i) → UnitTorusCandidate)) := (p.1,p.2 ε)
  have hMP : MeasurePreserving pε (Q : Measure _) μ := by
    simpa only [hLε] using measurePreserving_screeningSupply_projection terminalLogScale q (P : Measure Ω) ε
  have hEq : rough.operator.effectiveObservation (coupling strength) Finset.univ
      (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
      (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε =ᵐ[(Q : Measure _)] Y ∘ pε := by
    filter_upwards [hNoise] with p hp
    rw [canonicalTerminalDiagonal_effectiveObservation_eq (p := Q) (strength := strength) hm V rough.operator f ε p]
    have hτ : rough.operator.τ ε = r^2 := hTime.trans (congrArg (fun x ↦ (finalRadius x)^2) hLε.symm)
    have hCutEq {s t : ℝ} (h : s = t) (hs : 0 < s) (ht : 0 < t) :
        cutoffGreen m s hm hs = cutoffGreen m t hm ht := by
      subst t
      rfl
    simp only [hp,hCutEq hτ (rough.operator.τ_pos ε) (pow_pos hr 2),hUε p,hτ,zero_add]
    change (coupling strength ε)⁻¹ * (⟪u,D 0 (pε p) u⟫_ℂ).re = _
    simp only [Function.comp_apply,Y,← Complex.ofReal_inv,Complex.mul_re,Complex.ofReal_re,Complex.ofReal_im,zero_mul,sub_zero]
  have hC : realTestedCumulant (Q : Measure _) (Y ∘ pε) k =
      realTestedCumulant (Q : Measure _)
        (rough.operator.effectiveObservation (coupling strength) Finset.univ
          (fun _ : Fin 1 ↦ (unitTorusRapidPhysicalProbe m hm f).test)
          (diagonalTerminalOffset (p := Q) (strength := strength) hm V f) ε) k := by
    apply Complex.ofReal_injective
    rw [realTestedCumulant_ofReal,realTestedCumulant_ofReal]
    apply uvOrderedCumulant_congr_ae
    intro _
    exact hEq.symm.mono fun _ h ↦ congrArg Complex.ofReal h
  rw [← hC,realTestedCumulant_comp_measurePreserving hMP Y hMeasY]
  simp only [unitTorusNativeRapidTest_toL2]
  rfl

end
end FixedMass
