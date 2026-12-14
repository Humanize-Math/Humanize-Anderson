import FixedMass.PhysicalTerminalMixedLimit
import FixedMass.PhysicalTerminalGeometricHistoryGap
import FixedMass.PhysicalTerminalClipping
import FixedMass.PhysicalTerminalGeometricReach
import FixedMass.PhysicalCoupledGeometricPrefixTail
import FixedMass.ScreeningIndependentRareCells

/-! For the geometric schedule the marked response and pre-stage origin
tail give the literal terminal mixed covariance mass. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalTerminalGeometricMixedMass_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem exists_geometric_terminal_mixed_mass_of_marked_response
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m δ a strength ν γ : ℝ} (hm : 0 < m) (hδ : 0 < δ) (hδSmall : δ ≤ 1/4)
    (ha : 1 < a) (haδ : a^2 ≤ 1+δ/2) (hStrength : 0 < strength) (hCrit : strength < lambdaCritical)
    (hγ : 0 < γ) (hBudget : ∀ t ∈ Icc (0 : ℝ) 1, 2*(1-t)+γ ≤ ldBudget strength ν t)
    (e : Fin 2 × Bool ≃ Fin 4) :
    ∃ B₀ > 0, ∃ D₀ > 0, ∀ {B D c : ℝ} (hD : 0 ≤ D) (hc : 0 < c),
      B₀ ≤ B → D₀ ≤ D → D*c^2 ≤ 1/8 → ∀ counterterm : ℝ → ℝ,
      (∀ᶠ ε in cutoffFilter, |counterterm ε| * (c*ε)^2 ≤ 1/8) →
      let r := terminalPhysicalRadius
      let hr := terminalPhysicalRadius_pos
      let n (ε : ℝ) := screeningCount (terminalMicroscopicRadius c ε) a (r ε)
      let q (ε : ℝ) := geometricScreeningSteps (rFinal := r ε) (terminalMicroscopicRadius_pos hc ε) ha B δ
      let U (ε : ℝ) := clampedScreeningInitial hD strength ε (counterterm ε) (φ.sample W ε) (φ.measurable_sample W ε)
      let I (ε : ℝ) (i : Fin (n ε)) := ldBudget strength ν (scaleFraction ε c (q ε i).radius)
      (∀ᶠ ε in cutoffFilter, ∀ i : Fin (n ε),
        physicalScreeningProductLaw P (terminalLogScale ε) (physicalStagePrefix (q ε) i ∘ Fin.castSucc)
          {p | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm (U ε)
            (physicalStagePrefix (q ε) i ∘ Fin.castSucc)) p 0 < 5*(q ε i).delta} ≤
          ENNReal.ofReal (Real.exp (-(I ε i * terminalLogScale ε)))) →
      Tendsto (fun ε ↦
        let S := physicalScreeningOnProduct m hm (U ε) (q ε)
        ∫ p, physicalTerminalConstantMarked m (r ε ^2) hm (pow_pos (hr ε) 2) S p
          ∂physicalScreeningProductLaw P (logCutoff ε) (q ε)) cutoffFilter (𝓝 (responseFlow strength 1)) →
      Tendsto (fun ε ↦
        let μ := physicalScreeningProductLaw P (logCutoff ε) (q ε)
        let V := physicalMixedVZOperators φ W m (r ε ^2) hm (pow_pos (hr ε) 2) hD strength ε
          (counterterm ε) (q ε)
        ((∫ z, physicalRelativeCumulant μ (pow_pos (hr ε) 2) V e z) /
          (coupling strength ε : ℂ)^2).re) cutoffFilter (𝓝 (beta strength)⁻¹) := by
  obtain ⟨B₀,hB₀,hBuild⟩ := exists_eventually_geometricTerminal_supportedHistory_gap_width_ge hm hδ hδSmall ha haδ
  obtain ⟨D₀,hD₀,hClipping⟩ := φ.exists_real_truncation_error W hStrength (show (0 : ℝ) < 1 by norm_num)
  refine ⟨B₀,hB₀,D₀,hD₀,?_⟩
  intro B D c hD hc hB hClipB hLocal counterterm hC r hr n q U I hRare hResponse
  have hB' : 0 ≤ B := hB₀.le.trans hB
  have hGap := hBuild (strength := strength) hD hc hB hLocal counterterm hC
  have hClip := hClipping.mono fun _ h ↦ h D hClipB
  have hCount : ∀ᶠ ε in cutoffFilter, (n ε : ℝ) ≤ (2/Real.log a)*logCutoff ε :=
    (eventually_terminal_geometric_reach_count (δ := δ) φ ha hc hB').mono fun _ h ↦ h.2
  have hMassT : Tendsto (fun ε ↦ r ε^2*m) cutoffFilter (𝓝 0) := by
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0),zero_mul] using
      (tendsto_terminalPhysicalRadius_zero.pow 2).mul_const m
  have hFinal : ∀ᶠ ε in cutoffFilter, r ε = finalRadius (logCutoff ε) ∧ r ε^2*m ≤ 1 := by
    filter_upwards [terminalLogScale_eventually_eq,hMassT.eventually_le_const zero_lt_one] with ε hL hM
    exact ⟨congrArg finalRadius hL,hM⟩
  have hεOne : ∀ᶠ ε : ℝ in cutoffFilter, ε < 1 :=
    (tendsto_id.mono_left nhdsWithin_le_nhds : Tendsto (fun ε : ℝ ↦ ε) cutoffFilter (𝓝 0)).eventually_lt_const zero_lt_one
  have hBudget' : ∀ᶠ ε in cutoffFilter, ∀ i, 2*(1-scaleFraction ε c (q ε i).radius)+γ ≤ I ε i := by
    filter_upwards [self_mem_nhdsWithin (s := Ioi (0 : ℝ)),hεOne] with ε hε hOne
    intro i
    change 0 < ε at hε
    have hLo := geometricScreeningSteps_radius_lower (terminalMicroscopicRadius_pos hc ε) ha (B := B) (δ := δ) i
    have hLo' : c*ε ≤ (q ε i).radius := by simpa only [terminalMicroscopicRadius,if_pos hε] using hLo
    exact hBudget _ (scaleFraction_mem hε hOne hc hLo')
  have hRare' : ∀ᶠ ε in cutoffFilter, ∀ i x,
      physicalScreeningProductLaw P (logCutoff ε) (screeningPrefixRadii (q ε) i)
        {p | screeningEnergy m hm (q ε i) (physicalScreeningOnProduct m hm (U ε)
          (screeningPrefixRadii (q ε) i)) p x < 5*(q ε i).delta} ≤
        ENNReal.ofReal (Real.exp (-(I ε i * logCutoff ε))) := by
    filter_upwards [hRare,terminalLogScale_eventually_eq,self_mem_nhdsWithin (s := Ioi (0 : ℝ))] with ε hRareε hL hε
    intro i x
    have hq : screeningPrefixRadii (q ε) i = physicalStagePrefix (q ε) i ∘ Fin.castSucc := by
      funext j
      rfl
    have hEq := measure_physicalScreeningEnergy_lt_eq φ W m hm hD hε strength (counterterm ε) (logCutoff ε)
      (screeningPrefixRadii (q ε) i) (q ε i) x 0 (5*(q ε i).delta)
    rw [hEq,hq]
    simpa only [hL] using hRareε i
  exact tendsto_physical_terminal_mixed_constant_covariance hm hD hStrength hCrit hδ zero_lt_one hc hγ
    φ W n q I r counterterm hr e hFinal hCount hBudget' (Eventually.of_forall fun _ _ ↦ rfl)
    hClip (by simpa only [neg_mul] using hRare') hGap hResponse

end
end FixedMass
