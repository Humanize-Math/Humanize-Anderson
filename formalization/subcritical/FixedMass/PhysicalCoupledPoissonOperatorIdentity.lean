import FixedMass.PhysicalTerminalSupply

/-! The terminal rough-input constructor preserves the literal
screened operator on the common Poisson supply. -/

open Filter Function MeasureTheory PAM4D Set
open scoped ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledPoissonOperatorIdentity_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

set_option maxHeartbeats 2300000 in
theorem canonicalTerminalRoughInput_of_physical_origin_tail_operator_eq {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m strength α δ c B : ℝ} (hm : 0 < m) (hstrength : 0 < strength)
    (hα : 0 < α) (hαmax : α ≤ 1 / 2) (hδ : 0 < δ) (hc : 0 < c) {k : ℕ} (hk : 1 ≤ k)
    (hB : 0 ≤ B) (C : ℝ → ℝ) {n : ℝ → ℕ} (q : ∀ ε, Fin (n ε) → ScreeningRadius)
    (hGap : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (terminalLogScale ε) (q ε)
      let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
        (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      ∀ᵐ p ∂μ, physicalScreeningGapAt m hm (terminalPhysicalRadius_pos ε) δ (U.operator p))
    (hTail : ∀ᶠ ε in cutoffFilter,
      let μ := physicalScreeningProductLaw P (terminalLogScale ε) (q ε)
      let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
        (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
      let r := terminalPhysicalRadius ε
      let τ := r ^ 2
      let z := roughThreshold strength (terminalLogScale ε) k
      let ht := mul_pos hα (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
      let K := cutoffGreen m τ hm (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
      let V p := effectivePotential K (U.operator p)
      μ (physicalRoughKernelGood ht r z V 0)ᶜ ≤ ENNReal.ofReal (Real.exp (-(c * terminalLogScale ε * z ^ 2))))
    (ε : ℝ) (p : Ω × (∀ e, Fin (n e) → UnitTorusCandidate)) :
    (canonicalTerminalRoughInput_of_physical_origin_tail P φ W hm hstrength hα hαmax hδ hc hk hB C q hGap hTail).operator.U ε p =
      (physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
        (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)).operator (p.1,p.2 ε) := by
  rfl

set_option maxHeartbeats 1500000 in
theorem exists_canonicalTerminalRoughInput_of_geometric_origin_tail_width_ge
    {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) [IsProbabilityMeasure P]
    (φ : UnitTorusMollifier) (W : WhiteNoiseLaw (volume : Measure UnitTorus) P)
    {m strength α δ c a d B : ℝ} (hm : 0 < m) (hstrength : 0 < strength)
    (hα : 0 < α) (hαmax : α ≤ 1/2) (hδ : 0 < δ) (hδsmall : δ ≤ 1/4) (hc : 0 < c)
    (ha : 1 < a) (haSmall : a ^ 2 ≤ 1 + δ / 2) (hd : 0 < d)
    (hB : 0 ≤ B) (hLocal : B * d ^ 2 ≤ 1 / 8) {k : ℕ} (hk : 1 ≤ k) :
    ∃ B₀ > 0, ∀ {B' : ℝ}, B₀ ≤ B' →
      let n (ε : ℝ) := screeningCount (terminalMicroscopicRadius d ε) a (terminalPhysicalRadius ε)
      let q (ε : ℝ) : Fin (n ε) → ScreeningRadius := geometricScreeningSteps (rFinal := terminalPhysicalRadius ε)
        (terminalMicroscopicRadius_pos hd ε) ha B' δ
      ∀ C : ℝ → ℝ, (∀ᶠ ε in cutoffFilter, |C ε| * (d * ε)^2 ≤ 1 / 8) →
        (∀ᶠ ε in cutoffFilter,
          let μ := physicalScreeningProductLaw P (terminalLogScale ε) (q ε)
          let U := physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
            (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)
          let r := terminalPhysicalRadius ε
          let τ := r ^ 2
          let z := roughThreshold strength (terminalLogScale ε) k
          let ht := mul_pos hα (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
          let K := cutoffGreen m τ hm (sq_pos_of_pos (terminalPhysicalRadius_pos ε))
          let V p := effectivePotential K (U.operator p)
          μ (physicalRoughKernelGood ht r z V 0)ᶜ ≤ ENNReal.ofReal (Real.exp (-(c * terminalLogScale ε * z ^ 2)))) →
        ∃ data : CanonicalTerminalRoughInput (P.prod (screeningSupply terminalLogScale q)) m hm strength,
          ∀ ε p, data.operator.U ε p = (physicalScreeningOnProduct m hm (clampedScreeningInitial hB strength ε (C ε)
            (φ.sample W ε) (φ.measurable_sample W ε)) (q ε)).operator (p.1,p.2 ε) := by
  obtain ⟨B₀,hB₀,hGap⟩ := exists_geometric_terminal_gap_width_ge P φ W hm hδ hδsmall ha haSmall hd hB hLocal strength
  refine ⟨B₀,hB₀,?_⟩
  intro B' hBwidth n q C hC hTail
  let data := canonicalTerminalRoughInput_of_physical_origin_tail P φ W hm hstrength hα hαmax hδ hc hk hB C q
    (hGap hBwidth C hC) hTail
  refine ⟨data,?_⟩
  exact canonicalTerminalRoughInput_of_physical_origin_tail_operator_eq P φ W hm hstrength hα hαmax hδ hc hk hB C q
    (hGap hBwidth C hC) hTail

end
end FixedMass
