import FixedMass.PhysicalTerminalClipping
import FixedMass.PhysicalTerminalConstantCovariance
import FixedMass.RegionalGaussianResampling

/-! The two genuine marginal clipping errors in the coupled phase
comparison have the original microscopic truncation tail. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ContinuousMap ENNReal FixedMass Topology

namespace FixedMass
noncomputable section

local instance physicalCoupledClippingTail_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

theorem measureReal_coupled_raw_clipping_le_of_sample_clipping
    {Ω Ξ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M : Measure Λ) [IsProbabilityMeasure M]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {ε B : ℝ} (hε : 0 < ε) (hB : 0 ≤ B) (strength : ℝ)
    (S : Set UnitTorus) (hS : MeasurableSet S) {p : ℝ}
    (hClip : P.real {ω | clampedPotential B strength ε (φ.sample W ε ω) ≠ rawPotential strength ε (φ.sample W ε ω)} ≤ p) :
    let ξ (u : (Ω × Ξ) × Λ) := φ.sample W ε u.1.1
    let ζ (u : (Ω × Ξ) × Λ) := φ.sample (regionalResampledWhiteNoise W V Sᶜ hS.compl) ε u.1
    (((P.prod Q).prod M).real {u |
      clampedPotential B strength ε (ξ u) ≠ rawPotential strength ε (ξ u) ∨
      clampedPotential B strength ε (ζ u) ≠ rawPotential strength ε (ζ u)}) ≤ 2*p := by
  intro ξ ζ
  let T := {w : C(UnitTorus, ℂ) | clampedPotential B strength ε w ≠ rawPotential strength ε w}
  have hT : MeasurableSet T := measurableSet_physicalPotentialClipped hB strength ε
  let μ := (P.prod Q).prod M
  have hX : μ.map ξ = P.map (φ.sample W ε) := by
    change μ.map (φ.sample W ε ∘ Prod.fst ∘ Prod.fst) = _
    rw [← Measure.map_map (φ.measurable_sample W ε) (measurable_fst.comp measurable_fst),
      ← Measure.map_map measurable_fst measurable_fst,Measure.map_fst_prod,measure_univ,one_smul,
      Measure.map_fst_prod,measure_univ,one_smul]
  have hZ : μ.map ζ = P.map (φ.sample W ε) := by
    change μ.map (φ.sample (regionalResampledWhiteNoise W V Sᶜ hS.compl) ε ∘ Prod.fst) = _
    rw [← Measure.map_map (φ.measurable_sample _ ε) measurable_fst,Measure.map_fst_prod,
      measure_univ,one_smul,φ.law_sample_after_outsideResampling W V hε Sᶜ hS.compl]
  have hXM : Measurable ξ := (φ.measurable_sample W ε).comp (measurable_fst.comp measurable_fst)
  have hZM : Measurable ζ := (φ.measurable_sample _ ε).comp measurable_fst
  have hOne : μ.real (ξ ⁻¹' T) = P.real ((φ.sample W ε) ⁻¹' T) := by
    rw [Measure.real,Measure.real,← Measure.map_apply hXM hT,hX,Measure.map_apply (φ.measurable_sample W ε) hT]
  have hTwo : μ.real (ζ ⁻¹' T) = P.real ((φ.sample W ε) ⁻¹' T) := by
    rw [Measure.real,Measure.real,← Measure.map_apply hZM hT,hZ,Measure.map_apply (φ.measurable_sample W ε) hT]
  change μ.real (ξ ⁻¹' T ∪ ζ ⁻¹' T) ≤ _
  calc
    _ ≤ μ.real (ξ ⁻¹' T)+μ.real (ζ ⁻¹' T) := measureReal_union_le _ _
    _ = 2*P.real ((φ.sample W ε) ⁻¹' T) := by rw [hOne,hTwo]; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left hClip (by norm_num)

theorem UnitTorusMollifier.exists_coupled_raw_clipping_tail
    {Ω Ξ Λ : Type*} [MeasurableSpace Ω] [MeasurableSpace Ξ] [MeasurableSpace Λ]
    {P : Measure Ω} {Q : Measure Ξ} [IsProbabilityMeasure P] [IsProbabilityMeasure Q]
    (M : Measure Λ) [IsProbabilityMeasure M]
    (φ : UnitTorusMollifier)
    (W : WhiteNoiseLaw (volume : Measure UnitTorus) P) (V : WhiteNoiseLaw (volume : Measure UnitTorus) Q)
    {strength A : ℝ} (hStrength : 0 < strength) (hA : 0 < A) :
    ∃ B₀ > 0, ∀ᶠ ε in cutoffFilter, 0 < ε → ∀ B ≥ B₀,
      ∀ (S : Set UnitTorus) (hS : MeasurableSet S),
      let ξ (p : (Ω × Ξ) × Λ) := φ.sample W ε p.1.1
      let ζ (p : (Ω × Ξ) × Λ) := φ.sample (regionalResampledWhiteNoise W V Sᶜ hS.compl) ε p.1
      (((P.prod Q).prod M).real {p |
        clampedPotential B strength ε (ξ p) ≠ rawPotential strength ε (ξ p) ∨
        clampedPotential B strength ε (ζ p) ≠ rawPotential strength ε (ζ p)}) ≤
      2*Real.exp (-A*logCutoff ε) := by
  obtain ⟨B₀,hB₀,h⟩ := φ.exists_real_truncation_error W hStrength hA
  refine ⟨B₀,hB₀,h.mono ?_⟩
  intro ε hε hPos B hB S hS ξ ζ
  exact measureReal_coupled_raw_clipping_le_of_sample_clipping M φ W V hPos (hB₀.le.trans hB)
    strength S hS (hε B hB)

end
end FixedMass
