import FixedMass.PhysicalScreeningHistoryConditioning
import FixedMass.PhysicalScreeningHistoryGap
import FixedMass.PhysicalScreeningHistoryRareAverage
import FixedMass.PhysicalScreeningHistoryTerminalResponse

/-! Conditional constant-mode mixed response on the counted physical experiment. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ENNReal InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalTerminalConstantCovariance_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

def physicalTerminalConstantObservation {Ω : Type*} [MeasurableSpace Ω]
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (A : ScreeningPotentialSection Ω) (p : Ω) : ℝ :=
  let f := torusOperatorMode 1 (0 : Grid 4)
  (⟪f, effectivePotential (cutoffGreen m τ hm hτ) (A.operator p) f⟫_ℂ).re

def physicalTerminalConstantMarked {Ω : Type*} [MeasurableSpace Ω]
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (A : ScreeningPotentialSection Ω) (p : Ω) : ℝ :=
  let f := torusOperatorMode 1 (0 : Grid 4)
  (⟪f, effectiveMarked (cutoffGreen m τ hm hτ) (A.operator p) f⟫_ℂ).re

theorem measurable_physicalTerminalConstantObservation {Ω : Type*} [MeasurableSpace Ω]
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (A : ScreeningPotentialSection Ω) :
    Measurable (physicalTerminalConstantObservation m τ hm hτ A) := by
  let f := torusOperatorMode 1 (0 : Grid 4)
  have hObs : Continuous (fun u : UnitTorusL2 ↦ (⟪f, u⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  exact hObs.measurable.comp (measurable_effectivePotential_total_apply A.operator A.bound_nonneg A.operator_norm_le
    A.operator_measurable m τ hm hτ f)

theorem measurable_physicalTerminalConstantMarked {Ω : Type*} [MeasurableSpace Ω]
    (m τ : ℝ) (hm : 0 < m) (hτ : 0 < τ) (A : ScreeningPotentialSection Ω) :
    Measurable (physicalTerminalConstantMarked m τ hm hτ A) := by
  let f := torusOperatorMode 1 (0 : Grid 4)
  have hObs : Continuous (fun u : UnitTorusL2 ↦ (⟪f, u⟫_ℂ).re) :=
    Complex.continuous_re.comp (continuous_const.inner continuous_id)
  exact hObs.measurable.comp (measurable_effectiveMarked_total_apply A.operator A.bound_nonneg A.operator_norm_le
    A.operator_measurable m τ hm hτ f)

/-- In the actual counted experiment, fixing the orthogonal noise and
the centres gives the constant-mode response with two explicit errors. -/
theorem abs_gaussianReal_integral_counted_terminalConstant_sub_marked_le
    {n : ℕ} {m τ B strength ε D : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hτm : τ * m ≤ 1) (hB : 0 ≤ B)
    (hg : coupling strength ε ≠ 0) (hD : 0 < D) (counterterm : ℝ) (q : Fin n → ScreeningRadius)
    (k : Fin n → ℕ) (c : ∀ i, Fin (k i) → UnitTorus) (noise : C(UnitTorus, ℂ))
    (hδ : ∀ i, 0 < (q i).delta)
    (hGap : let ss := screeningLocationStagesAtCounts q k c
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        ∀ v : UnitTorusDomain, (D * τ)⁻¹ * ‖(v : UnitTorusL2)‖ ^ 2 ≤
          (⟪(v : UnitTorusL2), screenedOperator m τ hm hτ ((A b).operator t) v⟫_ℂ).re) :
    let U := clampedScreeningInitial hB strength ε counterterm reconstructedGaussianNoise continuous_reconstructedGaussianNoise.measurable
    let A := physicalScreeningOnProduct m hm U q
    let Mm := Measure.pi fun i ↦ Measure.pi fun _ : Fin (k i) ↦ ActivationDecisionTree.uniformMark
    let μ := gaussianReal 0 1
    let g := coupling strength ε
    let Clip := {t : ℝ | clampedPotential B strength ε (reconstructedGaussianNoise (noise,t)) ≠
      rawPotential strength ε (reconstructedGaussianNoise (noise,t))}
    let ss := screeningLocationStagesAtCounts q k c
    let Lip : ℝ≥0 := ⟨|g|, abs_nonneg _⟩
    |(∫ t, t * (∫ u, physicalTerminalConstantObservation m τ hm hτ A
        ((noise,t),unitTorusPoissonScheduleAtCounts k c u) ∂Mm) ∂μ) -
      g * (∫ t, (∫ u, physicalTerminalConstantMarked m τ hm hτ A
        ((noise,t),unitTorusPoissonScheduleAtCounts k c u) ∂Mm) ∂μ)| ≤
      (8 * D ^ 2 * |g|) * μ.real Clip + (2 * (2 * (2 * D + 1) / τ)) *
        ∫ t, screeningLocationRareDerivativeCost m hm Lip t ss
          (constantGaussianScreeningInitial hB strength ε counterterm noise) ∂μ := by
  intro U A Mm μ g Clip ss Lip
  let U₀ := constantGaussianScreeningInitial hB strength ε counterterm noise
  have hδ' : ∀ s ∈ ss, 0 < s.radius.delta := by
    intro s hs
    obtain ⟨j, rfl⟩ := List.mem_iff_get.mp hs
    let i := Fin.cast (screeningLocationStagesAtCounts_length q k c) j
    have h : (ss.get j).radius = q i := congrArg ScreeningLocationStage.radius
      (screeningLocationStagesAtCounts_get q k c i)
    rw [h]
    exact hδ i
  have h := abs_gaussianReal_integral_physicalScreeningHistory_constant_sub_marked_le hm hτ hτm hB hg hD
    counterterm noise ss hδ' hGap
  let F (t : ℝ) (u : ∀ i, Fin (k i) → ℝ) :=
    physicalTerminalConstantObservation m τ hm hτ A ((noise,t),unitTorusPoissonScheduleAtCounts k c u)
  let J (t : ℝ) (u : ∀ i, Fin (k i) → ℝ) :=
    physicalTerminalConstantMarked m τ hm hτ A ((noise,t),unitTorusPoissonScheduleAtCounts k c u)
  have hM (t : ℝ) : Measurable (fun u : ∀ i, Fin (k i) → ℝ ↦ ((noise,t),unitTorusPoissonScheduleAtCounts k c u)) :=
    measurable_const.prodMk ((measurable_unitTorusPoissonScheduleAtCounts k).comp
      ((measurable_const (a := c)).prodMk measurable_id))
  have hPres : MeasurePreserving (screeningLocationMarksAtCounts q k c) (screeningLocationMarksMeasure ss) Mm :=
    measurePreserving_screeningLocationMarksAtCounts q k c
  have hF (t : ℝ) : (∫ u, F t u ∂Mm) = ∫ u, physicalTerminalConstantObservation m τ hm hτ
      (physicalScreeningPath m hm U₀ (screeningLocationMarkedSteps ss u)) t ∂screeningLocationMarksMeasure ss := by
    have hFM : Measurable (F t) := (measurable_physicalTerminalConstantObservation m τ hm hτ A).comp (hM t)
    rw [← hPres.map_eq, integral_map hPres.measurable.aemeasurable hFM.aestronglyMeasurable]
    apply integral_congr_ae
    refine ae_of_all _ fun u ↦ ?_
    let f := torusOperatorMode 1 (0 : Grid 4)
    exact congrArg (fun T : UnitTorusOperator ↦ (⟪f, effectivePotential (cutoffGreen m τ hm hτ) T f⟫_ℂ).re)
      (physicalScreeningOnProduct_operator_countedGaussianMarks m hm hB strength ε counterterm q k c u noise t)
  have hJ (t : ℝ) : (∫ u, J t u ∂Mm) = ∫ u, physicalTerminalConstantMarked m τ hm hτ
      (physicalScreeningPath m hm U₀ (screeningLocationMarkedSteps ss u)) t ∂screeningLocationMarksMeasure ss := by
    have hJM : Measurable (J t) := (measurable_physicalTerminalConstantMarked m τ hm hτ A).comp (hM t)
    rw [← hPres.map_eq, integral_map hPres.measurable.aemeasurable hJM.aestronglyMeasurable]
    apply integral_congr_ae
    refine ae_of_all _ fun u ↦ ?_
    let f := torusOperatorMode 1 (0 : Grid 4)
    exact congrArg (fun T : UnitTorusOperator ↦ (⟪f, effectiveMarked (cutoffGreen m τ hm hτ) T f⟫_ℂ).re)
      (physicalScreeningOnProduct_operator_countedGaussianMarks m hm hB strength ε counterterm q k c u noise t)
  change |(∫ t, t * (∫ u, F t u ∂Mm) ∂μ) - g * (∫ t, (∫ u, J t u ∂Mm) ∂μ)| ≤ _
  simp_rw [hF, hJ]
  exact h

private theorem continuous_rawPhysicalPotential (strength ε : ℝ) :
    Continuous (rawPotential strength ε : C(UnitTorus, ℂ) → C(UnitTorus, ℂ)) := by
  apply (LipschitzWith.of_dist_le_mul (K := ⟨|coupling strength ε|, abs_nonneg _⟩) ?_).continuous
  intro ξ η
  rw [dist_eq_norm, dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  simp only [ContinuousMap.sub_apply, rawPotential, ContinuousMap.coe_mk, ← Complex.ofReal_sub,
    Complex.norm_real, Real.norm_eq_abs, ← mul_sub, abs_mul]
  refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
  exact (Complex.abs_re_le_norm (ξ x - η x)).trans (ContinuousMap.norm_coe_le_norm (ξ - η) x)

theorem measurableSet_physicalPotentialClipped {B : ℝ} (hB : 0 ≤ B) (strength ε : ℝ) :
    MeasurableSet {ξ : C(UnitTorus, ℂ) | clampedPotential B strength ε ξ ≠ rawPotential strength ε ξ} := by
  have hNorm (ξ : C(UnitTorus, ℂ)) : clampedPotential B strength ε ξ = rawPotential strength ε ξ ↔
      ‖rawPotential strength ε ξ‖ ≤ B / ε ^ 2 := by
    rw [clampedPotential_eq_iff hB, ContinuousMap.norm_le _ (by positivity)]
    simp [rawPotential, Complex.norm_real, Real.norm_eq_abs, abs_mul]
  have hEq : {ξ : C(UnitTorus, ℂ) | clampedPotential B strength ε ξ ≠ rawPotential strength ε ξ} =
      {ξ | B / ε ^ 2 < ‖rawPotential strength ε ξ‖} := by
    ext ξ
    simp [hNorm, not_le]
  rw [hEq]
  exact measurableSet_lt measurable_const (continuous_rawPhysicalPotential strength ε).norm.measurable

theorem integrable_id_standardGaussian : Integrable (fun t : ℝ ↦ t) (gaussianReal 0 1) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero,
    integrable_withDensity_iff_integrable_smul' (measurable_gaussianPDF 0 1)
      (ae_of_all _ fun t ↦ gaussianPDF_lt_top)]
  have h := (integrable_mul_exp_neg_mul_sq (b := 1 / 2) (by norm_num)).const_mul
    (Real.sqrt (2 * Real.pi))⁻¹
  refine h.congr (ae_of_all _ fun t ↦ ?_)
  simp only [toReal_gaussianPDF, smul_eq_mul, gaussianPDFReal, NNReal.coe_one, mul_one, sub_zero]
  rw [show -(t ^ 2) / (2 : ℝ) = -(1 / 2) * t ^ 2 by ring]
  ring

end
end FixedMass
