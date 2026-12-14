import FixedMass.PhysicalScreeningHistoryScore

/-! The terminal mixed response on the actual frozen physical history. -/

open Filter Function MeasureTheory PAM4D ProbabilityTheory Set
open scoped BigOperators ComplexConjugate InnerProductSpace NNReal

namespace FixedMass
noncomputable section

local instance physicalScreeningHistoryTerminalResponse_unitPeriod : Fact (0 < (1 : ℝ)) := ⟨zero_lt_one⟩

private theorem continuous_constantGaussian_rawPotential (strength ε : ℝ) (noise : C(UnitTorus, ℂ)) :
    Continuous (fun t : ℝ ↦ rawPotential strength ε (noise + ContinuousMap.const UnitTorus (t : ℂ))) := by
  apply (LipschitzWith.of_dist_le_mul (K := ⟨|coupling strength ε|, abs_nonneg _⟩) ?_).continuous
  intro s t
  rw [dist_eq_norm]
  refine (ContinuousMap.norm_le _ (by positivity)).mpr fun x ↦ ?_
  simp only [ContinuousMap.sub_apply, rawPotential, ContinuousMap.coe_mk, ContinuousMap.add_apply,
    ContinuousMap.const_apply, Complex.add_re, Complex.ofReal_re, ← Complex.ofReal_sub, Complex.norm_real,
    Real.norm_eq_abs, Real.dist_eq]
  rw [show coupling strength ε * ((noise x).re + s) - coupling strength ε * ((noise x).re + t) =
    coupling strength ε * (s - t) by ring, abs_mul]
  exact le_rfl

set_option maxHeartbeats 1500000 in
/-- Conditional Gaussian integration by parts on the actual path, with
separate control of microscopic clipping and activation history derivatives. -/
theorem abs_gaussianReal_integral_physicalScreeningHistory_constant_sub_marked_le
    {m τ B strength ε D : ℝ} (hm : 0 < m) (hτ : 0 < τ) (hτm : τ * m ≤ 1) (hB : 0 ≤ B)
    (hg : coupling strength ε ≠ 0) (hD : 0 < D) (counterterm : ℝ) (noise : C(UnitTorus, ℂ))
    (ss : List ScreeningLocationStage) (hδ : ∀ s ∈ ss, 0 < s.radius.delta)
    (hGap :
      let U := constantGaussianScreeningInitial hB strength ε counterterm noise
      let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
      ∀ b t, screeningLocationHistoryWeight m hm t ss U b ≠ 0 →
        ∀ v : UnitTorusDomain, (D * τ)⁻¹ * ‖(v : UnitTorusL2)‖ ^ 2 ≤
          (⟪(v : UnitTorusL2), screenedOperator m τ hm hτ ((A b).operator t) v⟫_ℂ).re) :
    let K := cutoffGreen m τ hm hτ
    let U := constantGaussianScreeningInitial hB strength ε counterterm noise
    let f := torusOperatorMode 1 (0 : Grid 4)
    let X (t : ℝ) (u : ScreeningLocationMarks ss) :=
      (⟪f, effectivePotential K ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t) f⟫_ℂ).re
    let J (t : ℝ) (u : ScreeningLocationMarks ss) :=
      (⟪f, effectiveMarked K ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t) f⟫_ℂ).re
    let bad := {t : ℝ | constantGaussianClampedPotential B strength ε noise t ≠
      rawPotential strength ε (noise + ContinuousMap.const UnitTorus (t : ℂ))}
    let Lip : ℝ≥0 := ⟨|coupling strength ε|, abs_nonneg _⟩
    |(∫ t, t * (∫ u, X t u ∂screeningLocationMarksMeasure ss) ∂gaussianReal 0 1) -
      coupling strength ε * (∫ t, (∫ u, J t u ∂screeningLocationMarksMeasure ss) ∂gaussianReal 0 1)| ≤
        (8 * D ^ 2 * |coupling strength ε|) * (gaussianReal 0 1).real bad +
        (2 * (2 * (2 * D + 1) / τ)) *
          ∫ t, screeningLocationRareDerivativeCost m hm Lip t ss U ∂gaussianReal 0 1 := by
  intro K U f X J bad Lip
  let μ := gaussianReal 0 1
  let g := coupling strength ε
  let A (b : ScreeningLocationHistory ss) := physicalScreeningPath m hm U (screeningLocationHistorySteps ss b)
  let w (b : ScreeningLocationHistory ss) (t : ℝ) := screeningLocationHistoryWeight m hm t ss U b
  let F (b : ScreeningLocationHistory ss) (t : ℝ) := (⟪f, effectivePotential K ((A b).operator t) f⟫_ℂ).re
  let M (b : ScreeningLocationHistory ss) (t : ℝ) := (⟪f, effectiveMarked K ((A b).operator t) f⟫_ℂ).re
  let v (b : ScreeningLocationHistory ss) (t : ℝ) := (1 + K * effectivePotential K ((A b).operator t) : UnitTorusOperator) f
  let R (b : ScreeningLocationHistory ss) (t : ℝ) :=
    ∫ x, (if |g * ((noise x).re + t)| < B / ε ^ 2 then g else 0) * ‖v b t x‖ ^ 2
  let S (t : ℝ) := ∑ b, deriv (w b) t * F b t
  let C := 2 * (2 * D + 1) / τ
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hU : LipschitzWith Lip U.operator := constantGaussianScreeningInitial_operator_lipschitzWith hB strength ε counterterm noise
  have hAffine (b : ScreeningLocationHistory ss) (t : ℝ) :
      (A b).operator t = torusMultiplication (constantGaussianClampedPotential B strength ε noise t) +
        constantGaussianHistoryCorrection m hm counterterm ss b :=
    constantGaussianHistory_operator_eq_clamped_add m hm hB strength ε counterterm noise ss b t
  have hCts (b : ScreeningLocationHistory ss) : Continuous (A b).operator := by
    change Continuous (fun t ↦ (A b).operator t)
    simp_rw [hAffine]
    exact (torusMultiplicationCLM.continuous.comp
      (lipschitzWith_constantGaussianClampedPotential B strength ε noise).continuous).add continuous_const
  have hF (b : ScreeningLocationHistory ss) : Measurable (F b) := by
    have hObs : Continuous (fun u : UnitTorusL2 ↦ (⟪f, u⟫_ℂ).re) :=
      Complex.continuous_re.comp (continuous_const.inner continuous_id)
    exact hObs.measurable.comp ((ContinuousLinearMap.apply ℂ _ f).continuous.measurable.comp
      ((measurable_effectivePotential_of_operator K).comp (hCts b).measurable))
  have hW (b : ScreeningLocationHistory ss) : Measurable (w b) := by
    obtain ⟨L, h⟩ := screeningLocationHistoryWeight_exists_lipschitzWith m hm ss b U hU
    exact h.continuous.measurable
  have hGood (b : ScreeningLocationHistory ss) (t : ℝ) (hwt : w b t ≠ 0) :
      IsUnit (1 - (A b).operator t * K) ∧ ‖screenedInverse m τ hm hτ ((A b).operator t)‖ ≤ D * τ := by
    have hc : 0 < (D * τ)⁻¹ := inv_pos.mpr (mul_pos hD hτ)
    have hSym := (A b).operator_inner_symmetric t
    exact ⟨screenedFactor_isUnit_of_positive_gap hm hτ hc _ hSym (hGap b t hwt),
      by simpa only [inv_inv] using (screenedInverse_of_positive_gap hm hτ hc _ hSym (hGap b t hwt)).2⟩
  have hS := abs_gaussianReal_integral_screeningLocationHistory_score_le m hm ss U hU hδ F hC
    (ae_of_all _ fun t b ht ↦ abs_effectivePotential_constant_mode_le hm hτ hτm
      (hGood b t ht).1 (hGood b t ht).2) hF
  have hIBP := gaussianReal_integral_physicalScreeningHistory hm hτ hB hg
    (inv_pos.mpr (mul_pos hD hτ)) counterterm noise ss f hGap
  change (∫ t, t * (∫ u, X t u ∂screeningLocationMarksMeasure ss) ∂μ) =
    (∫ t, ∑ b, w b t * R b t ∂μ) + ∫ t, S t ∂μ at hIBP
  have hMarked (t : ℝ) : (∫ u, J t u ∂screeningLocationMarksMeasure ss) = ∑ b, w b t * M b t := by
    have h (u : ScreeningLocationMarks ss) : J t u = M (realizedScreeningLocationHistory m hm t ss U u) t := by
      change (⟪f, effectiveMarked K ((physicalScreeningPath m hm U (screeningLocationMarkedSteps ss u)).operator t) f⟫_ℂ).re = _
      rw [screeningLocationMarkedSteps_operator_eq_realizedHistory]
    simp_rw [h]
    exact integral_realizedScreeningLocationHistory m hm t ss U (fun b ↦ M b t)
  have hM (b : ScreeningLocationHistory ss) (t : ℝ) (hwt : w b t ≠ 0) : M b t = ‖v b t‖ ^ 2 :=
    effectiveMarked_quadratic_eq_norm_propagated hm hτ _ (hGood b t hwt).1 ((A b).operator_inner_symmetric t) f
  have hV (b : ScreeningLocationHistory ss) : Measurable (v b) := by
    let Q (T : UnitTorusOperator) : UnitTorusL2 := (1 + K * T : UnitTorusOperator) f
    have hQ : Continuous Q := (ContinuousLinearMap.apply ℂ _ f).continuous.comp
      (continuous_const.add (continuous_const.mul continuous_id))
    exact hQ.measurable.comp ((measurable_effectivePotential_of_operator K).comp (hCts b).measurable)
  have hJM : Measurable (fun t ↦ ∑ b, w b t * M b t) := by
    have hEq (b : ScreeningLocationHistory ss) (t : ℝ) : w b t * M b t = w b t * ‖v b t‖ ^ 2 := by
      by_cases hw : w b t = 0
      · simp [hw]
      · rw [hM b t hw]
    simp_rw [hEq]
    exact Finset.measurable_sum _ fun b _ ↦ (hW b).mul ((hV b).norm.pow_const 2)
  have hJI : Integrable (fun t ↦ ∑ b, w b t * M b t) μ := by
    refine (integrable_const ((2 * D) ^ 2)).mono' hJM.aestronglyMeasurable (ae_of_all _ fun t ↦ ?_)
    have hJ (b : ScreeningLocationHistory ss) : |w b t * M b t| ≤ w b t * (2 * D) ^ 2 := by
      by_cases hw : w b t = 0
      · simp [hw]
      · have hv := norm_terminal_propagated_constant_le hm hτ hτm (hGood b t hw).1 (hGood b t hw).2
        rw [abs_mul, abs_of_nonneg (screeningLocationHistoryWeight_nonneg m hm t ss U b), hM b t hw,
          abs_of_nonneg (sq_nonneg _)]
        exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hv 2)
          (screeningLocationHistoryWeight_nonneg m hm t ss U b)
    have hSum : (∑ b, w b t) = 1 := sum_screeningLocationHistoryWeight m hm t ss U
    have hNorm : ‖∑ b, w b t * M b t‖ ≤ ∑ b, |w b t * M b t| := by
      simpa only [Real.norm_eq_abs] using norm_sum_le Finset.univ (fun b ↦ w b t * M b t)
    simpa only [← Finset.sum_mul, hSum, one_mul] using hNorm.trans (Finset.sum_le_sum fun b _ ↦ hJ b)
  have hDF (b : ScreeningLocationHistory ss) : ∀ᵐ t : ℝ, w b t ≠ 0 → deriv (F b) t = R b t :=
    (ae_constantGaussianHistory_effectivePotential_derivative hm hτ hB hg counterterm noise ss b f).mono
      (fun t ht hwt ↦ (ht (hGood b t hwt).1).deriv)
  have hClip (b : ScreeningLocationHistory ss) : ∀ᵐ t : ℝ, w b t ≠ 0 →
      |R b t - g * M b t| ≤ (8 * D ^ 2 * |g|) * bad.indicator (fun _ ↦ 1) t := by
    let Corr := constantGaussianHistoryCorrection m hm counterterm ss b
    have h := ae_terminal_constant_response_clip_error_le (D := D) hm hτ hτm hB hg noise Corr
      (constantGaussianHistoryCorrection_inner_symmetric m hm counterterm ss b)
    filter_upwards [h] with t ht hwt
    have ht' := ht (by rw [← hAffine]; exact (hGood b t hwt).1) (by rw [← hAffine]; exact (hGood b t hwt).2)
    rw [← hAffine] at ht'
    rw [re_inner_constantGaussianClampedSlopeOperator] at ht'
    by_cases h : constantGaussianClampedPotential B strength ε noise t ≠
        rawPotential strength ε (noise + ContinuousMap.const UnitTorus (t : ℂ))
    · rw [indicator_of_mem (show t ∈ bad from h)]
      rw [if_pos h] at ht'
      exact ht'
    · rw [indicator_of_not_mem (show t ∉ bad from h)]
      rw [if_neg h] at ht'
      exact ht'
  let E (t : ℝ) := ∑ b, w b t * deriv (F b) t - g * ∑ b, w b t * M b t
  have hEM : Measurable E := (Finset.measurable_sum _ fun b _ ↦ (hW b).mul (measurable_deriv _)).sub
    (measurable_const.mul hJM)
  have hBad : MeasurableSet bad := (isClosed_eq (lipschitzWith_constantGaussianClampedPotential B strength ε noise).continuous
    (continuous_constantGaussian_rawPotential strength ε noise)).measurableSet.compl
  have hErrV : ∀ᵐ t : ℝ, |E t| ≤ (8 * D ^ 2 * |g|) * bad.indicator (fun _ ↦ 1) t := by
    filter_upwards [ae_all_iff.mpr hDF, ae_all_iff.mpr hClip] with t hDft hCt
    have hErr (b : ScreeningLocationHistory ss) : |w b t * (deriv (F b) t - g * M b t)| ≤
        w b t * ((8 * D ^ 2 * |g|) * bad.indicator (fun _ ↦ 1) t) := by
      by_cases hw : w b t = 0
      · simp [hw]
      · have hNon := screeningLocationHistoryWeight_nonneg m hm t ss U b
        rw [abs_mul, abs_of_nonneg hNon, hDft b hw]
        exact mul_le_mul_of_nonneg_left (hCt b hw) hNon
    have hE : E t = ∑ b, w b t * (deriv (F b) t - g * M b t) := by
      simp only [E, mul_sub, Finset.sum_sub_distrib, Finset.mul_sum]
      congr 1
      apply Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [hE]
    have hT := (norm_sum_le Finset.univ (fun b ↦ w b t * (deriv (F b) t - g * M b t))).trans
      (by simpa only [Real.norm_eq_abs] using Finset.sum_le_sum fun b _ ↦ hErr b)
    have hSum : (∑ b, w b t) = 1 := sum_screeningLocationHistoryWeight m hm t ss U
    simpa only [Real.norm_eq_abs, ← Finset.sum_mul, hSum, one_mul] using hT
  have hErr : ∀ᵐ t ∂μ, ‖E t‖ ≤ (8 * D ^ 2 * |g|) * bad.indicator (fun _ ↦ 1) t := by
    simpa only [Real.norm_eq_abs] using (gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le hErrV
  have hBI : Integrable (fun t ↦ (8 * D ^ 2 * |g|) * bad.indicator (fun _ ↦ (1 : ℝ)) t) μ :=
    ((integrable_const 1).indicator hBad).const_mul _
  have hEI : Integrable E μ := hBI.mono' hEM.aestronglyMeasurable hErr
  have hResp : (∫ t, ∑ b, w b t * R b t ∂μ) = ∫ t, ∑ b, w b t * deriv (F b) t ∂μ := by
    apply integral_congr_ae
    filter_upwards [(gaussianReal_absolutelyContinuous 0 one_ne_zero).ae_le (ae_all_iff.mpr hDF)] with t ht
    exact Finset.sum_congr rfl fun b _ ↦ by
      by_cases hw : w b t = 0
      · simp [hw]
      · rw [ht b hw]
  have hRespSplit : (∫ t, ∑ b, w b t * deriv (F b) t ∂μ) - g * (∫ t, ∑ b, w b t * M b t ∂μ) =
      ∫ t, E t ∂μ := by
    have hDInt : Integrable (fun t ↦ ∑ b, w b t * deriv (F b) t) μ := by
      have h := hEI.add (hJI.const_mul g)
      convert h using 1
      funext t
      exact (sub_add_cancel _ _).symm
    rw [show (∫ t, E t ∂μ) = _ from integral_sub hDInt (hJI.const_mul g), integral_const_mul]
  rw [hIBP, hResp, show (fun t ↦ ∫ u, J t u ∂screeningLocationMarksMeasure ss) = _ from funext hMarked,
    add_sub_right_comm, hRespSplit]
  refine (abs_add_le _ _).trans (add_le_add ?_ hS)
  rw [← Real.norm_eq_abs]
  refine (norm_integral_le_integral_norm E).trans ((integral_mono_ae hEI.norm hBI hErr).trans_eq ?_)
  rw [integral_const_mul]
  change (8 * D ^ 2 * |g|) * (∫ t, bad.indicator (1 : ℝ → ℝ) t ∂μ) = (8 * D ^ 2 * |g|) * μ.real bad
  rw [integral_indicator_one hBad]

end
end FixedMass
